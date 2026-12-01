import C1HCBase

/-!
# Erdős Problem 583 — `HalfClean` `C3` Lift (`C1HCC3`)

Proves `halfClean_C3_lift`: under `NoRule2 G B₀` and `Δ(G) ≤ 5`, any connected graph `G`
containing a Bonamy–Perrett `C3` configuration (an edge `u ~ v` with `d(u) = d(v) = 4` and
exactly 2 common neighbors `{c₁, c₂}`), where every connected component of the reduced graph
`G' = bpC3Graph G u v c₁ c₂ t₃ w₃` satisfies `HalfCleanExc`, satisfies `HalfCleanAt G B₀`!

Includes:
1. Full 4-case `(e₁_in, e₂_in)` surgery (`KEEP/KEEP`, `EXT/KEEP`, `KEEP/EXT`, `EXT/EXT`),
2. The 4-line `(1, 1)` `(EXT, EXT)` pigeonhole using `deg_{G'}(c₁), deg_{G'}(c₂) ≤ 3`,
3. Complete handling of `v ∉ B₀, t₃ ∈ B₀` even (using `B₀'' = B₀ \ {u, v, t₃}` with zero `exc_full`
   and our 3-line `e₂ ∈ P₁` rewiring when `e₁_in ∧ ¬e₂_in ∧ ec'(c₁) = 2`),
4. Complete `exc_full` `Q`-merge for BOTH connected (`K₅`, `K₅ - e`) and 1- or 2-component
   disconnected `exc_full` cases using `C1HCBase` explicit exception decompositions!
-/

set_option linter.style.moduleDocstring false
set_option linter.style.longLine false

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt
open Erdos583.C6AllOdd Erdos583.C5CleanPair Erdos583.C1LocalPivot Erdos583.C5ForestCleanPair
open Erdos583.C5TriFreeCactusPTree Erdos583.C3BPReductions Erdos583.C1HCBase

namespace Erdos583.C1HCC3

/-! ## 1. Walk-Lift Primitive (`lift_replace_edge`), Exact Degrees & Components of `bpC3Graph` -/

/-- Lift a simple walk `w : G'.Walk x y` whose edge set avoids `s(a, b)` along an injection `f`
into `G`, preserving pathness, edge set, and support. -/
lemma lift_walk_avoid {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : V' → V) (hf : Function.Injective f) (a b : V)
    (hlift : ∀ x y : V', G'.Adj x y → s(f x, f y) ≠ s(a, b) → G.Adj (f x) (f y))
    {x y : V'} (w : G'.Walk x y) (hw : w.IsPath)
    (havoid : s(a, b) ∉ Sym2.map f '' w.toSubgraph.edgeSet) :
    ∃ wG : G.Walk (f x) (f y),
      wG.IsPath ∧
      wG.toSubgraph.edgeSet = Sym2.map f '' w.toSubgraph.edgeSet ∧
      (∀ z : V, z ∈ wG.support ↔ ∃ v ∈ w.support, f v = z) := by
  induction w with
  | nil =>
    refine ⟨Walk.nil, Walk.IsPath.nil, by simp, fun z => by simp [eq_comm]⟩
  | @cons u v c huv rest ih =>
    have hne_ab : s(f u, f v) ≠ s(a, b) := by
      intro h
      apply havoid
      exact ⟨s(u, v), (Walk.mem_edges_toSubgraph _).mpr (by simp), by simpa using h⟩
    have hrest_avoid : s(a, b) ∉ Sym2.map f '' rest.toSubgraph.edgeSet := by
      intro ⟨e, he, heq⟩
      apply havoid
      refine ⟨e, ?_, heq⟩
      rw [Walk.mem_edges_toSubgraph] at he ⊢
      exact List.mem_cons_of_mem _ he
    have hnd := hw.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    have hrest_path : rest.IsPath := Walk.IsPath.mk' hnd.2
    obtain ⟨wR, hwR_p, hwR_e, hwR_s⟩ := ih hrest_path hrest_avoid
    have huvG : G.Adj (f u) (f v) := hlift u v huv hne_ab
    refine ⟨Walk.cons huvG wR, Walk.IsPath.cons hwR_p ?_, ?_, ?_⟩
    · intro hfu
      obtain ⟨w0, hw0, hfw0⟩ := (hwR_s (f u)).mp hfu
      exact hnd.1 (hf hfw0 ▸ hw0)
    · ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_image]
      constructor
      · rintro (rfl | heR)
        · exact ⟨s(u, v), Or.inl rfl, rfl⟩
        · have heR' : e ∈ Sym2.map f '' rest.toSubgraph.edgeSet :=
            hwR_e ▸ (Walk.mem_edges_toSubgraph wR).mpr heR
          rcases heR' with ⟨e', he', rfl⟩
          exact ⟨e', Or.inr ((Walk.mem_edges_toSubgraph rest).mp he'), rfl⟩
      · rintro ⟨e', (rfl | he'), rfl⟩
        · exact Or.inl rfl
        · right
          have : Sym2.map f e' ∈ wR.toSubgraph.edgeSet := by
            rw [hwR_e]; exact ⟨e', (Walk.mem_edges_toSubgraph rest).mpr he', rfl⟩
          exact (Walk.mem_edges_toSubgraph wR).mp this
    · intro z
      rw [Walk.support_cons, List.mem_cons, hwR_s z]
      simp only [Walk.support_cons, List.mem_cons]
      constructor
      · rintro (rfl | ⟨v0, hv0, rfl⟩)
        · exact ⟨u, Or.inl rfl, rfl⟩
        · exact ⟨v0, Or.inr hv0, rfl⟩
      · rintro ⟨v0, rfl | hv0, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨v0, hv0, rfl⟩

/-- Lift a single `PathPiece G'` to a `PathPiece G`, subdividing `s(a, b)` via `u` if present,
with exact endpoint, edge-set, and support characterization! -/
theorem lift_replace_edge {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : V' → V) (hf : Function.Injective f) (u a b : V)
    (hu_not : ∀ w : V', f w ≠ u)
    (hua : G.Adj u a) (hub : G.Adj u b)
    (hlift : ∀ x y : V', G'.Adj x y → s(f x, f y) ≠ s(a, b) → G.Adj (f x) (f y))
    (P : PathPiece G') :
    ∃ Q : PathPiece G,
      Q.fst = f P.fst ∧ Q.snd = f P.snd ∧
      (s(a, b) ∈ Sym2.map f '' P.walk.toSubgraph.edgeSet →
        Q.walk.toSubgraph.edgeSet =
          (Sym2.map f '' P.walk.toSubgraph.edgeSet \ {s(a, b)}) ∪ {s(a, u), s(u, b)} ∧
        (∀ z : V, z ∈ Q.walk.support ↔ z = u ∨ ∃ v ∈ P.walk.support, f v = z)) ∧
      (s(a, b) ∉ Sym2.map f '' P.walk.toSubgraph.edgeSet →
        Q.walk.toSubgraph.edgeSet = Sym2.map f '' P.walk.toSubgraph.edgeSet ∧
        (∀ z : V, z ∈ Q.walk.support ↔ ∃ v ∈ P.walk.support, f v = z)) := by
  by_cases hab : s(a, b) ∈ Sym2.map f '' P.walk.toSubgraph.edgeSet
  · rcases hab with ⟨e0, he0, he0_eq⟩
    induction e0 using Sym2.ind with | _ x0 y0 =>
    simp only [Sym2.map_mk, sym2_eq_iff_or] at he0_eq
    have hex : ∃ a' b' : V', f a' = a ∧ f b' = b ∧ s(a', b') ∈ P.walk.edges := by
      rcases he0_eq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨x0, y0, hx, hy, (Walk.mem_edges_toSubgraph _).mp he0⟩
      · exact ⟨y0, x0, hy, hx, Sym2.eq_swap ▸ (Walk.mem_edges_toSubgraph _).mp he0⟩
    obtain ⟨a', b', hfa', hfb', hab'_mem⟩ := hex
    obtain ⟨pA, pB, wA, wB, hpAB, hpA, hpB, hdisjAB, hsuppAB, _, hnotA, hnotB, hedgeP⟩ :=
      split_piece_at_edge P hab'_mem
    have hnotA' : s(a, b) ∉ Sym2.map f '' wA.toSubgraph.edgeSet := by
      rintro ⟨e, he, heq⟩
      have he_eq : e = s(a', b') := Sym2.map.injective hf (by rw [heq]; simp [hfa', hfb'])
      exact hnotA (he_eq ▸ he)
    have hnotB' : s(a, b) ∉ Sym2.map f '' wB.toSubgraph.edgeSet := by
      rintro ⟨e, he, heq⟩
      have he_eq : e = s(a', b') := Sym2.map.injective hf (by rw [heq]; simp [hfa', hfb'])
      exact hnotB (he_eq ▸ he)
    obtain ⟨wAG, hwAG_p, hwAG_e, hwAG_s⟩ := lift_walk_avoid f hf a b hlift wA hpA hnotA'
    obtain ⟨wBG, hwBG_p, hwBG_e, hwBG_s⟩ := lift_walk_avoid f hf a b hlift wB hpB hnotB'
    have hab_ne : a ≠ b := by
      intro h; exact (Walk.adj_of_mem_edges P.walk hab'_mem).ne (hf (hfa'.trans (h.trans hfb'.symm)))
    let wM : G.Walk (f a') (f b') :=
      Walk.cons (hfa' ▸ hua.symm) (Walk.cons (hfb' ▸ hub) Walk.nil)
    have hwM_p : wM.IsPath := by
      rw [Walk.isPath_def]
      simp [wM, hfa', hfb', hua.ne.symm, hub.ne, hab_ne]
    have hwM_e : wM.toSubgraph.edgeSet = {s(a, u), s(u, b)} := by
      ext e; simp [wM, hfa', hfb']; tauto
    have hwM_s : ∀ z, z ∈ wM.support ↔ z = f a' ∨ z = u ∨ z = f b' := by
      intro z; simp [wM]
    have hinter1 : ∀ z, z ∈ wAG.support → z ∈ wM.support → z = f a' := by
      intro z hz1 hz2
      obtain ⟨v, hv, rfl⟩ := (hwAG_s z).mp hz1
      rcases (hwM_s (f v)).mp hz2 with h | h | h
      · exact h
      · exact absurd h (hu_not v)
      · have hvb : v = b' := hf h
        subst hvb
        exact absurd (Walk.start_mem_support wB) (hdisjAB v hv)
    obtain ⟨hp1, _, hu1, hs1⟩ := append_path_disj hwAG_p hwM_p hinter1
    have hinter2 : ∀ z, z ∈ (wAG.append wM).support → z ∈ wBG.support → z = f b' := by
      intro z hz1 hz2
      obtain ⟨v, hv, rfl⟩ := (hwBG_s z).mp hz2
      rcases (hs1 (f v)).mp hz1 with hA | hM
      · obtain ⟨v1, hv1, hfv⟩ := (hwAG_s (f v)).mp hA
        exact absurd (hf hfv ▸ hv) (hdisjAB v1 hv1)
      · rcases (hwM_s (f v)).mp hM with h | h | h
        · have hva : v = a' := hf h
          subst hva
          exact absurd hv (hdisjAB v (Walk.end_mem_support wA))
        · exact absurd h (hu_not v)
        · exact h
    obtain ⟨hp2, _, hu2, hs2⟩ := append_path_disj hp1 hwBG_p hinter2
    let wFull : G.Walk (f pA) (f pB) := (wAG.append wM).append wBG
    have hFull_e : wFull.toSubgraph.edgeSet =
        (Sym2.map f '' P.walk.toSubgraph.edgeSet \ {s(a, b)}) ∪ {s(a, u), s(u, b)} := by
      change ((wAG.append wM).append wBG).toSubgraph.edgeSet = _
      rw [hu2, hu1, hwAG_e, hwBG_e, hwM_e, hedgeP]
      ext e
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((⟨e', he', rfl⟩ | hM) | ⟨e', he', rfl⟩)
        · left; refine ⟨⟨e', Or.inr (Or.inl he'), rfl⟩, fun h => hnotA' ⟨e', he', h⟩⟩
        · exact Or.inr hM
        · left; refine ⟨⟨e', Or.inr (Or.inr he'), rfl⟩, fun h => hnotB' ⟨e', he', h⟩⟩
      · rintro (⟨⟨e', (rfl | (heA | heB)), rfl⟩, hne⟩ | hM)
        · exact absurd (by simp [hfa', hfb']) hne
        · exact Or.inl (Or.inl ⟨e', heA, rfl⟩)
        · exact Or.inr ⟨e', heB, rfl⟩
        · exact Or.inl (Or.inr hM)
    have hFull_s : ∀ z, z ∈ wFull.support ↔ z = u ∨ ∃ v ∈ P.walk.support, f v = z := by
      intro z
      change z ∈ ((wAG.append wM).append wBG).support ↔ _
      rw [hs2 z, hs1 z, hwAG_s z, hwM_s z, hwBG_s z]
      constructor
      · rintro ((⟨v, hv, rfl⟩ | (rfl | rfl | rfl)) | ⟨v, hv, rfl⟩)
        · exact Or.inr ⟨v, (hsuppAB v).mpr (Or.inl hv), rfl⟩
        · exact Or.inr ⟨a', (hsuppAB a').mpr (Or.inl (Walk.end_mem_support wA)), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨b', (hsuppAB b').mpr (Or.inr (Walk.start_mem_support wB)), rfl⟩
        · exact Or.inr ⟨v, (hsuppAB v).mpr (Or.inr hv), rfl⟩
      · rintro (rfl | ⟨v, hv, rfl⟩)
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · rcases (hsuppAB v).mp hv with hvA | hvB
          · exact Or.inl (Or.inl ⟨v, hvA, rfl⟩)
          · exact Or.inr ⟨v, hvB, rfl⟩
    have hne_ends : f P.fst ≠ f P.snd := fun h => P.ne_ends (hf h)
    rcases hpAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨f P.fst, f P.snd, wFull, hp2, hne_ends⟩, rfl, rfl,
        fun _ => ⟨hFull_e, hFull_s⟩, fun h => absurd ⟨s(a', b'), (Walk.mem_edges_toSubgraph _).mpr hab'_mem, by simp [hfa', hfb']⟩ h⟩
    · refine ⟨⟨f P.fst, f P.snd, wFull.reverse, hp2.reverse, hne_ends⟩, rfl, rfl,
        fun _ => ⟨?_, ?_⟩,
        fun h => absurd ⟨s(a', b'), (Walk.mem_edges_toSubgraph _).mpr hab'_mem, by simp [hfa', hfb']⟩ h⟩
      · have hrev : wFull.reverse.toSubgraph.edgeSet = wFull.toSubgraph.edgeSet := by ext e; simp
        rw [hrev]; exact hFull_e
      · intro z; rw [Walk.support_reverse, List.mem_reverse]; exact hFull_s z
  · obtain ⟨wG, hwG_p, hwG_e, hwG_s⟩ := lift_walk_avoid f hf a b hlift P.walk P.isPath hab
    exact ⟨⟨f P.fst, f P.snd, wG, hwG_p, fun h => P.ne_ends (hf h)⟩, rfl, rfl,
      fun h => absurd h hab, fun _ => ⟨hwG_e, hwG_s⟩⟩

/-- Lift a `PathPiece G'` across an injective subgraph hom (no artificial edge), tracking exact
endpoints, edge set, and support. -/
lemma lift_piece_direct {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : V' → V) (hf : Function.Injective f)
    (hlift : ∀ x y : V', G'.Adj x y → G.Adj (f x) (f y))
    (P : PathPiece G') :
    ∃ Q : PathPiece G,
      Q.fst = f P.fst ∧ Q.snd = f P.snd ∧
      Q.walk.toSubgraph.edgeSet = Sym2.map f '' P.walk.toSubgraph.edgeSet ∧
      (∀ z : V, z ∈ Q.walk.support ↔ ∃ v ∈ P.walk.support, f v = z) := by
  let hom : G' →g G := ⟨f, fun h => hlift _ _ h⟩
  refine ⟨PathPiece.map hom hf P, rfl, rfl, ?_, ?_⟩
  · ext e; simp only [PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map, Set.mem_image]; rfl
  · intro z; simp only [PathPiece.map, Walk.support_map, List.mem_map]; rfl

private lemma card4_distinct {V : Type*} [DecidableEq V] {a b c d : V}
    (h : ({a, b, c, d} : Finset V).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h1 : a ∉ ({b, c, d} : Finset V) := by
    intro hm; rw [Finset.insert_eq_of_mem hm] at h
    have := Finset.card_le_three (a := b) (b := c) (c := d); omega
  rw [Finset.card_insert_of_notMem h1] at h
  have h2 : b ∉ ({c, d} : Finset V) := by
    intro hm; rw [Finset.insert_eq_of_mem hm] at h
    have := Finset.card_le_two (a := c) (b := d); omega
  rw [Finset.card_insert_of_notMem h2] at h
  have h3 : c ≠ d := by intro heq; subst heq; simp at h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2, h3⟩

/-- Helper: extract pairwise distinctness of all 6 vertices in a `C3` configuration. -/
lemma c3_six_distinct {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) :
    u ≠ v ∧ u ≠ c₁ ∧ u ≠ c₂ ∧ u ≠ t₃ ∧ u ≠ w₃ ∧
    v ≠ c₁ ∧ v ≠ c₂ ∧ v ≠ t₃ ∧ v ≠ w₃ ∧
    c₁ ≠ c₂ ∧ c₁ ≠ t₃ ∧ c₁ ≠ w₃ ∧ c₂ ≠ t₃ ∧ c₂ ≠ w₃ ∧ t₃ ≠ w₃ := by
  have hNu_c : ({v, c₁, c₂, t₃} : Finset V).card = 4 := by
    rw [← hNu, G.card_neighborFinset_eq_degree, hdu]
  have hNv_c : ({u, c₁, c₂, w₃} : Finset V).card = 4 := by
    rw [← hNv, G.card_neighborFinset_eq_degree, hdv]
  obtain ⟨hvc1, hvc2, hvt3, hc12, hc1t3, hc2t3⟩ := card4_distinct hNu_c
  obtain ⟨huc1, huc2, huw3, _, hc1w3, hc2w3⟩ := card4_distinct hNv_c
  have hu_adj : ∀ z ∈ ({v, c₁, c₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu ▸ hz)
  have hv_adj : ∀ z ∈ ({u, c₁, c₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv ▸ hz)
  exact ⟨huv.ne, huc1, huc2, (hu_adj t₃ (by simp)).ne, huw3,
    hvc1, hvc2, hvt3, (hv_adj w₃ (by simp)).ne,
    hc12, hc1t3, hc1w3, hc2t3, hc2w3, htw⟩

/-- Helper: exact degree formula in `bpC3Graph G u v c₁ c₂ t₃ w₃`! -/
lemma bpC3Graph_degree_exact {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    [DecidableRel (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).Adj]
    (x : {z : V // z ≠ u ∧ z ≠ v}) :
    (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).degree x =
      if x.1 = t₃ then (if G.Adj t₃ c₂ then G.degree t₃ - 1 else G.degree t₃)
      else if x.1 = c₂ then (if G.Adj t₃ c₂ then G.degree c₂ - 2 else G.degree c₂ - 1)
      else if x.1 = w₃ then (if G.Adj c₁ w₃ then G.degree w₃ - 1 else G.degree w₃)
      else if x.1 = c₁ then (if G.Adj c₁ w₃ then G.degree c₁ - 2 else G.degree c₁ - 1)
      else G.degree x.1 := by
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  obtain ⟨huv_ne, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, hc2t3, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hu_mem : ∀ z : V, G.Adj u z ↔ z = v ∨ z = c₁ ∨ z = c₂ ∨ z = t₃ := by
    intro z; rw [← mem_neighborFinset, hNu]; simp
  have hv_mem : ∀ z : V, G.Adj v z ↔ z = u ∨ z = c₁ ∨ z = c₂ ∨ z = w₃ := by
    intro z; rw [← mem_neighborFinset, hNv]; simp
  have hcard : (G'.neighborFinset x).card = ((G'.neighborFinset x).image Subtype.val).card :=
    (Finset.card_image_of_injective _ Subtype.val_injective).symm
  rw [← G'.card_neighborFinset_eq_degree, hcard]
  have himg : (G'.neighborFinset x).image Subtype.val =
      ((G.neighborFinset x.1).erase u).erase v ∪
      (if x.1 = t₃ then {c₂} else if x.1 = c₂ then {t₃}
       else if x.1 = w₃ then {c₁} else if x.1 = c₁ then {w₃} else ∅) := by
    ext z
    simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_union, Finset.mem_erase,
      Subtype.exists]
    constructor
    · rintro ⟨w, ⟨hwu, hwv⟩, hadj, rfl⟩
      rcases hadj with hG | h1 | h2
      · exact Or.inl ⟨hwv, hwu, hG⟩
      · rcases sym2_eq_iff_or.mp h1 with ⟨hx, hz⟩ | ⟨hx, hz⟩
        · right; rw [hx, if_pos rfl, Finset.mem_singleton]; exact hz
        · right; rw [hx, if_neg ht₃c₂.symm, if_pos rfl, Finset.mem_singleton]; exact hz
      · rcases sym2_eq_iff_or.mp h2 with ⟨hx, hz⟩ | ⟨hx, hz⟩
        · right; rw [hx, if_neg hc1t3, if_neg hc12, if_neg hc₁w₃, if_pos rfl, Finset.mem_singleton]; exact hz
        · right; rw [hx, if_neg htw.symm, if_neg hc2w3.symm, if_pos rfl, Finset.mem_singleton]; exact hz
    · rintro (⟨hzv, hzu, hxz⟩ | hadd)
      · exact ⟨z, ⟨hzu, hzv⟩, Or.inl hxz, rfl⟩
      · by_cases hxt : x.1 = t₃
        · rw [if_pos hxt, Finset.mem_singleton] at hadd
          exact ⟨c₂, ⟨huc2.symm, hvc2.symm⟩, Or.inr (Or.inl (by rw [hxt])), hadd.symm⟩
        · rw [if_neg hxt] at hadd
          by_cases hxc2 : x.1 = c₂
          · rw [if_pos hxc2, Finset.mem_singleton] at hadd
            exact ⟨t₃, ⟨hut3.symm, hvt3.symm⟩, Or.inr (Or.inl (by rw [hxc2, Sym2.eq_swap])), hadd.symm⟩
          · rw [if_neg hxc2] at hadd
            by_cases hxw : x.1 = w₃
            · rw [if_pos hxw, Finset.mem_singleton] at hadd
              exact ⟨c₁, ⟨huc1.symm, hvc1.symm⟩, Or.inr (Or.inr (by rw [hxw, Sym2.eq_swap])), hadd.symm⟩
            · rw [if_neg hxw] at hadd
              by_cases hxc1 : x.1 = c₁
              · rw [if_pos hxc1, Finset.mem_singleton] at hadd
                exact ⟨w₃, ⟨huw3.symm, hvw3.symm⟩, Or.inr (Or.inr (by rw [hxc1])), hadd.symm⟩
              · rw [if_neg hxc1] at hadd; simp at hadd
  rw [himg]
  by_cases hxt : x.1 = t₃
  · rw [hxt]; simp only [↓reduceIte]
    have hu_in : u ∈ G.neighborFinset t₃ := (mem_neighborFinset _ _ _).mpr ((hu_mem t₃).mpr (by simp)).symm
    have hv_not : v ∉ G.neighborFinset t₃ := fun h => by
      have := (hv_mem t₃).mp ((mem_neighborFinset _ _ _).mp h).symm
      rcases this with h1 | h1 | h1 | h1
      · exact hut3 h1.symm
      · exact hc1t3 h1.symm
      · exact hc2t3 h1.symm
      · exact htw h1
    rw [Finset.erase_eq_of_notMem (fun h => hv_not (Finset.mem_of_mem_erase h))]
    by_cases hadj : G.Adj t₃ c₂
    · rw [if_pos hadj]
      have hc2_in : c₂ ∈ (G.neighborFinset t₃).erase u :=
        Finset.mem_erase.mpr ⟨huc2.symm, (mem_neighborFinset _ _ _).mpr hadj⟩
      rw [Finset.union_singleton, Finset.insert_eq_of_mem hc2_in, Finset.card_erase_of_mem hu_in,
        G.card_neighborFinset_eq_degree]
    · rw [if_neg hadj]
      have hc2_not : c₂ ∉ (G.neighborFinset t₃).erase u := fun h =>
        hadj ((mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase h))
      rw [Finset.union_singleton, Finset.card_insert_of_notMem hc2_not, Finset.card_erase_of_mem hu_in,
        G.card_neighborFinset_eq_degree]
      have hpos : 1 ≤ G.degree t₃ := by
        rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u, hu_in⟩
      omega
  · simp only [hxt, ↓reduceIte]
    by_cases hxc2 : x.1 = c₂
    · rw [hxc2]; simp only [↓reduceIte]
      have hu_in : u ∈ G.neighborFinset c₂ := (mem_neighborFinset _ _ _).mpr ((hu_mem c₂).mpr (by simp)).symm
      have hv_in : v ∈ (G.neighborFinset c₂).erase u :=
        Finset.mem_erase.mpr ⟨huv_ne.symm, (mem_neighborFinset _ _ _).mpr ((hv_mem c₂).mpr (by simp)).symm⟩
      by_cases hadj : G.Adj t₃ c₂
      · rw [if_pos hadj]
        have ht_in : t₃ ∈ ((G.neighborFinset c₂).erase u).erase v :=
          Finset.mem_erase.mpr ⟨hvt3.symm, Finset.mem_erase.mpr ⟨hut3.symm, (mem_neighborFinset _ _ _).mpr hadj.symm⟩⟩
        rw [Finset.union_singleton, Finset.insert_eq_of_mem ht_in, Finset.card_erase_of_mem hv_in,
          Finset.card_erase_of_mem hu_in, G.card_neighborFinset_eq_degree]; omega
      · rw [if_neg hadj]
        have ht_not : t₃ ∉ ((G.neighborFinset c₂).erase u).erase v := fun h =>
          hadj ((mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))).symm
        rw [Finset.union_singleton, Finset.card_insert_of_notMem ht_not, Finset.card_erase_of_mem hv_in,
          Finset.card_erase_of_mem hu_in, G.card_neighborFinset_eq_degree]
        have hge2 : 2 ≤ G.degree c₂ := by
          rw [← G.card_neighborFinset_eq_degree]
          have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset c₂ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hu_in
            · exact Finset.mem_of_mem_erase hv_in
          exact (Finset.card_pair huv_ne).symm ▸ Finset.card_le_card hsub
        omega
    · simp only [hxc2, ↓reduceIte]
      by_cases hxw : x.1 = w₃
      · rw [hxw]; simp only [↓reduceIte]
        have hv_in : v ∈ G.neighborFinset w₃ := (mem_neighborFinset _ _ _).mpr ((hv_mem w₃).mpr (by simp)).symm
        have hu_not : u ∉ G.neighborFinset w₃ := fun h => by
          have := (hu_mem w₃).mp ((mem_neighborFinset _ _ _).mp h).symm
          rcases this with h1 | h1 | h1 | h1
          · exact hvw3 h1.symm
          · exact hc₁w₃ h1.symm
          · exact hc2w3 h1.symm
          · exact htw h1.symm
        rw [Finset.erase_eq_of_notMem hu_not]
        by_cases hadj : G.Adj c₁ w₃
        · rw [if_pos hadj]
          have hc1_in : c₁ ∈ (G.neighborFinset w₃).erase v :=
            Finset.mem_erase.mpr ⟨hvc1.symm, (mem_neighborFinset _ _ _).mpr hadj.symm⟩
          rw [Finset.union_singleton, Finset.insert_eq_of_mem hc1_in, Finset.card_erase_of_mem hv_in,
            G.card_neighborFinset_eq_degree]
        · rw [if_neg hadj]
          have hc1_not : c₁ ∉ (G.neighborFinset w₃).erase v := fun h =>
            hadj ((mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase h)).symm
          rw [Finset.union_singleton, Finset.card_insert_of_notMem hc1_not, Finset.card_erase_of_mem hv_in,
            G.card_neighborFinset_eq_degree]
          have hpos : 1 ≤ G.degree w₃ := by
            rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, hv_in⟩
          omega
      · simp only [hxw, ↓reduceIte]
        by_cases hxc1 : x.1 = c₁
        · rw [hxc1]; simp only [↓reduceIte]
          have hu_in : u ∈ G.neighborFinset c₁ := (mem_neighborFinset _ _ _).mpr ((hu_mem c₁).mpr (by simp)).symm
          have hv_in : v ∈ (G.neighborFinset c₁).erase u :=
            Finset.mem_erase.mpr ⟨huv_ne.symm, (mem_neighborFinset _ _ _).mpr ((hv_mem c₁).mpr (by simp)).symm⟩
          by_cases hadj : G.Adj c₁ w₃
          · rw [if_pos hadj]
            have hw_in : w₃ ∈ ((G.neighborFinset c₁).erase u).erase v :=
              Finset.mem_erase.mpr ⟨hvw3.symm, Finset.mem_erase.mpr ⟨huw3.symm, (mem_neighborFinset _ _ _).mpr hadj⟩⟩
            rw [Finset.union_singleton, Finset.insert_eq_of_mem hw_in, Finset.card_erase_of_mem hv_in,
              Finset.card_erase_of_mem hu_in, G.card_neighborFinset_eq_degree]; omega
          · rw [if_neg hadj]
            have hw_not : w₃ ∉ ((G.neighborFinset c₁).erase u).erase v := fun h =>
              hadj ((mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
            rw [Finset.union_singleton, Finset.card_insert_of_notMem hw_not, Finset.card_erase_of_mem hv_in,
              Finset.card_erase_of_mem hu_in, G.card_neighborFinset_eq_degree]
            have hge2 : 2 ≤ G.degree c₁ := by
              rw [← G.card_neighborFinset_eq_degree]
              have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset c₁ := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hu_in
                · exact Finset.mem_of_mem_erase hv_in
              exact (Finset.card_pair huv_ne).symm ▸ Finset.card_le_card hsub
            omega
        · simp only [hxc1, ↓reduceIte, Finset.union_empty]
          have hu_not : u ∉ G.neighborFinset x.1 := fun h => by
            have := (hu_mem x.1).mp ((mem_neighborFinset _ _ _).mp h).symm
            rcases this with h1 | h1 | h1 | h1
            · exact x.2.2 h1
            · exact hxc1 h1
            · exact hxc2 h1
            · exact hxt h1
          have hv_not : v ∉ G.neighborFinset x.1 := fun h => by
            have := (hv_mem x.1).mp ((mem_neighborFinset _ _ _).mp h).symm
            rcases this with h1 | h1 | h1 | h1
            · exact x.2.1 h1
            · exact hxc1 h1
            · exact hxc2 h1
            · exact hxw h1
          rw [Finset.erase_eq_of_notMem hu_not, Finset.erase_eq_of_notMem hv_not,
            G.card_neighborFinset_eq_degree]

/-- Every connected component of `G' = bpC3Graph G u v c₁ c₂ t₃ w₃` contains either `t₃'` (and `c₂'`)
or `w₃'` (and `c₁'`); hence `G'` has AT MOST TWO connected components! -/
lemma bpC3Graph_comp_eq_q1_or_q2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    (ht3_ne : t₃ ≠ u ∧ t₃ ≠ v) (hw3_ne : w₃ ≠ u ∧ w₃ ≠ v)
    (x : {z : V // z ≠ u ∧ z ≠ v}) :
    let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
    G'.connectedComponentMk x = G'.connectedComponentMk ⟨t₃, ht3_ne⟩ ∨
    G'.connectedComponentMk x = G'.connectedComponentMk ⟨w₃, hw3_ne⟩ := by
  dsimp only
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  obtain ⟨huv_ne, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, hc2t3, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hu_mem : ∀ z : V, G.Adj u z ↔ z = v ∨ z = c₁ ∨ z = c₂ ∨ z = t₃ := by
    intro z; rw [← mem_neighborFinset, hNu]; simp
  have hv_mem : ∀ z : V, G.Adj v z ↔ z = u ∨ z = c₁ ∨ z = c₂ ∨ z = w₃ := by
    intro z; rw [← mem_neighborFinset, hNv]; simp
  let t3' : {z : V // z ≠ u ∧ z ≠ v} := ⟨t₃, hut3.symm, hvt3.symm⟩
  let c2' : {z : V // z ≠ u ∧ z ≠ v} := ⟨c₂, huc2.symm, hvc2.symm⟩
  let c1' : {z : V // z ≠ u ∧ z ≠ v} := ⟨c₁, huc1.symm, hvc1.symm⟩
  let w3' : {z : V // z ≠ u ∧ z ≠ v} := ⟨w₃, huw3.symm, hvw3.symm⟩
  have htc : G'.Reachable c2' t3' := Adj.reachable (show G'.Adj c2' t3' from Or.inr (Or.inl Sym2.eq_swap))
  have hcw : G'.Reachable c1' w3' := Adj.reachable (show G'.Adj c1' w3' from Or.inr (Or.inr rfl))
  -- Walk in `G` from `x.1` to `u`; take prefix before first hit of `{u, v}`!
  have hreach_G : G.Reachable x.1 u := hconn x.1 u
  obtain ⟨W⟩ := hreach_G
  suffices hmain : ∀ (a b : V) (W : G.Walk a b), b = u → ∀ (ha : a ≠ u ∧ a ≠ v),
      G'.Reachable ⟨a, ha⟩ t3' ∨ G'.Reachable ⟨a, ha⟩ w3' by
    rcases hmain x.1 u W rfl x.2 with hr | hr
    · exact Or.inl (ConnectedComponent.eq.mpr hr)
    · exact Or.inr (ConnectedComponent.eq.mpr hr)
  intro a b W hb ha
  induction W with
  | nil => exact absurd hb ha.1
  | @cons p q r hpq rest ih =>
    by_cases hqu : q = u
    · rw [hqu] at hpq
      rcases (hu_mem p).mp hpq.symm with hp | hp | hp | hp
      · exact absurd hp ha.2
      · exact Or.inr (by have : (⟨p, ha⟩ : {z : V // z ≠ u ∧ z ≠ v}) = c1' := Subtype.ext hp; rw [this]; exact hcw)
      · exact Or.inl (by have : (⟨p, ha⟩ : {z : V // z ≠ u ∧ z ≠ v}) = c2' := Subtype.ext hp; rw [this]; exact htc)
      · exact Or.inl (by have : (⟨p, ha⟩ : {z : V // z ≠ u ∧ z ≠ v}) = t3' := Subtype.ext hp; rw [this])
    · by_cases hqv : q = v
      · rw [hqv] at hpq
        rcases (hv_mem p).mp hpq.symm with hp | hp | hp | hp
        · exact absurd hp ha.1
        · exact Or.inr (by have : (⟨p, ha⟩ : {z : V // z ≠ u ∧ z ≠ v}) = c1' := Subtype.ext hp; rw [this]; exact hcw)
        · exact Or.inl (by have : (⟨p, ha⟩ : {z : V // z ≠ u ∧ z ≠ v}) = c2' := Subtype.ext hp; rw [this]; exact htc)
        · exact Or.inr (by have : (⟨p, ha⟩ : {z : V // z ≠ u ∧ z ≠ v}) = w3' := Subtype.ext hp; rw [this])
      · have hq : q ≠ u ∧ q ≠ v := ⟨hqu, hqv⟩
        have hstep : G'.Adj ⟨p, ha⟩ ⟨q, hq⟩ := Or.inl hpq
        rcases ih hb hq with hr | hr
        · exact Or.inl (hstep.reachable.trans hr)
        · exact Or.inr (hstep.reachable.trans hr)

/-! ## 2. Clean 1-to-1 List Lift from `G'` to `G` (`c3_lift_decomp`) -/

/-- Lift a `PairwiseEdgeDisj` list `L'` of `G' = bpC3Graph G u v c₁ c₂ t₃ w₃` into `G`,
subdividing `e₁ = s(t₃, c₂)` via `u` iff `sub₁ = true`, and subdividing `e₂ = s(c₁, w₃)` via `v`
iff `sub₂ = true`. Returns a function `φ : PathPiece G' → PathPiece G` with exact edge-set,
support, and endpoint formulas! -/
theorem c3_lift_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    (sub₁ sub₂ : Bool)
    (hsub₁ : sub₁ = false → G.Adj t₃ c₂)
    (hsub₂ : sub₂ = false → G.Adj c₁ w₃)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hL' : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L') :
    let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
    ∃ φ : PathPiece G' → PathPiece G,
      (∀ P, (φ P).fst = P.fst.1 ∧ (φ P).snd = P.snd.1) ∧
      (∀ P, ∀ z : V, z ≠ u → z ≠ v →
        (z ∈ (φ P).walk.support ↔ ∃ x ∈ P.walk.support, x.1 = z)) ∧
      (∀ P, u ∈ (φ P).walk.support ↔ sub₁ = true ∧ s(t₃, c₂) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet) ∧
      (∀ P, v ∈ (φ P).walk.support ↔ sub₂ = true ∧ s(c₁, w₃) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet) ∧
      PairwiseEdgeDisj (L'.map φ) ∧
      edgeUnion (L'.map φ) =
        (((G.edgeSet \ {e : Sym2 V | u ∈ e ∨ v ∈ e}) \
          (if sub₁ = true then {s(t₃, c₂)} else ∅)) \
          (if sub₂ = true then {s(c₁, w₃)} else ∅)) ∪
          (if sub₁ = true then {s(t₃, u), s(u, c₂)} else ∅) ∪
          (if sub₂ = true then {s(c₁, v), s(v, w₃)} else ∅) ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount (L'.map φ) z.1 = endCount L' z) ∧
      endCount (L'.map φ) u = 0 ∧ endCount (L'.map φ) v = 0 := by
  dsimp only
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  obtain ⟨huv_ne, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, hc2t3, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hu_adj : ∀ z ∈ ({v, c₁, c₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu ▸ hz)
  have hv_adj : ∀ z ∈ ({u, c₁, c₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv ▸ hz)
  have hut3_a : G.Adj u t₃ := hu_adj t₃ (by simp)
  have huc2_a : G.Adj u c₂ := hu_adj c₂ (by simp)
  have hvc1_a : G.Adj v c₁ := hv_adj c₁ (by simp)
  have hvw3_a : G.Adj v w₃ := hv_adj w₃ (by simp)
  have he12_ne : s(t₃, c₂) ≠ s(c₁, w₃) := by
    intro h; rcases sym2_eq_iff_or.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hc1t3 h1.symm
    · exact htw h1
  -- Build intermediate graph `G₁` on `V₁ = {z : V // z ≠ v}` (has `s(c₁, w₃)` added if `sub₂ = true`).
  let V₁ := {z : V // z ≠ v}
  let G₁ : SimpleGraph V₁ := {
    Adj := fun x y => G.Adj x.1 y.1 ∨ (sub₂ = true ∧ s(x.1, y.1) = s(c₁, w₃))
    symm := ⟨fun _ _ h => by
      rcases h with h1 | ⟨h2, h3⟩
      · exact Or.inl h1.symm
      · exact Or.inr ⟨h2, Sym2.eq_swap.trans h3⟩⟩
    loopless := ⟨fun x h => by
      rcases h with h1 | ⟨_, h3⟩
      · exact G.loopless.irrefl x.1 h1
      · rcases sym2_eq_iff_or.mp h3 with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · exact hc₁w₃ (hA.symm.trans hB)
        · exact hc₁w₃ (hB.symm.trans hA)⟩
  }
  let f₁ : {z : V // z ≠ u ∧ z ≠ v} → V₁ := fun z => ⟨z.1, z.2.2⟩
  have hf₁ : Function.Injective f₁ := fun x y h => Subtype.ext (congrArg (Subtype.val : V₁ → V) h)
  -- Step 1: lift `G'` → `G₁` (subdividing `s(t₃, c₂)` via `u₁` iff `sub₁ = true`).
  classical
  let u₁ : V₁ := ⟨u, huv_ne⟩
  let t3₁ : V₁ := ⟨t₃, hvt3.symm⟩
  let c2₁ : V₁ := ⟨c₂, hvc2.symm⟩
  have hstep1 : ∀ P : PathPiece G', ∃ Q₁ : PathPiece G₁,
      Q₁.fst = f₁ P.fst ∧ Q₁.snd = f₁ P.snd ∧
      Q₁.walk.toSubgraph.edgeSet =
        (if sub₁ = true ∧ s(t₃, c₂) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet then
          (Sym2.map f₁ '' P.walk.toSubgraph.edgeSet \ {s(t3₁, c2₁)}) ∪ {s(t3₁, u₁), s(u₁, c2₁)}
        else Sym2.map f₁ '' P.walk.toSubgraph.edgeSet) ∧
      (∀ z : V₁, z ∈ Q₁.walk.support ↔
        (z = u₁ ∧ sub₁ = true ∧ s(t₃, c₂) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet) ∨
        ∃ x ∈ P.walk.support, f₁ x = z) := by
    intro P
    cases hs1 : sub₁ with
    | false =>
      have he1 : G.Adj t₃ c₂ := hsub₁ hs1
      have hlift1 : ∀ x y : {z : V // z ≠ u ∧ z ≠ v}, G'.Adj x y → G₁.Adj (f₁ x) (f₁ y) := by
        intro x y hxy
        rcases hxy with hG | h1 | h2
        · exact Or.inl hG
        · rcases sym2_eq_iff_or.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl he1
          · exact Or.inl he1.symm
        · cases hs2 : sub₂ with
          | false =>
            have he2 := hsub₂ hs2
            rcases sym2_eq_iff_or.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl he2
            · exact Or.inl he2.symm
          | true => exact Or.inr ⟨hs2, h2⟩
      obtain ⟨Q₁, h1, h2, h3, h4⟩ := lift_piece_direct f₁ hf₁ hlift1 P
      refine ⟨Q₁, h1, h2, by rw [if_neg (by simp)]; exact h3, fun z => by rw [h4 z]; simp⟩
    | true =>
      have hlift1 : ∀ x y : {z : V // z ≠ u ∧ z ≠ v}, G'.Adj x y →
          s(f₁ x, f₁ y) ≠ s(t3₁, c2₁) → G₁.Adj (f₁ x) (f₁ y) := by
        intro x y hxy hne
        rcases hxy with hG | h1 | h2
        · exact Or.inl hG
        · exfalso; apply hne
          rcases sym2_eq_iff_or.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · have hfx : f₁ x = t3₁ := Subtype.ext hx
            have hfy : f₁ y = c2₁ := Subtype.ext hy
            rw [hfx, hfy]
          · have hfx : f₁ x = c2₁ := Subtype.ext hx
            have hfy : f₁ y = t3₁ := Subtype.ext hy
            rw [hfx, hfy, Sym2.eq_swap]
        · cases hs2 : sub₂ with
          | false =>
            have he2 := hsub₂ hs2
            rcases sym2_eq_iff_or.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl he2
            · exact Or.inl he2.symm
          | true => exact Or.inr ⟨hs2, h2⟩
      have hmem_iff : s(t3₁, c2₁) ∈ Sym2.map f₁ '' P.walk.toSubgraph.edgeSet ↔
          s(t₃, c₂) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet := by
        constructor
        · rintro ⟨e, he, heq⟩
          refine ⟨e, he, ?_⟩
          have := congrArg (Sym2.map Subtype.val) heq
          simpa [Sym2.map_map, Function.comp, f₁, t3₁, c2₁] using this
        · rintro ⟨e, he, heq⟩
          refine ⟨e, he, ?_⟩
          apply Sym2.map.injective (f := Subtype.val) Subtype.val_injective
          simpa [Sym2.map_map, Function.comp, f₁, t3₁, c2₁] using heq
      obtain ⟨Q₁, h1, h2, hyes, hno⟩ :=
        lift_replace_edge f₁ hf₁ u₁ t3₁ c2₁ (fun w hw => w.2.1 (congrArg Subtype.val hw))
          (Or.inl hut3_a) (Or.inl huc2_a) hlift1 P
      by_cases hm : s(t₃, c₂) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet
      · obtain ⟨heQ, hsQ⟩ := hyes (hmem_iff.mpr hm)
        refine ⟨Q₁, h1, h2, by rw [if_pos ⟨rfl, hm⟩]; exact heQ, fun z => by rw [hsQ z]; simp only [hm, and_self, and_true]⟩
      · obtain ⟨heQ, hsQ⟩ := hno (fun h => hm (hmem_iff.mp h))
        refine ⟨Q₁, h1, h2, by rw [if_neg (fun h => hm h.2)]; exact heQ, fun z => by rw [hsQ z]; simp only [hm, and_false, false_or]⟩
  let φ₁ : PathPiece G' → PathPiece G₁ := fun P => Classical.choose (hstep1 P)
  have hφ₁ : ∀ P, (φ₁ P).fst = f₁ P.fst ∧ (φ₁ P).snd = f₁ P.snd ∧
      (φ₁ P).walk.toSubgraph.edgeSet =
        (if sub₁ = true ∧ s(t₃, c₂) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet then
          (Sym2.map f₁ '' P.walk.toSubgraph.edgeSet \ {s(t3₁, c2₁)}) ∪ {s(t3₁, u₁), s(u₁, c2₁)}
        else Sym2.map f₁ '' P.walk.toSubgraph.edgeSet) ∧
      (∀ z : V₁, z ∈ (φ₁ P).walk.support ↔
        (z = u₁ ∧ sub₁ = true ∧ s(t₃, c₂) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet) ∨
        ∃ x ∈ P.walk.support, f₁ x = z) :=
    fun P => Classical.choose_spec (hstep1 P)
  -- Step 2: lift `G₁` → `G` (subdividing `s(c₁, w₃)` via `v` iff `sub₂ = true`).
  have hstep2 : ∀ Q₁ : PathPiece G₁, ∃ Q : PathPiece G,
      Q.fst = Q₁.fst.1 ∧ Q.snd = Q₁.snd.1 ∧
      Q.walk.toSubgraph.edgeSet =
        (if sub₂ = true ∧ s(c₁, w₃) ∈ Sym2.map Subtype.val '' Q₁.walk.toSubgraph.edgeSet then
          (Sym2.map Subtype.val '' Q₁.walk.toSubgraph.edgeSet \ {s(c₁, w₃)}) ∪ {s(c₁, v), s(v, w₃)}
        else Sym2.map Subtype.val '' Q₁.walk.toSubgraph.edgeSet) ∧
      (∀ z : V, z ∈ Q.walk.support ↔
        (z = v ∧ sub₂ = true ∧ s(c₁, w₃) ∈ Sym2.map Subtype.val '' Q₁.walk.toSubgraph.edgeSet) ∨
        ∃ y ∈ Q₁.walk.support, y.1 = z) := by
    intro Q₁
    cases hs2 : sub₂ with
    | false =>
      have hlift2 : ∀ x y : V₁, G₁.Adj x y → G.Adj x.1 y.1 := by
        intro x y hxy; rcases hxy with hG | ⟨h, _⟩; exact hG; simp [hs2] at h
      obtain ⟨Q, h1, h2, h3, h4⟩ := lift_piece_direct Subtype.val Subtype.val_injective hlift2 Q₁
      refine ⟨Q, h1, h2, by rw [if_neg (by simp)]; exact h3, fun z => by
        rw [h4 z]; exact ⟨Or.inr, fun h => h.elim (fun ⟨_, h', _⟩ => by simp at h') id⟩⟩
    | true =>
      have hlift2 : ∀ x y : V₁, G₁.Adj x y → s(x.1, y.1) ≠ s(c₁, w₃) → G.Adj x.1 y.1 := by
        intro x y hxy hne; rcases hxy with hG | ⟨_, h⟩; exact hG; exact absurd h hne
      obtain ⟨Q, h1, h2, hyes, hno⟩ :=
        lift_replace_edge Subtype.val Subtype.val_injective v c₁ w₃ (fun w => w.2) hvc1_a hvw3_a hlift2 Q₁
      by_cases hm : s(c₁, w₃) ∈ Sym2.map Subtype.val '' Q₁.walk.toSubgraph.edgeSet
      · obtain ⟨heQ, hsQ⟩ := hyes hm
        refine ⟨Q, h1, h2, by rw [if_pos ⟨rfl, hm⟩]; exact heQ, fun z => by
          rw [hsQ z]
          exact ⟨fun h => h.elim (fun hz => Or.inl ⟨hz, rfl, hm⟩) Or.inr,
                 fun h => h.elim (fun ⟨hz, _, _⟩ => Or.inl hz) Or.inr⟩⟩
      · obtain ⟨heQ, hsQ⟩ := hno hm
        refine ⟨Q, h1, h2, by rw [if_neg (fun h => hm h.2)]; exact heQ, fun z => by
          rw [hsQ z]
          exact ⟨Or.inr, fun h => h.elim (fun ⟨_, _, hm'⟩ => absurd hm' hm) id⟩⟩
  let φ₂ : PathPiece G₁ → PathPiece G := fun Q₁ => Classical.choose (hstep2 Q₁)
  have hφ₂ : ∀ Q₁, (φ₂ Q₁).fst = Q₁.fst.1 ∧ (φ₂ Q₁).snd = Q₁.snd.1 ∧
      (φ₂ Q₁).walk.toSubgraph.edgeSet =
        (if sub₂ = true ∧ s(c₁, w₃) ∈ Sym2.map Subtype.val '' Q₁.walk.toSubgraph.edgeSet then
          (Sym2.map Subtype.val '' Q₁.walk.toSubgraph.edgeSet \ {s(c₁, w₃)}) ∪ {s(c₁, v), s(v, w₃)}
        else Sym2.map Subtype.val '' Q₁.walk.toSubgraph.edgeSet) ∧
      (∀ z : V, z ∈ (φ₂ Q₁).walk.support ↔
        (z = v ∧ sub₂ = true ∧ s(c₁, w₃) ∈ Sym2.map Subtype.val '' Q₁.walk.toSubgraph.edgeSet) ∨
        ∃ y ∈ Q₁.walk.support, y.1 = z) :=
    fun Q₁ => Classical.choose_spec (hstep2 Q₁)
  let φ : PathPiece G' → PathPiece G := fun P => φ₂ (φ₁ P)
  -- Helper: image of `(φ₁ P).edgeSet` under `Subtype.val`!
  have hφ₁_val_edge : ∀ P : PathPiece G',
      Sym2.map Subtype.val '' (φ₁ P).walk.toSubgraph.edgeSet =
        (if sub₁ = true ∧ s(t₃, c₂) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet then
          (Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet \ {s(t₃, c₂)}) ∪ {s(t₃, u), s(u, c₂)}
        else Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet) := by
    intro P
    rw [(hφ₁ P).2.2.1]
    have hcomp : Sym2.map (Subtype.val : V₁ → V) ∘ Sym2.map f₁ = Sym2.map Subtype.val := by
      ext e; induction e using Sym2.ind with | _ a b => rfl
    by_cases hcond : sub₁ = true ∧ s(t₃, c₂) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet
    · rw [if_pos hcond, if_pos hcond, Set.image_union,
        Set.image_sdiff (Sym2.map.injective Subtype.val_injective), ← Set.image_comp, hcomp]
      simp only [Set.image_singleton, Set.image_insert_eq, Sym2.map_mk, t3₁, c2₁, u₁]
    · rw [if_neg hcond, if_neg hcond, ← Set.image_comp, hcomp]
  have he2_mem_iff : ∀ P : PathPiece G',
      s(c₁, w₃) ∈ Sym2.map Subtype.val '' (φ₁ P).walk.toSubgraph.edgeSet ↔
        s(c₁, w₃) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet := by
    intro P
    rw [hφ₁_val_edge P]
    split_ifs
    · simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro (⟨h, _⟩ | (h | h))
        · exact h
        · exfalso; rcases sym2_eq_iff_or.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact huw3 h2.symm
          · exact huc1 h1.symm
        · exfalso; rcases sym2_eq_iff_or.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact huc1 h1.symm
          · exact huw3 h2.symm
      · intro h; exact Or.inl ⟨h, he12_ne.symm⟩
    · rfl
  -- Exact edge set of `φ P`!
  have hφ_edge : ∀ P : PathPiece G',
      (φ P).walk.toSubgraph.edgeSet =
        ((Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet \
          (if sub₁ = true ∧ s(t₃, c₂) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet then {s(t₃, c₂)} else ∅)) \
          (if sub₂ = true ∧ s(c₁, w₃) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet then {s(c₁, w₃)} else ∅)) ∪
          (if sub₁ = true ∧ s(t₃, c₂) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet then {s(t₃, u), s(u, c₂)} else ∅) ∪
          (if sub₂ = true ∧ s(c₁, w₃) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet then {s(c₁, v), s(v, w₃)} else ∅) := by
    intro P
    dsimp only [φ]
    rw [(hφ₂ (φ₁ P)).2.2.1, he2_mem_iff P, hφ₁_val_edge P]
    have hnot_u_e2 : s(c₁, w₃) ≠ s(t₃, u) ∧ s(c₁, w₃) ≠ s(u, c₂) := by
      constructor <;> intro h <;> rcases sym2_eq_iff_or.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact huw3 h2.symm
      · exact huc1 h1.symm
      · exact huc1 h1.symm
      · exact huw3 h2.symm
    by_cases hc1 : sub₁ = true ∧ s(t₃, c₂) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet <;>
    by_cases hc2 : sub₂ = true ∧ s(c₁, w₃) ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet
    · simp only [hc1, hc2]
      ext e; simp only [Set.mem_union, Set.mem_sdiff]
      constructor
      · rintro (⟨(⟨h, hne1⟩ | (rfl | rfl)), hne2⟩ | h2)
        · exact Or.inl (Or.inl ⟨⟨h, hne1⟩, hne2⟩)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inr h2
      · rintro ((⟨⟨h, hne1⟩, hne2⟩ | (rfl | rfl)) | h2)
        · exact Or.inl ⟨Or.inl ⟨h, hne1⟩, hne2⟩
        · exact Or.inl ⟨Or.inr (Or.inl rfl), hnot_u_e2.1.symm⟩
        · exact Or.inl ⟨Or.inr (Or.inr rfl), hnot_u_e2.2.symm⟩
        · exact Or.inr h2
    · rw [if_neg hc2, if_pos hc1, if_pos hc1, if_neg hc2, if_pos hc1, if_neg hc2]
      simp only [Set.sdiff_empty, Set.union_empty]
    · rw [if_pos hc2, if_neg hc1, if_neg hc1, if_pos hc2, if_neg hc1, if_pos hc2]
      simp only [Set.sdiff_empty, Set.union_empty]
    · rw [if_neg hc2, if_neg hc1, if_neg hc1, if_neg hc2, if_neg hc1, if_neg hc2]
      simp only [Set.sdiff_empty, Set.union_empty]
  have hno_uv_img : ∀ (P : PathPiece G') (e : Sym2 V),
      e ∈ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet → u ∉ e ∧ v ∉ e := by
    rintro P e ⟨e', _, rfl⟩
    induction e' using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
    exact ⟨⟨a.2.1.symm, b.2.1.symm⟩, ⟨a.2.2.symm, b.2.2.symm⟩⟩
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P; exact ⟨by simp [φ, (hφ₂ _).1, (hφ₁ P).1, f₁], by simp [φ, (hφ₂ _).2.1, (hφ₁ P).2.1, f₁]⟩
  · intro P z hzu hzv
    dsimp only [φ]
    rw [(hφ₂ (φ₁ P)).2.2.2 z]
    simp only [hzv, false_and, false_or]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases ((hφ₁ P).2.2.2 y).mp hy with ⟨rfl, _⟩ | ⟨x, hx, rfl⟩
      · exact absurd rfl hzu
      · exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f₁ x, ((hφ₁ P).2.2.2 (f₁ x)).mpr (Or.inr ⟨x, hx, rfl⟩), rfl⟩
  · intro P
    dsimp only [φ]
    rw [(hφ₂ (φ₁ P)).2.2.2 u]
    simp only [huv_ne, false_and, false_or]
    constructor
    · rintro ⟨y, hy, hyu⟩
      rcases ((hφ₁ P).2.2.2 y).mp hy with ⟨_, h1, h2⟩ | ⟨x, _, hfx⟩
      · exact ⟨h1, h2⟩
      · exact absurd (by simpa [f₁] using (congrArg Subtype.val hfx).trans hyu) x.2.1
    · rintro ⟨h1, h2⟩
      exact ⟨u₁, ((hφ₁ P).2.2.2 u₁).mpr (Or.inl ⟨rfl, h1, h2⟩), rfl⟩
  · intro P
    dsimp only [φ]
    rw [(hφ₂ (φ₁ P)).2.2.2 v, he2_mem_iff P]
    constructor
    · rintro (⟨_, h1, h2⟩ | ⟨y, _, hyv⟩)
      · exact ⟨h1, h2⟩
      · exact absurd hyv y.2
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨rfl, h1, h2⟩
  · -- `PairwiseEdgeDisj (L'.map φ)`
    rw [PairwiseEdgeDisj, List.pairwise_map]
    refine hL'.1.imp_of_mem ?_
    intro P Q _ _ hPQ
    have hPQ_img : Disjoint (Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet)
        (Sym2.map Subtype.val '' Q.walk.toSubgraph.edgeSet) :=
      Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hPQ
    rw [hφ_edge P, hφ_edge Q, Set.disjoint_left]
    intro e heP heQ
    rcases heP with ((⟨⟨hP0, _⟩, _⟩ | hPu) | hPv)
    · rcases heQ with ((⟨⟨hQ0, _⟩, _⟩ | hQu) | hQv)
      · exact Set.disjoint_left.mp hPQ_img hP0 hQ0
      · split_ifs at hQu with h
        · rcases hQu with rfl | rfl <;> exact (hno_uv_img P _ hP0).1 (by simp)
        · exact hQu
      · split_ifs at hQv with h
        · rcases hQv with rfl | rfl <;> exact (hno_uv_img P _ hP0).2 (by simp)
        · exact hQv
    · split_ifs at hPu with hP1
      · rcases heQ with ((⟨⟨hQ0, _⟩, _⟩ | hQu) | hQv)
        · rcases hPu with rfl | rfl <;> exact (hno_uv_img Q _ hQ0).1 (by simp)
        · split_ifs at hQu with hQ1
          · exact Set.disjoint_left.mp hPQ_img hP1.2 hQ1.2
          · exact hQu
        · split_ifs at hQv with hQ2
          · rcases hPu with rfl | rfl <;> rcases hQv with h | h <;>
              rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
          · exact hQv
      · exact hPu
    · split_ifs at hPv with hP2
      · rcases heQ with ((⟨⟨hQ0, _⟩, _⟩ | hQu) | hQv)
        · rcases hPv with rfl | rfl <;> exact (hno_uv_img Q _ hQ0).2 (by simp)
        · split_ifs at hQu with hQ1
          · rcases hPv with rfl | rfl <;> rcases hQu with h | h <;>
              rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
          · exact hQu
        · split_ifs at hQv with hQ2
          · exact Set.disjoint_left.mp hPQ_img hP2.2 hQ2.2
          · exact hQv
      · exact hPv
  · -- `edgeUnion (L'.map φ) = ...`
    have he1_in_G' : s(t₃, c₂) ∈ Sym2.map Subtype.val '' edgeUnion L' := by
      rw [hL'.2]
      exact ⟨s(⟨t₃, hut3.symm, hvt3.symm⟩, ⟨c₂, huc2.symm, hvc2.symm⟩),
        Or.inr (Or.inl rfl), rfl⟩
    have he2_in_G' : s(c₁, w₃) ∈ Sym2.map Subtype.val '' edgeUnion L' := by
      rw [hL'.2]
      exact ⟨s(⟨c₁, huc1.symm, hvc1.symm⟩, ⟨w₃, huw3.symm, hvw3.symm⟩),
        Or.inr (Or.inr rfl), rfl⟩
    ext e
    simp only [edgeUnion, Set.mem_iUnion, List.mem_map, Set.mem_union, Set.mem_sdiff,
      Set.mem_ofPred_eq, not_or]
    constructor
    · rintro ⟨_, ⟨P, hPL', rfl⟩, heP⟩
      rw [hφ_edge P] at heP
      rcases heP with ((⟨⟨⟨e', he', rfl⟩, hne1⟩, hne2⟩ | hPu) | hPv)
      · have heG' : e' ∈ G'.edgeSet := hL'.2 ▸ Set.mem_iUnion₂.mpr ⟨P, hPL', he'⟩
        induction e' using Sym2.ind with | _ a b =>
        have hnot1 : Sym2.map Subtype.val s(a, b) ∉ (if sub₁ = true then ({s(t₃, c₂)} : Set (Sym2 V)) else ∅) := by
          split_ifs with hs1
          · intro hEq
            rw [if_pos ⟨hs1, ⟨s(a, b), he', hEq⟩⟩] at hne1
            exact hne1 hEq
          · exact Set.notMem_empty _
        have hnot2 : Sym2.map Subtype.val s(a, b) ∉ (if sub₂ = true then ({s(c₁, w₃)} : Set (Sym2 V)) else ∅) := by
          split_ifs with hs2
          · intro hEq
            rw [if_pos ⟨hs2, ⟨s(a, b), he', hEq⟩⟩] at hne2
            exact hne2 hEq
          · exact Set.notMem_empty _
        have habG : G.Adj a.1 b.1 := by
          rcases heG' with hG | h1 | h2
          · exact hG
          · cases hs1 : sub₁ with
            | false =>
              have he1 := hsub₁ hs1
              rcases sym2_eq_iff_or.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he1
              · exact he1.symm
            | true => exact absurd (by simpa [hs1] using h1) hnot1
          · cases hs2 : sub₂ with
            | false =>
              have he2 := hsub₂ hs2
              rcases sym2_eq_iff_or.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he2
              · exact he2.symm
            | true => exact absurd (by simpa [hs2] using h2) hnot2
        exact Or.inl (Or.inl ⟨⟨⟨habG, ⟨by simp [a.2.1.symm, b.2.1.symm], by simp [a.2.2.symm, b.2.2.symm]⟩⟩, hnot1⟩, hnot2⟩)
      · split_ifs at hPu with hP1
        · exact Or.inl (Or.inr (by simp [hP1.1, hPu]))
        · exact absurd hPu (Set.notMem_empty e)
      · split_ifs at hPv with hP2
        · exact Or.inr (by simp [hP2.1, hPv])
        · exact absurd hPv (Set.notMem_empty e)
    · rintro ((⟨⟨⟨heG, hnu, hnv⟩, hnot1⟩, hnot2⟩ | hPu) | hPv)
      · induction e using Sym2.ind with | _ a b =>
        simp only [Sym2.mem_iff, not_or] at hnu hnv
        let a' : {z : V // z ≠ u ∧ z ≠ v} := ⟨a, Ne.symm hnu.1, Ne.symm hnv.1⟩
        let b' : {z : V // z ≠ u ∧ z ≠ v} := ⟨b, Ne.symm hnu.2, Ne.symm hnv.2⟩
        have habG' : s(a', b') ∈ edgeUnion L' := hL'.2 ▸ Or.inl heG
        rcases Set.mem_iUnion₂.mp habG' with ⟨P, hPL', hPe⟩
        refine ⟨φ P, ⟨P, hPL', rfl⟩, ?_⟩
        rw [hφ_edge P]
        refine Or.inl (Or.inl ⟨⟨⟨s(a', b'), hPe, rfl⟩, ?_⟩, ?_⟩)
        · split_ifs with h1
          · intro hEq; exact hnot1 (by simpa [h1.1] using hEq)
          · exact Set.notMem_empty _
        · split_ifs with h2
          · intro hEq; exact hnot2 (by simpa [h2.1] using hEq)
          · exact Set.notMem_empty _
      · cases hs1 : sub₁ with
        | false => simp [hs1] at hPu
        | true =>
          rw [if_pos hs1] at hPu
          rcases he1_in_G' with ⟨e', he', heq⟩
          rcases Set.mem_iUnion₂.mp he' with ⟨P, hPL', hPe⟩
          refine ⟨φ P, ⟨P, hPL', rfl⟩, ?_⟩
          rw [hφ_edge P]
          exact Or.inl (Or.inr (by rw [if_pos ⟨hs1, ⟨e', hPe, heq⟩⟩]; exact hPu))
      · cases hs2 : sub₂ with
        | false => simp [hs2] at hPv
        | true =>
          rw [if_pos hs2] at hPv
          rcases he2_in_G' with ⟨e', he', heq⟩
          rcases Set.mem_iUnion₂.mp he' with ⟨P, hPL', hPe⟩
          refine ⟨φ P, ⟨P, hPL', rfl⟩, ?_⟩
          rw [hφ_edge P]
          exact Or.inr (by rw [if_pos ⟨hs2, ⟨e', hPe, heq⟩⟩]; exact hPv)
  · intro z
    simp only [endCount, List.countP_map]
    refine List.countP_congr (fun P _ => ?_)
    have hfP : (φ P).fst = P.fst.1 := by simp [φ, (hφ₂ _).1, (hφ₁ P).1, f₁]
    have hsP : (φ P).snd = P.snd.1 := by simp [φ, (hφ₂ _).2.1, (hφ₁ P).2.1, f₁]
    simp [Function.comp, hfP, hsP, Subtype.val_injective.eq_iff]
  · simp only [endCount, List.countP_map, List.countP_eq_zero]
    intro P _
    have hfP : (φ P).fst = P.fst.1 := by simp [φ, (hφ₂ _).1, (hφ₁ P).1, f₁]
    have hsP : (φ P).snd = P.snd.1 := by simp [φ, (hφ₂ _).2.1, (hφ₁ P).2.1, f₁]
    simp [Function.comp, hfP, hsP, P.fst.2.1.symm, P.snd.2.1.symm]
  · simp only [endCount, List.countP_map, List.countP_eq_zero]
    intro P _
    have hfP : (φ P).fst = P.fst.1 := by simp [φ, (hφ₂ _).1, (hφ₁ P).1, f₁]
    have hsP : (φ P).snd = P.snd.1 := by simp [φ, (hφ₂ _).2.1, (hφ₁ P).2.1, f₁]
    simp [Function.comp, hfP, hsP, P.fst.2.2.symm, P.snd.2.2.symm]

/-! ## 3. Permutation Helpers, `deg ≤ 3` Piece Bound & `C3` Surgery Lemmas -/

lemma pairwiseEdgeDisj_of_perm {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (h : L₁.Perm L₂) (h1 : PairwiseEdgeDisj L₁) :
    PairwiseEdgeDisj L₂ :=
  (h.pairwise_iff (fun {_ _} hd => Disjoint.symm hd)).mp h1

lemma edgeUnion_of_perm {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (h : L₁.Perm L₂) :
    edgeUnion L₁ = edgeUnion L₂ := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion]
  exact ⟨fun ⟨P, hP, he⟩ => ⟨P, h.subset hP, he⟩, fun ⟨P, hP, he⟩ => ⟨P, h.symm.subset hP, he⟩⟩

lemma endCount_of_perm {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (h : L₁.Perm L₂) (v : V) :
    endCount L₁ v = endCount L₂ v :=
  h.countP_eq _

@[simp] lemma endCount_cons_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (L : List (PathPiece G)) (w : V) :
    endCount (P :: L) w = endCount L w + if w = P.fst ∨ w = P.snd then 1 else 0 := by
  simp only [endCount, List.countP_cons, decide_eq_true_eq]

lemma list_mem_perm_cons {α : Type*} {L : List α} {x : α} (hx : x ∈ L) :
    ∃ R : List α, L.Perm (x :: R) := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact ⟨t, List.Perm.refl _⟩
    · obtain ⟨R, hR⟩ := ih ht
      exact ⟨a :: R, (hR.cons a).trans (List.Perm.swap x a R)⟩

lemma exists_piece_ending_at {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} {v : V} (h : 1 ≤ endCount L v) :
    ∃ P R, L.Perm (P :: R) ∧ (v = P.fst ∨ v = P.snd) := by
  have hpos : 0 < L.countP (fun P => decide (v = P.fst ∨ v = P.snd)) := h
  obtain ⟨P, hP, hpred⟩ := List.countP_pos_iff.mp hpos
  obtain ⟨R, hR⟩ := list_mem_perm_cons hP
  exact ⟨P, R, hR, decide_eq_true_eq.mp hpred⟩

lemma exists_two_pieces_ending_at {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} {v : V} (h : 2 ≤ endCount L v) :
    ∃ P₁ P₂ R, L.Perm (P₁ :: P₂ :: R) ∧ (v = P₁.fst ∨ v = P₁.snd) ∧ (v = P₂.fst ∨ v = P₂.snd) := by
  obtain ⟨P₁, R₁, hperm1, h1⟩ := exists_piece_ending_at (by omega : 1 ≤ endCount L v)
  have hR1 : 1 ≤ endCount R₁ v := by
    have heq := endCount_of_perm hperm1 v
    rw [heq, endCount, List.countP_cons] at h
    simp only [h1, decide_true, ↓reduceIte] at h
    exact Nat.le_of_succ_le_succ h
  obtain ⟨P₂, R₂, hperm2, h2⟩ := exists_piece_ending_at hR1
  exact ⟨P₁, P₂, R₂, hperm1.trans (hperm2.cons P₁), h1, h2⟩

private lemma walk_exists_incident_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b v : V} (w : G.Walk a b) (hne : a ≠ b) (hv : v ∈ w.support) :
    ∃ e ∈ w.edges, v ∈ e := by
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ y _ hay rest =>
    by_cases hva : v = a
    · subst hva; exact ⟨s(v, y), by simp, by simp⟩
    · have hv_rest : v ∈ rest.support := by
        rw [Walk.support_cons, List.mem_cons] at hv; exact hv.resolve_left hva
      clear hne hva hv
      induction rest generalizing a with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hv_rest
        subst hv_rest; exact ⟨s(a, v), by simp, by simp⟩
      | @cons p q r hpq r' ih =>
        by_cases hvp : v = p
        · subst hvp; exact ⟨s(v, q), by simp, by simp⟩
        · obtain ⟨e, he, hve⟩ := ih hpq (by rw [Walk.support_cons, List.mem_cons] at hv_rest; exact hv_rest.resolve_left hvp)
          exact ⟨e, List.mem_cons_of_mem _ he, hve⟩

/-- Every vertex `v ∈ P.walk.support` of a `PathPiece` has at least 1 incident edge in `P.walk.edges`,
and if `v` is strictly internal (`v ≠ P.fst ∧ v ≠ P.snd`), it has at least 2 distinct incident edges! -/
lemma piece_incident_edges_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PathPiece G) {v : V} (hv : v ∈ P.walk.support) :
    let E_P : Finset (Sym2 V) := (P.walk.edges.toFinset).filter (fun e => v ∈ e)
    (1 ≤ E_P.card) ∧ (v ≠ P.fst → v ≠ P.snd → 2 ≤ E_P.card) := by
  dsimp only
  constructor
  · obtain ⟨e, he, hve⟩ := walk_exists_incident_edge P.walk P.ne_ends hv
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, hve⟩⟩
  · intro hnf hns
    obtain ⟨A, B, _, hAs, hBf, _, hdisj, hunion, _, _, _⟩ :=
      split_piece_at_vertex P hv hnf hns
    obtain ⟨e₁, he₁, hve₁⟩ := walk_exists_incident_edge A.walk A.ne_ends (by simpa [hAs] using Walk.end_mem_support A.walk)
    obtain ⟨e₂, he₂, hve₂⟩ := walk_exists_incident_edge B.walk B.ne_ends (by simpa [hBf] using Walk.start_mem_support B.walk)
    have hne : e₁ ≠ e₂ := fun heq =>
      Set.disjoint_left.mp hdisj ((Walk.mem_edges_toSubgraph _).mpr he₁)
        (heq ▸ (Walk.mem_edges_toSubgraph _).mpr he₂)
    have hsub : ({e₁, e₂} : Finset (Sym2 V)) ⊆ P.walk.edges.toFinset.filter (fun e => v ∈ e) := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [Finset.mem_filter, List.mem_toFinset]
      rcases he with rfl | rfl
      · exact ⟨(Walk.mem_edges_toSubgraph _).mp (hunion ▸ Or.inl ((Walk.mem_edges_toSubgraph _).mpr he₁)), hve₁⟩
      · exact ⟨(Walk.mem_edges_toSubgraph _).mp (hunion ▸ Or.inr ((Walk.mem_edges_toSubgraph _).mpr he₂)), hve₂⟩
    exact (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub

/-- **Degree-≤3 Clean Piece Bound (`clean_deg_le_three_pieces_at`):**
In ANY clean decomposition `L` of a graph `H`, at a vertex `c` with `H.degree c ≤ 3`:
1. No 3 distinct pieces in `L` can all contain `c` in their `.walk.support`!
2. If 2 distinct pieces `P₁, P₂` in `L` both contain `c`, at least one of them ENDS at `c`! -/
theorem clean_deg_le_three_pieces_at {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L : List (PathPiece H)} (hcl : IsCleanDecomp H L)
    {c : V} (hdeg : H.degree c ≤ 3) :
    (∀ P₁ P₂ P₃ R, L.Perm (P₁ :: P₂ :: P₃ :: R) →
      c ∈ P₁.walk.support → c ∈ P₂.walk.support → c ∈ P₃.walk.support → False) ∧
    (∀ P₁ P₂ R, L.Perm (P₁ :: P₂ :: R) →
      c ∈ P₁.walk.support → c ∈ P₂.walk.support →
      (c = P₁.fst ∨ c = P₁.snd) ∨ (c = P₂.fst ∨ c = P₂.snd)) := by
  -- Helper: any subset of incident edges at `c` in `H` has card ≤ `H.degree c ≤ 3`!
  have hinc_le : ∀ S : Finset (Sym2 V),
      (∀ e ∈ S, e ∈ H.edgeSet ∧ c ∈ e) → S.card ≤ 3 := by
    intro S hS
    have hsub : S ⊆ (H.neighborFinset c).image (fun w => s(c, w)) := by
      intro e he
      obtain ⟨heH, hce⟩ := hS e he
      induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.mem_iff] at hce
      simp only [Finset.mem_image, mem_neighborFinset]
      rcases hce with rfl | rfl
      · exact ⟨b, heH, rfl⟩
      · exact ⟨a, heH.symm, Sym2.eq_swap⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (f := fun w => s(c, w)) (s := H.neighborFinset c)
    rw [H.card_neighborFinset_eq_degree] at h2
    omega
  have hpiece_inc : ∀ P : PathPiece H, ∀ e ∈ P.walk.edges.toFinset.filter (fun e => c ∈ e),
      e ∈ H.edgeSet ∧ c ∈ e := by
    intro P e he
    rw [Finset.mem_filter, List.mem_toFinset] at he
    induction e using Sym2.ind with | _ a b =>
    exact ⟨Walk.adj_of_mem_edges P.walk he.1, he.2⟩
  have hdisj_fin : ∀ P Q : PathPiece H,
      Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet →
      Disjoint (P.walk.edges.toFinset.filter (fun e => c ∈ e))
        (Q.walk.edges.toFinset.filter (fun e => c ∈ e)) := by
    intro P Q hPQ
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [Finset.mem_filter, List.mem_toFinset] at h1 h2
    exact Set.disjoint_left.mp hPQ ((Walk.mem_edges_toSubgraph _).mpr h1.1)
      ((Walk.mem_edges_toSubgraph _).mpr h2.1)
  constructor
  · intro P₁ P₂ P₃ R hperm hc1 hc2 hc3
    have hpd := pairwiseEdgeDisj_of_perm hperm hcl.1.1
    rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons] at hpd
    have h12 := hdisj_fin P₁ P₂ (hpd.1 P₂ (by simp))
    have h13 := hdisj_fin P₁ P₃ (hpd.1 P₃ (by simp))
    have h23 := hdisj_fin P₂ P₃ (hpd.2.1 P₃ (by simp))
    let S₁ := P₁.walk.edges.toFinset.filter (fun e => c ∈ e)
    let S₂ := P₂.walk.edges.toFinset.filter (fun e => c ∈ e)
    let S₃ := P₃.walk.edges.toFinset.filter (fun e => c ∈ e)
    have hU_le : (S₁ ∪ S₂ ∪ S₃).card ≤ 3 := hinc_le _ (fun e he => by
      simp only [Finset.mem_union] at he
      rcases he with (h | h) | h
      · exact hpiece_inc P₁ e h
      · exact hpiece_inc P₂ e h
      · exact hpiece_inc P₃ e h)
    have hcard_eq : (S₁ ∪ S₂ ∪ S₃).card = S₁.card + S₂.card + S₃.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
        Finset.card_union_of_disjoint h12]
    have h1 := piece_incident_edges_card P₁ hc1
    have h2 := piece_incident_edges_card P₂ hc2
    have h3 := piece_incident_edges_card P₃ hc3
    dsimp only [S₁, S₂, S₃] at hU_le hcard_eq
    have hec_le2 : endCount L c ≤ 2 := by
      by_cases hev : Even (H.degree c)
      · rcases hcl.2.2 c hev with h0 | h2' <;> omega
      · have hodd := Nat.not_even_iff_odd.mp hev
        have := hcl.2.1 c hodd; omega
    have hec_perm : endCount (P₁ :: P₂ :: P₃ :: R) c ≤ 2 := by
      rwa [← endCount_of_perm hperm c]
    by_cases he1 : c = P₁.fst ∨ c = P₁.snd
    · by_cases he2 : c = P₂.fst ∨ c = P₂.snd
      · by_cases he3 : c = P₃.fst ∨ c = P₃.snd
        · simp only [endCount, List.countP_cons, he1, he2, he3, decide_true, ↓reduceIte] at hec_perm
          omega
        · push Not at he3
          have := h3.2 he3.1 he3.2; omega
      · push Not at he2
        have := h2.2 he2.1 he2.2; omega
    · push Not at he1
      have := h1.2 he1.1 he1.2; omega
  · intro P₁ P₂ R hperm hc1 hc2
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨h1f, h1s⟩, ⟨h2f, h2s⟩⟩ := hnot
    have hpd := pairwiseEdgeDisj_of_perm hperm hcl.1.1
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
    have h12 := hdisj_fin P₁ P₂ (hpd.1 P₂ (by simp))
    let S₁ := P₁.walk.edges.toFinset.filter (fun e => c ∈ e)
    let S₂ := P₂.walk.edges.toFinset.filter (fun e => c ∈ e)
    have hU_le : (S₁ ∪ S₂).card ≤ 3 := hinc_le _ (fun e he => by
      rcases Finset.mem_union.mp he with h | h
      · exact hpiece_inc P₁ e h
      · exact hpiece_inc P₂ e h)
    rw [Finset.card_union_of_disjoint h12] at hU_le
    have h1 := (piece_incident_edges_card P₁ hc1).2 h1f h1s
    have h2 := (piece_incident_edges_card P₂ hc2).2 h2f h2s
    omega

/-- Helper: build the central `C3` bridge path `Q` (from `q₁` to `q₂`) for `(KEEP, KEEP)`!
- `¬e₁_in, ¬e₂_in`: `Q = [c₂ - v - u - c₁]` (edges `{c₂-v, v-u, u-c₁}`)
- `e₁_in, ¬e₂_in`:  `Q = [t₃ - c₂ - v - u - c₁]` (edges `{t₃-c₂? NO! t₃-u is in G!}`)
WAIT: CHECK `Q` WHEN `e₁_in`!
When `e₁_in`: `s(t₃, c₂)` is ALREADY in `G'` (so covered by `L'`), and the uncovered edges are
`{t₃-u, u-c₂, c₂-v, v-u, u-c₁, v-c₁, v-w₃}` — wait: `c₂-u` is ALSO uncovered!
HOLD ON! Check the exact uncovered edges in `G.edgeSet \ edgeUnion (L'.map φ)`! -/
lemma c3_uncovered_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) :
    {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} =
      {s(u, v), s(u, c₁), s(u, c₂), s(u, t₃), s(v, c₁), s(v, c₂), s(v, w₃)} := by
  have hu_mem : ∀ z : V, G.Adj u z ↔ z = v ∨ z = c₁ ∨ z = c₂ ∨ z = t₃ := by
    intro z; rw [← mem_neighborFinset, hNu]; simp
  have hv_mem : ∀ z : V, G.Adj v z ↔ z = u ∨ z = c₁ ∨ z = c₂ ∨ z = w₃ := by
    intro z; rw [← mem_neighborFinset, hNv]; simp
  ext e; induction e using Sym2.ind with | _ a b =>
  simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Sym2.mem_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hab, (rfl | rfl) | (rfl | rfl)⟩
    · rcases (hu_mem b).mp hab with rfl | rfl | rfl | rfl <;> simp
    · rcases (hu_mem a).mp hab.symm with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rcases (hv_mem b).mp hab with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · rcases (hv_mem a).mp hab.symm with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
  · rintro (h | h | h | h | h | h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
    · exact ⟨huv, Or.inl (Or.inl rfl)⟩
    · exact ⟨huv.symm, Or.inl (Or.inr rfl)⟩
    · exact ⟨(hu_mem c₁).mpr (by simp), Or.inl (Or.inl rfl)⟩
    · exact ⟨((hu_mem c₁).mpr (by simp)).symm, Or.inl (Or.inr rfl)⟩
    · exact ⟨(hu_mem c₂).mpr (by simp), Or.inl (Or.inl rfl)⟩
    · exact ⟨((hu_mem c₂).mpr (by simp)).symm, Or.inl (Or.inr rfl)⟩
    · exact ⟨(hu_mem t₃).mpr (by simp), Or.inl (Or.inl rfl)⟩
    · exact ⟨((hu_mem t₃).mpr (by simp)).symm, Or.inl (Or.inr rfl)⟩
    · exact ⟨(hv_mem c₁).mpr (by simp), Or.inr (Or.inl rfl)⟩
    · exact ⟨((hv_mem c₁).mpr (by simp)).symm, Or.inr (Or.inr rfl)⟩
    · exact ⟨(hv_mem c₂).mpr (by simp), Or.inr (Or.inl rfl)⟩
    · exact ⟨((hv_mem c₂).mpr (by simp)).symm, Or.inr (Or.inr rfl)⟩
    · exact ⟨(hv_mem w₃).mpr (by simp), Or.inr (Or.inl rfl)⟩
    · exact ⟨((hv_mem w₃).mpr (by simp)).symm, Or.inr (Or.inr rfl)⟩

/-! ## 4. The `C3` Surgery Lemmas (`KEEP/KEEP`, `Q-merge`, `EXT/KEEP`, `EXT/EXT`) -/

/-- Helper: build the central `Q` walk from `q₁` to `q₂` covering `{c₂-v, v-u, u-c₁}` plus
`t₃-c₂` (if `G.Adj t₃ c₂`) plus `c₁-w₃` (if `G.Adj c₁ w₃`). -/
private lemma c3_build_Q_full {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) :
    let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
    let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
    ∃ Q : PathPiece G,
      Q.fst = q₁ ∧ Q.snd = q₂ ∧
      Q.walk.toSubgraph.edgeSet =
        {s(c₂, v), s(v, u), s(u, c₁)} ∪
          (if G.Adj t₃ c₂ then {s(t₃, c₂)} else ∅) ∪
          (if G.Adj c₁ w₃ then {s(c₁, w₃)} else ∅) ∧
      (∀ z : V, z ∈ Q.walk.support ↔
        z = u ∨ z = v ∨ z = c₁ ∨ z = c₂ ∨ (G.Adj t₃ c₂ ∧ z = t₃) ∨ (G.Adj c₁ w₃ ∧ z = w₃)) := by
  dsimp only
  obtain ⟨huv_ne, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, hc1w3, hc2t3, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hu_adj : ∀ z ∈ ({v, c₁, c₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu ▸ hz)
  have hv_adj : ∀ z ∈ ({u, c₁, c₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv ▸ hz)
  have hc2v : G.Adj c₂ v := (hv_adj c₂ (by simp)).symm
  have huc1_a : G.Adj u c₁ := hu_adj c₁ (by simp)
  by_cases he1 : G.Adj t₃ c₂ <;> by_cases he2 : G.Adj c₁ w₃
  · let Q := mkP5 he1 hc2v huv.symm huc1_a he2
      hvt3.symm hut3.symm hc1t3.symm htw huc2.symm hc12.symm hc2w3 hvc1 hvw3 huw3
    refine ⟨Q, by simp [Q, mkP5, he1], by simp [Q, mkP5, he2], ?_, ?_⟩
    · ext e; simp only [Q, mkP5, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, he1, he2, ↓reduceIte, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
      · rintro (((rfl | rfl | rfl) | rfl) | rfl) <;> simp
    · intro z; simp only [Q, mkP5, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, he1, he2, true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · let Q := mkP4 he1 hc2v huv.symm huc1_a hvt3.symm hut3.symm hc1t3.symm huc2.symm hc12.symm hvc1
    refine ⟨Q, by simp [Q, mkP4, he1], by simp [Q, mkP4, he2], ?_, ?_⟩
    · ext e; simp only [Q, mkP4, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, he1, he2, ↓reduceIte, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]
      constructor
      · rintro (rfl | rfl | rfl | rfl) <;> simp
      · rintro ((rfl | rfl | rfl) | rfl) <;> simp
    · intro z; simp only [Q, mkP4, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, he1, he2, true_and, false_and, false_or]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
  · let Q := mkP4 hc2v huv.symm huc1_a he2 huc2.symm hc12.symm hc2w3 hvc1 hvw3 huw3
    refine ⟨Q, by simp [Q, mkP4, he1], by simp [Q, mkP4, he2], ?_, ?_⟩
    · ext e; simp only [Q, mkP4, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, he1, he2, ↓reduceIte, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]
      constructor
      · rintro (rfl | rfl | rfl | rfl) <;> simp
      · rintro ((rfl | rfl | rfl) | rfl) <;> simp
    · intro z; simp only [Q, mkP4, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, he1, he2, true_and, false_and, false_or]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
  · let Q := mkP3 hc2v huv.symm huc1_a huc2.symm hc12.symm hvc1
    refine ⟨Q, by simp [Q, mkP3, he1], by simp [Q, mkP3, he2], ?_, ?_⟩
    · ext e; simp only [Q, mkP3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, he1, he2, ↓reduceIte, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]
    · intro z; simp only [Q, mkP3, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, he1, he2, false_and, or_false]
      constructor
      · rintro (rfl | rfl | rfl | rfl) <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- Helper: show `IsCleanDecomp G L` from `IsPathListDecomp G L` and an `endCount` formula matching
a clean decomposition `L'` of `G' = bpC3Graph G u v c₁ c₂ t₃ w₃` outside `{u, v, q₁, q₂}`! -/
lemma c3_clean_of_endCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    [DecidableRel (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).Adj]
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hcl' : IsCleanDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L')
    {L : List (PathPiece G)} (hD : IsPathListDecomp G L)
    (hu_ec : endCount L u = 0 ∨ endCount L u = 2)
    (hv_ec : endCount L v = 0 ∨ endCount L v = 2)
    (hq1_ec : let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
      (Odd (G.degree q₁) → endCount L q₁ = 1) ∧
      (Even (G.degree q₁) → endCount L q₁ = 0 ∨ endCount L q₁ = 2))
    (hq2_ec : let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
      (Odd (G.degree q₂) → endCount L q₂ = 1) ∧
      (Even (G.degree q₂) → endCount L q₂ = 0 ∨ endCount L q₂ = 2))
    (hother : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
      z.1 ≠ (if G.Adj t₃ c₂ then t₃ else c₂) →
      z.1 ≠ (if G.Adj c₁ w₃ then w₃ else c₁) →
      endCount L z.1 = endCount L' z) :
    IsCleanDecomp G L := by
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
  let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
  have hpar_other : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, z.1 ≠ q₁ → z.1 ≠ q₂ →
      (Even (G'.degree z) ↔ Even (G.degree z.1)) := by
    intro z hz1 hz2
    have hdeg := bpC3Graph_degree_exact huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ z
    by_cases hxt : z.1 = t₃
    · have hne1 : ¬G.Adj t₃ c₂ := fun h => hz1 (by simp [q₁, h, hxt])
      rw [hdeg, if_pos hxt, if_neg hne1, hxt]
    · by_cases hxc2 : z.1 = c₂
      · have he1 : G.Adj t₃ c₂ := by by_contra h; exact hz1 (by simp [q₁, h, hxc2])
        rw [hdeg, if_neg hxt, if_pos hxc2, if_pos he1, hxc2]
        have hge2 : 2 ≤ G.degree c₂ := by
          rw [← G.card_neighborFinset_eq_degree]
          have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset c₂ := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rw [mem_neighborFinset]; rcases hw with hw | hw <;> rw [hw]
            · exact ((mem_neighborFinset G u c₂).mp (hNu ▸ by simp)).symm
            · exact ((mem_neighborFinset G v c₂).mp (hNv ▸ by simp)).symm
          exact (Finset.card_pair huv.ne).symm ▸ Finset.card_le_card hsub
        constructor <;> rintro ⟨k, hk⟩
        · exact ⟨k + 1, by omega⟩
        · exact ⟨k - 1, by omega⟩
      · by_cases hxw : z.1 = w₃
        · have hne2 : ¬G.Adj c₁ w₃ := fun h => hz2 (by simp [q₂, h, hxw])
          rw [hdeg, if_neg hxt, if_neg hxc2, if_pos hxw, if_neg hne2, hxw]
        · by_cases hxc1 : z.1 = c₁
          · have he2 : G.Adj c₁ w₃ := by by_contra h; exact hz2 (by simp [q₂, h, hxc1])
            rw [hdeg, if_neg hxt, if_neg hxc2, if_neg hxw, if_pos hxc1, if_pos he2, hxc1]
            have hge2 : 2 ≤ G.degree c₁ := by
              rw [← G.card_neighborFinset_eq_degree]
              have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset c₁ := by
                intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rw [mem_neighborFinset]; rcases hw with hw | hw <;> rw [hw]
                · exact ((mem_neighborFinset G u c₁).mp (hNu ▸ by simp)).symm
                · exact ((mem_neighborFinset G v c₁).mp (hNv ▸ by simp)).symm
              exact (Finset.card_pair huv.ne).symm ▸ Finset.card_le_card hsub
            constructor <;> rintro ⟨k, hk⟩
            · exact ⟨k + 1, by omega⟩
            · exact ⟨k - 1, by omega⟩
          · rw [hdeg, if_neg hxt, if_neg hxc2, if_neg hxw, if_neg hxc1]
  refine ⟨hD, ?_, ?_⟩
  · intro z hodd
    by_cases hzu : z = u
    · subst hzu; rw [hdu] at hodd; exact absurd hodd (by decide)
    · by_cases hzv : z = v
      · subst hzv; rw [hdv] at hodd; exact absurd hodd (by decide)
      · by_cases hz1 : z = q₁
        · subst hz1; exact hq1_ec.1 hodd
        · by_cases hz2 : z = q₂
          · subst hz2; exact hq2_ec.1 hodd
          · let z' : {w : V // w ≠ u ∧ w ≠ v} := ⟨z, hzu, hzv⟩
            rw [hother z' hz1 hz2]
            exact hcl'.2.1 z' (Nat.not_even_iff_odd.mp (fun he =>
              (Nat.not_even_iff_odd.mpr hodd) ((hpar_other z' hz1 hz2).mp he)))
  · intro z hev
    by_cases hzu : z = u
    · subst hzu; exact hu_ec
    · by_cases hzv : z = v
      · subst hzv; exact hv_ec
      · by_cases hz1 : z = q₁
        · subst hz1; exact hq1_ec.2 hev
        · by_cases hz2 : z = q₂
          · subst hz2; exact hq2_ec.2 hev
          · let z' : {w : V // w ≠ u ∧ w ≠ v} := ⟨z, hzu, hzv⟩
            rw [hother z' hz1 hz2]
            exact hcl'.2.2 z' ((hpar_other z' hz1 hz2).mpr hev)

/-- Helper: cast a `PathPiece`'s walk endpoints along equalities without dependent `▸` issues. -/
lemma piece_walk_cast {V : Type*} {G : SimpleGraph V}
    (Q : PathPiece G) {a b : V} (ha : Q.fst = a) (hb : Q.snd = b) :
    ∃ w : G.Walk a b, w.IsPath ∧
      w.toSubgraph.edgeSet = Q.walk.toSubgraph.edgeSet ∧
      (∀ z : V, z ∈ w.support ↔ z ∈ Q.walk.support) := by
  subst ha hb; exact ⟨Q.walk, Q.isPath, rfl, fun _ => Iff.rfl⟩

/-- Helper: disjointness & full edge coverage of `Q` and `L'.map φ` when `sub₁ = sub₂ = true`. -/
lemma c3_Q_disj_and_union {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃)
    {EQ EL : Set (Sym2 V)}
    (hEQ : EQ = {s(c₂, v), s(v, u), s(u, c₁)} ∪
      (if G.Adj t₃ c₂ then {s(t₃, c₂)} else ∅) ∪
      (if G.Adj c₁ w₃ then {s(c₁, w₃)} else ∅))
    (hEL : EL = (((G.edgeSet \ {e : Sym2 V | u ∈ e ∨ v ∈ e}) \
      (if true = true then {s(t₃, c₂)} else ∅)) \
      (if true = true then {s(c₁, w₃)} else ∅)) ∪
      (if true = true then {s(t₃, u), s(u, c₂)} else ∅) ∪
      (if true = true then {s(c₁, v), s(v, w₃)} else ∅)) :
    Disjoint EQ EL ∧ EQ ∪ EL = G.edgeSet := by
  obtain ⟨huv_ne, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, hc2t3, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have huncov := c3_uncovered_edges huv hdu hdv hNu hNv htw
  constructor
  · rw [hEQ, hEL, Set.disjoint_left]
    intro e heQ heL
    simp only [↓reduceIte, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff] at heQ heL
    rcases heQ with (heQ0 | heQ1) | heQ2
    · rcases heL with ((⟨⟨⟨_, hnuv⟩, _⟩, _⟩ | heu) | hev)
      · apply hnuv; rcases heQ0 with rfl | rfl | rfl <;> simp
      · rcases heQ0 with rfl | rfl | rfl <;> rcases heu with h | h <;>
          rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
      · rcases heQ0 with rfl | rfl | rfl <;> rcases hev with h | h <;>
          rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
    · split_ifs at heQ1 with he1
      · subst heQ1
        rcases heL with ((⟨⟨_, hnot1⟩, _⟩ | heu) | hev)
        · exact hnot1 rfl
        · rcases heu with h | h <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
        · rcases hev with h | h <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
      · exact Set.notMem_empty _ heQ1
    · split_ifs at heQ2 with he2
      · subst heQ2
        rcases heL with ((⟨_, hnot2⟩ | heu) | hev)
        · exact hnot2 rfl
        · rcases heu with h | h <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
        · rcases hev with h | h <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
      · exact Set.notMem_empty _ heQ2
  · rw [hEQ, hEL]
    ext e
    simp only [↓reduceIte, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (((h | h) | h) | ((⟨⟨⟨heG, _⟩, _⟩, _⟩ | h) | h))
      · rcases h with rfl | rfl | rfl
        · exact ((mem_neighborFinset G v c₂).mp (hNv ▸ by simp)).symm
        · exact huv.symm
        · exact (mem_neighborFinset G u c₁).mp (hNu ▸ by simp)
      · split_ifs at h with he1
        · rw [h]; exact he1
        · exact absurd h (Set.notMem_empty _)
      · split_ifs at h with he2
        · rw [h]; exact he2
        · exact absurd h (Set.notMem_empty _)
      · exact heG
      · rcases h with rfl | rfl
        · exact ((mem_neighborFinset G u t₃).mp (hNu ▸ by simp)).symm
        · exact (mem_neighborFinset G u c₂).mp (hNu ▸ by simp)
      · rcases h with rfl | rfl
        · exact ((mem_neighborFinset G v c₁).mp (hNv ▸ by simp)).symm
        · exact (mem_neighborFinset G v w₃).mp (hNv ▸ by simp)
    · intro heG
      by_cases huv_e : u ∈ e ∨ v ∈ e
      · have hmem : e ∈ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := ⟨heG, huv_e⟩
        rw [huncov] at hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl Sym2.eq_swap))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
        · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inl (Or.inl (Or.inl (Or.inl Sym2.eq_swap)))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · by_cases he1_eq : e = s(t₃, c₂)
        · subst he1_eq
          have ha : G.Adj t₃ c₂ := heG
          exact Or.inl (Or.inl (Or.inr (by rw [if_pos ha]; rfl)))
        · by_cases he2_eq : e = s(c₁, w₃)
          · subst he2_eq
            have ha : G.Adj c₁ w₃ := heG
            exact Or.inl (Or.inr (by rw [if_pos ha]; rfl))
          · exact Or.inr (Or.inl (Or.inl ⟨⟨⟨heG, huv_e⟩, he1_eq⟩, he2_eq⟩))

/-- **Surgery 1 (`c3_surgery_keep_keep`):**
Given `L'` decomposing `G'`, produces `L` decomposing `G` with `endCount L u = 0, endCount L v = 0`,
`endCount L q₁ = endCount L' q₁' + 1`, `endCount L q₂ = endCount L' q₂' + 1`, all others unchanged! -/
theorem c3_surgery_keep_keep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hL' : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L') :
    let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
    let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L u = 0 ∧ endCount L v = 0 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 = endCount L' z + (if z.1 = q₁ then 1 else 0) + (if z.1 = q₂ then 1 else 0)) := by
  dsimp only
  let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
  let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
  obtain ⟨_, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, _, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hq1_ne_uv : q₁ ≠ u ∧ q₁ ≠ v := by dsimp [q₁]; split_ifs; exact ⟨hut3.symm, hvt3.symm⟩; exact ⟨huc2.symm, hvc2.symm⟩
  have hq2_ne_uv : q₂ ≠ u ∧ q₂ ≠ v := by dsimp [q₂]; split_ifs; exact ⟨huw3.symm, hvw3.symm⟩; exact ⟨huc1.symm, hvc1.symm⟩
  have hq12 : q₁ ≠ q₂ := by
    dsimp [q₁, q₂]; split_ifs
    · exact htw
    · exact hc1t3.symm
    · exact hc2w3
    · exact hc12.symm
  obtain ⟨φ, _, _, _, _, hpd, hunion, hend, hend_u, hend_v⟩ :=
    c3_lift_decomp huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ true true (by simp) (by simp) hL'
  obtain ⟨Q, hQf, hQs, hQe, _⟩ := c3_build_Q_full huv hdu hdv hNu hNv htw
  obtain ⟨hQ_disj, hQ_union⟩ := c3_Q_disj_and_union huv hdu hdv hNu hNv htw hQe hunion
  have hpd_full : PairwiseEdgeDisj (Q :: L'.map φ) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun P hP => ?_, hpd⟩
    exact hQ_disj.mono_right (Set.subset_iUnion₂ (s := fun P (_ : P ∈ L'.map φ) => P.walk.toSubgraph.edgeSet) P hP)
  have hu_full : edgeUnion (Q :: L'.map φ) = G.edgeSet := by
    rw [edgeUnion_cons]; exact hQ_union
  refine ⟨Q :: L'.map φ, ⟨hpd_full, hu_full⟩, ?_, ?_, ?_⟩
  · rw [endCount_cons_eq, hend_u]
    change 0 + (if u = Q.fst ∨ u = Q.snd then 1 else 0) = 0
    rw [hQf, hQs]; change 0 + (if u = q₁ ∨ u = q₂ then 1 else 0) = 0
    simp [hq1_ne_uv.1.symm, hq2_ne_uv.1.symm]
  · rw [endCount_cons_eq, hend_v]
    change 0 + (if v = Q.fst ∨ v = Q.snd then 1 else 0) = 0
    rw [hQf, hQs]; change 0 + (if v = q₁ ∨ v = q₂ then 1 else 0) = 0
    simp [hq1_ne_uv.2.symm, hq2_ne_uv.2.symm]
  · intro z
    rw [endCount_cons_eq, hend z]
    have hQf' : Q.fst = q₁ := hQf
    have hQs' : Q.snd = q₂ := hQs
    rw [hQf', hQs']
    by_cases hz1 : z.1 = q₁
    · rw [if_pos (Or.inl hz1), if_pos hz1, if_neg (by rw [hz1]; exact hq12)]
    · by_cases hz2 : z.1 = q₂
      · rw [if_pos (Or.inr hz2), if_neg hz1, if_pos hz2]
      · rw [if_neg (by simp [hz1, hz2]), if_neg hz1, if_neg hz2]

/-- **Surgery 1M (`c3_surgery_keep_keep_merge1`):**
Same as `c3_surgery_keep_keep`, EXCEPT we merge a distinguished piece `P₁ ∈ L'` (ending at `q₁`,
avoiding `{s(t₃, c₂), s(c₁, w₃)}` and avoiding `V(Q) \ {q₁}`) directly into `Q` at `q₁`!
Result: `endCount L q₁ = endCount L' q₁' - 1`, `endCount L q₂ = endCount L' q₂' + 1`,
`endCount L u = 0, endCount L v = 0`, all others unchanged! -/
theorem c3_surgery_keep_keep_merge1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hL' : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L')
    {P₁ : PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃)}
    (hP₁_mem : P₁ ∈ L')
    (hP₁_end : (if G.Adj t₃ c₂ then t₃ else c₂) = P₁.fst.1 ∨ (if G.Adj t₃ c₂ then t₃ else c₂) = P₁.snd.1)
    (hP₁_not_e1 : s(t₃, c₂) ∉ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet)
    (hP₁_not_e2 : s(c₁, w₃) ∉ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet)
    (hP₁_avoid : ∀ x ∈ P₁.walk.support,
      x.1 = c₁ ∨ x.1 = c₂ ∨ (G.Adj t₃ c₂ ∧ x.1 = t₃) ∨ (G.Adj c₁ w₃ ∧ x.1 = w₃) →
      x.1 = (if G.Adj t₃ c₂ then t₃ else c₂)) :
    let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
    let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L u = 0 ∧ endCount L v = 0 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 =
          if z.1 = q₁ then endCount L' z - 1
          else if z.1 = q₂ then endCount L' z + 1
          else endCount L' z) := by
  dsimp only
  let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
  let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
  obtain ⟨_, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, _, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hq1_ne_uv : q₁ ≠ u ∧ q₁ ≠ v := by dsimp [q₁]; split_ifs; exact ⟨hut3.symm, hvt3.symm⟩; exact ⟨huc2.symm, hvc2.symm⟩
  have hq2_ne_uv : q₂ ≠ u ∧ q₂ ≠ v := by dsimp [q₂]; split_ifs; exact ⟨huw3.symm, hvw3.symm⟩; exact ⟨huc1.symm, hvc1.symm⟩
  have hq12 : q₁ ≠ q₂ := by
    dsimp [q₁, q₂]; split_ifs
    · exact htw
    · exact hc1t3.symm
    · exact hc2w3
    · exact hc12.symm
  obtain ⟨R', hperm'⟩ := list_mem_perm_cons hP₁_mem
  have hL'_perm : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) (P₁ :: R') :=
    ⟨pairwiseEdgeDisj_of_perm hperm' hL'.1, (edgeUnion_of_perm hperm').symm.trans hL'.2⟩
  obtain ⟨φ, hφ_ends, hφ_supp, hφ_u, hφ_v, hpd, hunion, hend, hend_u, hend_v⟩ :=
    c3_lift_decomp huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ true true (by simp) (by simp) hL'_perm
  obtain ⟨Q, hQf, hQs, hQe, hQsupp⟩ := c3_build_Q_full huv hdu hdv hNu hNv htw
  have hQf' : Q.fst = q₁ := hQf
  have hQs' : Q.snd = q₂ := hQs
  obtain ⟨wQ, hwQ_p, hwQ_e, hwQ_s⟩ := piece_walk_cast Q hQf' hQs'
  have hinter : ∀ z, z ∈ (φ P₁).walk.support → z ∈ wQ.support → z = q₁ := by
    intro z hzP hzQ
    rw [hwQ_s z, hQsupp z] at hzQ
    rcases hzQ with rfl | rfl | hrest
    · exfalso; exact hP₁_not_e1 ((hφ_u P₁).mp hzP).2
    · exfalso; exact hP₁_not_e2 ((hφ_v P₁).mp hzP).2
    · have hzu : z ≠ u := by
        rcases hrest with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact huc1.symm
        · exact huc2.symm
        · exact hut3.symm
        · exact huw3.symm
      have hzv : z ≠ v := by
        rcases hrest with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hvc1.symm
        · exact hvc2.symm
        · exact hvt3.symm
        · exact hvw3.symm
      obtain ⟨x, hx, rfl⟩ := (hφ_supp P₁ z hzu hzv).mp hzP
      exact hP₁_avoid x hx hrest
  have hP₁_end' : q₁ = (φ P₁).fst ∨ q₁ = (φ P₁).snd := by
    rw [(hφ_ends P₁).1, (hφ_ends P₁).2]; exact hP₁_end
  obtain ⟨M, hMe, _, hM_ends⟩ := extend_piece_by_walk (φ P₁) hP₁_end' wQ hwQ_p hq12 hinter
  obtain ⟨hQ_disj, hQ_union⟩ := c3_Q_disj_and_union huv hdu hdv hNu hNv htw hQe hunion
  rw [List.map_cons, PairwiseEdgeDisj, List.pairwise_cons] at hpd
  have hpd_M : PairwiseEdgeDisj (M :: R'.map φ) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun P hP => ?_, hpd.2⟩
    rw [hMe, hwQ_e]
    refine Disjoint.union_left (hpd.1 P hP) ?_
    exact hQ_disj.mono_right (Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: R').map φ) => P.walk.toSubgraph.edgeSet) P (by simp [hP]))
  have hu_M : edgeUnion (M :: R'.map φ) = G.edgeSet := by
    rw [edgeUnion_cons, hMe, hwQ_e]
    have hEq : (φ P₁).walk.toSubgraph.edgeSet ∪ Q.walk.toSubgraph.edgeSet ∪ edgeUnion (R'.map φ) =
        Q.walk.toSubgraph.edgeSet ∪ edgeUnion ((P₁ :: R').map φ) := by
      rw [List.map_cons, edgeUnion_cons]; ac_rfl
    rw [hEq]; exact hQ_union
  have hend_M : ∀ w : V, endCount (M :: R'.map φ) w + (if w = q₁ then 1 else 0) =
      endCount ((P₁ :: R').map φ) w + (if w = q₂ then 1 else 0) := by
    intro w
    rw [List.map_cons, endCount_cons_eq, endCount_cons_eq]
    have := hM_ends w; omega
  refine ⟨M :: R'.map φ, ⟨hpd_M, hu_M⟩, ?_, ?_, ?_⟩
  · have h := hend_M u; rw [hend_u, if_neg hq1_ne_uv.1.symm, if_neg hq2_ne_uv.1.symm] at h; omega
  · have h := hend_M v; rw [hend_v, if_neg hq1_ne_uv.2.symm, if_neg hq2_ne_uv.2.symm] at h; omega
  · intro z
    have h := hend_M z.1
    rw [hend z, ← endCount_of_perm hperm' z] at h
    change endCount (M :: R'.map φ) z.1 =
      if z.1 = q₁ then endCount L' z - 1 else if z.1 = q₂ then endCount L' z + 1 else endCount L' z
    by_cases hz1 : z.1 = q₁
    · simp only [hz1, hq12, ↓reduceIte] at h ⊢; omega
    · by_cases hz2 : z.1 = q₂
      · simp only [hz2, hq12.symm, ↓reduceIte] at h ⊢; omega
      · simp only [hz1, hz2, ↓reduceIte] at h ⊢; omega

/-- Orient a `PathPiece G` so it starts at endpoint `a` and ends at the other endpoint `b ≠ a`. -/
lemma piece_orient_start {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {a : V} (ha : a = P.fst ∨ a = P.snd) :
    ∃ (b : V) (w : G.Walk a b),
      a ≠ b ∧ w.IsPath ∧
      w.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
      (∀ z : V, z ∈ w.support ↔ z ∈ P.walk.support) ∧
      (∀ z : V, (z = P.fst ∨ z = P.snd) ↔ (z = a ∨ z = b)) := by
  rcases ha with rfl | rfl
  · exact ⟨P.snd, P.walk, P.ne_ends, P.isPath, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  · refine ⟨P.fst, P.walk.reverse, P.ne_ends.symm, P.isPath.reverse,
      by ext e; simp, fun z => by rw [Walk.support_reverse, List.mem_reverse], fun z => by tauto⟩

/-- **Surgery 1MB (`c3_surgery_keep_keep_merge_both`):**
Merges BOTH `P₁` (ending at `q₁`) AND `P₂` (ending at `q₂`, vertex-disjoint from `P₁`) into `Q`!
Result: `endCount L q₁ = ec'(q₁) - 1`, `endCount L q₂ = ec'(q₂) - 1`, `endCount L u = endCount L v = 0`,
all others unchanged! -/
theorem c3_surgery_keep_keep_merge_both {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hL' : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L')
    {P₁ P₂ : PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃)} {R' : List _}
    (hperm' : L'.Perm (P₁ :: P₂ :: R'))
    (hP₁_end : (if G.Adj t₃ c₂ then t₃ else c₂) = P₁.fst.1 ∨ (if G.Adj t₃ c₂ then t₃ else c₂) = P₁.snd.1)
    (hP₂_end : (if G.Adj c₁ w₃ then w₃ else c₁) = P₂.fst.1 ∨ (if G.Adj c₁ w₃ then w₃ else c₁) = P₂.snd.1)
    (hP₁_not_e1 : s(t₃, c₂) ∉ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet)
    (hP₁_not_e2 : s(c₁, w₃) ∉ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet)
    (hP₂_not_e1 : s(t₃, c₂) ∉ Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet)
    (hP₂_not_e2 : s(c₁, w₃) ∉ Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet)
    (hP₁_avoid : ∀ x ∈ P₁.walk.support,
      x.1 = c₁ ∨ x.1 = c₂ ∨ (G.Adj t₃ c₂ ∧ x.1 = t₃) ∨ (G.Adj c₁ w₃ ∧ x.1 = w₃) →
      x.1 = (if G.Adj t₃ c₂ then t₃ else c₂))
    (hP₂_avoid : ∀ x ∈ P₂.walk.support,
      x.1 = c₁ ∨ x.1 = c₂ ∨ (G.Adj t₃ c₂ ∧ x.1 = t₃) ∨ (G.Adj c₁ w₃ ∧ x.1 = w₃) →
      x.1 = (if G.Adj c₁ w₃ then w₃ else c₁))
    (hdisj12 : ∀ x, x ∈ P₁.walk.support → x ∉ P₂.walk.support) :
    let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
    let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L u = 0 ∧ endCount L v = 0 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 =
          if z.1 = q₁ ∨ z.1 = q₂ then endCount L' z - 1 else endCount L' z) := by
  dsimp only
  let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
  let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
  obtain ⟨_, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, _, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hq1_ne_uv : q₁ ≠ u ∧ q₁ ≠ v := by dsimp [q₁]; split_ifs; exact ⟨hut3.symm, hvt3.symm⟩; exact ⟨huc2.symm, hvc2.symm⟩
  have hq2_ne_uv : q₂ ≠ u ∧ q₂ ≠ v := by dsimp [q₂]; split_ifs; exact ⟨huw3.symm, hvw3.symm⟩; exact ⟨huc1.symm, hvc1.symm⟩
  have hq12 : q₁ ≠ q₂ := by
    dsimp [q₁, q₂]; split_ifs
    · exact htw
    · exact hc1t3.symm
    · exact hc2w3
    · exact hc12.symm
  have hL'_perm : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) (P₁ :: P₂ :: R') :=
    ⟨pairwiseEdgeDisj_of_perm hperm' hL'.1, (edgeUnion_of_perm hperm').symm.trans hL'.2⟩
  obtain ⟨φ, hφ_ends, hφ_supp, hφ_u, hφ_v, hpd, hunion, hend, hend_u, hend_v⟩ :=
    c3_lift_decomp huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ true true (by simp) (by simp) hL'_perm
  obtain ⟨Q, hQf, hQs, hQe, hQsupp⟩ := c3_build_Q_full huv hdu hdv hNu hNv htw
  have hQf' : Q.fst = q₁ := hQf
  have hQs' : Q.snd = q₂ := hQs
  obtain ⟨wQ, hwQ_p, hwQ_e, hwQ_s⟩ := piece_walk_cast Q hQf' hQs'
  have hinter1 : ∀ z, z ∈ (φ P₁).walk.support → z ∈ wQ.support → z = q₁ := by
    intro z hzP hzQ
    rw [hwQ_s z, hQsupp z] at hzQ
    rcases hzQ with rfl | rfl | hrest
    · exfalso; exact hP₁_not_e1 ((hφ_u P₁).mp hzP).2
    · exfalso; exact hP₁_not_e2 ((hφ_v P₁).mp hzP).2
    · have hzu : z ≠ u := by rcases hrest with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Ne.symm (by assumption)
      have hzv : z ≠ v := by rcases hrest with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Ne.symm (by assumption)
      obtain ⟨x, hx, rfl⟩ := (hφ_supp P₁ z hzu hzv).mp hzP
      exact hP₁_avoid x hx hrest
  have hP₁_end' : q₁ = (φ P₁).fst ∨ q₁ = (φ P₁).snd := by
    rw [(hφ_ends P₁).1, (hφ_ends P₁).2]; exact hP₁_end
  obtain ⟨M₁, hM₁e, hM₁s, hM₁_ends⟩ := extend_piece_by_walk (φ P₁) hP₁_end' wQ hwQ_p hq12 hinter1
  have hP₂_end' : q₂ = (φ P₂).fst ∨ q₂ = (φ P₂).snd := by
    rw [(hφ_ends P₂).1, (hφ_ends P₂).2]; exact hP₂_end
  obtain ⟨b₂, w₂, hq2b2, hw2_p, hw2_e, hw2_s, hP₂_iff⟩ := piece_orient_start (φ P₂) hP₂_end'
  have hM₁_q2 : q₂ = M₁.fst ∨ q₂ = M₁.snd := by
    have h := hM₁_ends q₂
    rw [if_neg hq12.symm, if_pos rfl] at h
    by_contra hno; rw [if_neg hno] at h; omega
  have hinter2 : ∀ z, z ∈ M₁.walk.support → z ∈ w₂.support → z = q₂ := by
    intro z hzM hz2
    rw [hw2_s z] at hz2
    rcases (hM₁s z).mp hzM with hz1 | hzQ
    · exfalso
      by_cases hzu : z = u
      · subst hzu; exact hP₁_not_e1 ((hφ_u P₁).mp hz1).2
      · by_cases hzv : z = v
        · subst hzv; exact hP₁_not_e2 ((hφ_v P₁).mp hz1).2
        · obtain ⟨x₁, hx₁, rfl⟩ := (hφ_supp P₁ z hzu hzv).mp hz1
          obtain ⟨x₂, hx₂, heq⟩ := (hφ_supp P₂ x₁.1 hzu hzv).mp hz2
          have hx12 : x₂ = x₁ := Subtype.ext heq
          exact hdisj12 x₁ hx₁ (hx12 ▸ hx₂)
    · rw [hwQ_s z, hQsupp z] at hzQ
      rcases hzQ with rfl | rfl | hrest
      · exfalso; exact hP₂_not_e1 ((hφ_u P₂).mp hz2).2
      · exfalso; exact hP₂_not_e2 ((hφ_v P₂).mp hz2).2
      · have hzu : z ≠ u := by rcases hrest with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Ne.symm (by assumption)
        have hzv : z ≠ v := by rcases hrest with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Ne.symm (by assumption)
        obtain ⟨x, hx, rfl⟩ := (hφ_supp P₂ z hzu hzv).mp hz2
        exact hP₂_avoid x hx hrest
  obtain ⟨M₂, hM₂e, _, hM₂_ends⟩ := extend_piece_by_walk M₁ hM₁_q2 w₂ hw2_p hq2b2 hinter2
  obtain ⟨hQ_disj, hQ_union⟩ := c3_Q_disj_and_union huv hdu hdv hNu hNv htw hQe hunion
  rw [List.map_cons, List.map_cons, PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons] at hpd
  have hpd_M : PairwiseEdgeDisj (M₂ :: R'.map φ) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun P hP => ?_, hpd.2.2⟩
    rw [hM₂e, hM₁e, hwQ_e, hw2_e]
    refine Disjoint.union_left (Disjoint.union_left (hpd.1 P (List.mem_cons_of_mem _ hP)) ?_) (hpd.2.1 P hP)
    exact hQ_disj.mono_right (Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: P₂ :: R').map φ) => P.walk.toSubgraph.edgeSet) P (by simp [hP]))
  have hu_M : edgeUnion (M₂ :: R'.map φ) = G.edgeSet := by
    rw [edgeUnion_cons, hM₂e, hM₁e, hwQ_e, hw2_e]
    have hEq : (φ P₁).walk.toSubgraph.edgeSet ∪ Q.walk.toSubgraph.edgeSet ∪ (φ P₂).walk.toSubgraph.edgeSet ∪ edgeUnion (R'.map φ) =
        Q.walk.toSubgraph.edgeSet ∪ edgeUnion ((P₁ :: P₂ :: R').map φ) := by
      rw [List.map_cons, List.map_cons, edgeUnion_cons, edgeUnion_cons]; ac_rfl
    rw [hEq]; exact hQ_union
  have hend_M : ∀ w : V, endCount (M₂ :: R'.map φ) w + (if w = q₁ then 1 else 0) + (if w = q₂ then 1 else 0) =
      endCount ((P₁ :: P₂ :: R').map φ) w := by
    intro w
    rw [List.map_cons, List.map_cons, endCount_cons_eq, endCount_cons_eq, endCount_cons_eq]
    have h1 := hM₁_ends w
    have h2 := hM₂_ends w
    have hP2 : (if w = (φ P₂).fst ∨ w = (φ P₂).snd then (1 : ℕ) else 0) =
        (if w = q₂ then 1 else 0) + (if w = b₂ then 1 else 0) := by
      by_cases hw2 : w = q₂
      · rw [if_pos ((hP₂_iff w).mpr (Or.inl hw2)), if_pos hw2, if_neg (by rw [hw2]; exact hq2b2)]
      · by_cases hwb : w = b₂
        · rw [if_pos ((hP₂_iff w).mpr (Or.inr hwb)), if_neg hw2, if_pos hwb]
        · rw [if_neg (fun h => ((hP₂_iff w).mp h).elim hw2 hwb), if_neg hw2, if_neg hwb]
    omega
  refine ⟨M₂ :: R'.map φ, ⟨hpd_M, hu_M⟩, ?_, ?_, ?_⟩
  · have h := hend_M u; rw [hend_u, if_neg hq1_ne_uv.1.symm, if_neg hq2_ne_uv.1.symm] at h; omega
  · have h := hend_M v; rw [hend_v, if_neg hq1_ne_uv.2.symm, if_neg hq2_ne_uv.2.symm] at h; omega
  · intro z
    have h := hend_M z.1
    rw [hend z, ← endCount_of_perm hperm' z] at h
    by_cases hz1 : z.1 = q₁
    · rw [if_pos hz1, if_neg (by rw [hz1]; exact hq12)] at h
      rw [if_pos (Or.inl hz1)]; omega
    · by_cases hz2 : z.1 = q₂
      · rw [if_neg hz1, if_pos hz2] at h
        rw [if_pos (Or.inr hz2)]; omega
      · rw [if_neg hz1, if_neg hz2] at h
        rw [if_neg (fun h' => h'.elim hz1 hz2)]; omega

/-- **Surgery 2 (`c3_surgery_ext1_keep2`):**
Extends side 1 (`ec'(q₁) = 2`) and keeps side 2 (optionally merging a disjoint piece `P₂` ending
at `q₂` into `Q_short`!).
- Plain (`hmerge = none`): `ec_G(q₁) = 1, ec_G(v) = 2, ec_G(u) = 0, ec_G(q₂) = ec'(q₂) + 1`.
- Merged (`P₂` in disjoint component): `ec_G(q₁) = 1, ec_G(v) = 2, ec_G(u) = 0, ec_G(q₂) = ec'(q₂) - 1`. -/
theorem c3_surgery_ext1_keep2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hL' : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L')
    (hq1_ec2 : endCount L' ⟨if G.Adj t₃ c₂ then t₃ else c₂, by
      obtain ⟨_, _, huc2, hut3, _, _, hvc2, hvt3, _, _, _, _, _, _, _⟩ :=
        c3_six_distinct huv hdu hdv hNu hNv htw
      split_ifs; exact ⟨hut3.symm, hvt3.symm⟩; exact ⟨huc2.symm, hvc2.symm⟩⟩ = 2) :
    let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
    let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
    ∃ (Q : PathPiece G) (L_rest : List (PathPiece G)),
      let L := Q :: L_rest
      IsPathListDecomp G L ∧
      Q.fst = v ∧ Q.snd = q₂ ∧
      (∀ z ∈ Q.walk.support, z = u ∨ z = v ∨ z = c₁ ∨ z = c₂ ∨ (G.Adj c₁ w₃ ∧ z = w₃)) ∧
      (∀ P₂ ∈ L', q₁ ≠ P₂.fst.1 → q₁ ≠ P₂.snd.1 →
        s(t₃, c₂) ∉ Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet →
        s(c₁, w₃) ∉ Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet →
        ∃ P₂G ∈ L_rest, P₂G.fst = P₂.fst.1 ∧ P₂G.snd = P₂.snd.1 ∧
          (∀ z ∈ P₂G.walk.support, z ≠ u ∧ z ≠ v ∧ ∃ x ∈ P₂.walk.support, x.1 = z)) ∧
      endCount L u = 0 ∧ endCount L v = 2 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 =
          if z.1 = q₁ then 1
          else if z.1 = q₂ then endCount L' z + 1
          else endCount L' z) := by
  dsimp only
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
  let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
  obtain ⟨huv_ne, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, hc2t3, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hu_adj : ∀ z ∈ ({v, c₁, c₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu ▸ hz)
  have hv_adj : ∀ z ∈ ({u, c₁, c₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv ▸ hz)
  have hq1_ne_uv : q₁ ≠ u ∧ q₁ ≠ v := by dsimp [q₁]; split_ifs; exact ⟨hut3.symm, hvt3.symm⟩; exact ⟨huc2.symm, hvc2.symm⟩
  have hq2_ne_uv : q₂ ≠ u ∧ q₂ ≠ v := by dsimp [q₂]; split_ifs; exact ⟨huw3.symm, hvw3.symm⟩; exact ⟨huc1.symm, hvc1.symm⟩
  have hq12 : q₁ ≠ q₂ := by
    dsimp [q₁, q₂]; split_ifs
    · exact htw
    · exact hc1t3.symm
    · exact hc2w3
    · exact hc12.symm
  let q1' : {z : V // z ≠ u ∧ z ≠ v} := ⟨q₁, hq1_ne_uv⟩
  have hq1_2 : 2 ≤ endCount L' q1' := by
    have heq : q1' = ⟨if G.Adj t₃ c₂ then t₃ else c₂, _⟩ := Subtype.ext rfl
    rw [heq, hq1_ec2]
  obtain ⟨A₁, A₂, R0, hperm0, hA1_end, hA2_end⟩ := exists_two_pieces_ending_at hq1_2
  -- At most one of `A₁, A₂` contains `s(c₁, w₃)`! Pick `P₁ ∈ {A₁, A₂}` avoiding `s(c₁, w₃)`!
  have hex_P1 : ∃ P₁ R', L'.Perm (P₁ :: R') ∧ (q1' = P₁.fst ∨ q1' = P₁.snd) ∧
      s(c₁, w₃) ∉ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet := by
    by_cases h1 : s(c₁, w₃) ∈ Sym2.map Subtype.val '' A₁.walk.toSubgraph.edgeSet
    · have h2 : s(c₁, w₃) ∉ Sym2.map Subtype.val '' A₂.walk.toSubgraph.edgeSet := by
        intro h2
        have hpd0 := pairwiseEdgeDisj_of_perm hperm0 hL'.1
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd0
        have hdisj := Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) (hpd0.1 A₂ (by simp))
        exact Set.disjoint_left.mp hdisj h1 h2
      exact ⟨A₂, A₁ :: R0, hperm0.trans (List.Perm.swap A₂ A₁ R0), hA2_end, h2⟩
    · exact ⟨A₁, A₂ :: R0, hperm0, hA1_end, h1⟩
  obtain ⟨P₁, R', hperm', hP₁_end, hP₁_not_e2⟩ := hex_P1
  have hL'_perm : IsPathListDecomp G' (P₁ :: R') :=
    ⟨pairwiseEdgeDisj_of_perm hperm' hL'.1, (edgeUnion_of_perm hperm').symm.trans hL'.2⟩
  have huncov := c3_uncovered_edges huv hdu hdv hNu hNv htw
  by_cases he1 : G.Adj t₃ c₂
  · -- `e₁_in`: `sub₁ = false, sub₂ = true`! Extend `φ P₁` by `[t₃ - u - v]`, add `Q = [v - c₂ - u - c₁ (- w₃)]`!
    obtain ⟨φ, hφ_ends, hφ_supp, hφ_u, hφ_v, hpd, hunion, hend, hend_u, hend_v⟩ :=
      c3_lift_decomp huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ false true (fun _ => he1) (by simp) hL'_perm
    have hq1_eq : q₁ = t₃ := if_pos he1
    have hP₁_end' : t₃ = (φ P₁).fst ∨ t₃ = (φ P₁).snd := by
      rcases hP₁_end with h | h
      · exact Or.inl (hq1_eq.symm.trans ((congrArg Subtype.val h).trans (hφ_ends P₁).1.symm))
      · exact Or.inr (hq1_eq.symm.trans ((congrArg Subtype.val h).trans (hφ_ends P₁).2.symm))
    let wExt : G.Walk t₃ v := Walk.cons (hu_adj t₃ (by simp)).symm (Walk.cons huv Walk.nil)
    have hwExt_p : wExt.IsPath := by rw [Walk.isPath_def]; simp [wExt, hut3.symm, hvt3.symm, huv_ne]
    have hwExt_e : wExt.toSubgraph.edgeSet = {s(t₃, u), s(u, v)} := by
      ext e; simp only [wExt, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hinter_ext : ∀ z, z ∈ (φ P₁).walk.support → z ∈ wExt.support → z = t₃ := by
      intro z hzP hzW
      simp only [wExt, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
      rcases hzW with rfl | rfl | rfl
      · rfl
      · exfalso; have := ((hφ_u P₁).mp hzP).1; simp at this
      · exfalso; exact hP₁_not_e2 ((hφ_v P₁).mp hzP).2
    obtain ⟨M, hMe, _, hM_ends⟩ := extend_piece_by_walk (φ P₁) hP₁_end' wExt hwExt_p hvt3.symm hinter_ext
    -- Build `Q = [v - c₂ - u - c₁]` (or `[v - c₂ - u - c₁ - w₃]` if `G.Adj c₁ w₃`)!
    have hQ_ex : ∃ Q : PathPiece G, Q.fst = v ∧ Q.snd = q₂ ∧
        Q.walk.toSubgraph.edgeSet = {s(v, c₂), s(c₂, u), s(u, c₁)} ∪ (if G.Adj c₁ w₃ then {s(c₁, w₃)} else ∅) ∧
        (∀ z ∈ Q.walk.support, z = u ∨ z = v ∨ z = c₁ ∨ z = c₂ ∨ (G.Adj c₁ w₃ ∧ z = w₃)) := by
      by_cases he2 : G.Adj c₁ w₃
      · let Q := mkP4 (hv_adj c₂ (by simp)) (hu_adj c₂ (by simp)).symm (hu_adj c₁ (by simp)) he2
          huv_ne.symm hvc1 hvw3 hc12.symm hc2w3 huw3
        refine ⟨Q, rfl, by simp [Q, mkP4, q₂, he2], ?_, ?_⟩
        · ext e; simp only [Q, mkP4, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
            List.mem_cons, List.not_mem_nil, or_false, he2, ↓reduceIte, Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor <;> [rintro (rfl | rfl | rfl | rfl) <;> simp; rintro ((rfl | rfl | rfl) | rfl) <;> simp]
        · intro z hz; simp only [Q, mkP4, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [he2]
      · let Q := mkP3 (hv_adj c₂ (by simp)) (hu_adj c₂ (by simp)).symm (hu_adj c₁ (by simp))
          huv_ne.symm hvc1 hc12.symm
        refine ⟨Q, rfl, by simp [Q, mkP3, q₂, he2], ?_, ?_⟩
        · ext e; simp only [Q, mkP3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
            List.mem_cons, List.not_mem_nil, or_false, he2, ↓reduceIte, Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]
        · intro z hz; simp only [Q, mkP3, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> simp
    obtain ⟨Q, hQf, hQs, hQe, hQsupp⟩ := hQ_ex
    -- Show `wExt`, `Q`, and `edgeUnion ((P₁ :: R').map φ)` are pairwise disjoint and cover `G.edgeSet`!
    have hExt_disj_L : Disjoint wExt.toSubgraph.edgeSet (edgeUnion ((P₁ :: R').map φ)) := by
      rw [hwExt_e, hunion, Set.disjoint_left]
      intro e heE heL
      simp only [Bool.false_eq_true, ↓reduceIte, Set.sdiff_empty, Set.union_empty, Set.mem_union,
        Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at heE heL
      rcases heL with ⟨⟨_, hnuv⟩, _⟩ | hev
      · apply hnuv; rcases heE with rfl | rfl <;> simp
      · rcases heE with rfl | rfl <;> rcases hev with h | h <;>
          rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
    have hQ_disj_L : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion ((P₁ :: R').map φ)) := by
      rw [hQe, hunion, Set.disjoint_left]
      intro e heQ heL
      simp only [Bool.false_eq_true, ↓reduceIte, Set.sdiff_empty, Set.union_empty, Set.mem_union,
        Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at heQ heL
      rcases heQ with heQ0 | heQ2
      · rcases heL with ⟨⟨_, hnuv⟩, _⟩ | hev
        · apply hnuv; rcases heQ0 with rfl | rfl | rfl <;> simp
        · rcases heQ0 with rfl | rfl | rfl <;> rcases hev with h | h <;>
            rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
      · split_ifs at heQ2 with he2
        · subst heQ2
          rcases heL with ⟨_, hnot2⟩ | hev
          · exact hnot2 rfl
          · rcases hev with h | h <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
        · exact Set.notMem_empty _ heQ2
    have hQ_disj_Ext : Disjoint Q.walk.toSubgraph.edgeSet wExt.toSubgraph.edgeSet := by
      rw [hQe, hwExt_e, Set.disjoint_left]
      intro e heQ heE
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at heQ heE
      rcases heQ with heQ0 | heQ2
      · rcases heQ0 with rfl | rfl | rfl <;> rcases heE with h | h <;>
          rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
      · split_ifs at heQ2 with he2
        · subst heQ2
          rcases heE with h | h <;> rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
        · exact Set.notMem_empty _ heQ2
    rw [List.map_cons, PairwiseEdgeDisj, List.pairwise_cons] at hpd
    have hpd_full : PairwiseEdgeDisj (Q :: M :: R'.map φ) := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ?_, hpd.2⟩
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | hPR
        · rw [hMe]
          exact Disjoint.union_right
            (hQ_disj_L.mono_right (Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: R').map φ) => P.walk.toSubgraph.edgeSet) (φ P₁) (by simp)))
            hQ_disj_Ext
        · exact hQ_disj_L.mono_right (Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: R').map φ) => P.walk.toSubgraph.edgeSet) P (by simp [hPR]))
      · intro P hP
        rw [hMe]
        exact Disjoint.union_left (hpd.1 P hP)
          (hExt_disj_L.mono_right (Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: R').map φ) => P.walk.toSubgraph.edgeSet) P (by simp [hP])))
    have hu_full : edgeUnion (Q :: M :: R'.map φ) = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, hMe]
      have hEq : Q.walk.toSubgraph.edgeSet ∪ ((φ P₁).walk.toSubgraph.edgeSet ∪ wExt.toSubgraph.edgeSet ∪ edgeUnion (R'.map φ)) =
          Q.walk.toSubgraph.edgeSet ∪ wExt.toSubgraph.edgeSet ∪ edgeUnion ((P₁ :: R').map φ) := by
        rw [List.map_cons, edgeUnion_cons]; ac_rfl
      rw [hEq, hQe, hwExt_e, hunion]
      ext e
      simp only [Bool.false_eq_true, ↓reduceIte, Set.sdiff_empty, Set.union_empty, Set.mem_union,
        Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (((h | h) | h) | (⟨⟨heG, _⟩, _⟩ | h))
        · rcases h with rfl | rfl | rfl
          · exact hv_adj c₂ (by simp)
          · exact (hu_adj c₂ (by simp)).symm
          · exact hu_adj c₁ (by simp)
        · split_ifs at h with he2
          · rw [h]; exact he2
          · exact absurd h (Set.notMem_empty _)
        · rcases h with rfl | rfl
          · exact (hu_adj t₃ (by simp)).symm
          · exact huv
        · exact heG
        · rcases h with rfl | rfl
          · exact (hv_adj c₁ (by simp)).symm
          · exact hv_adj w₃ (by simp)
      · intro heG
        by_cases huv_e : u ∈ e ∨ v ∈ e
        · have hmem : e ∈ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := ⟨heG, huv_e⟩
          rw [huncov] at hmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inr (Or.inr rfl))
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl Sym2.eq_swap))))
          · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr rfl))
        · by_cases he2_eq : e = s(c₁, w₃)
          · subst he2_eq; have ha : G.Adj c₁ w₃ := heG
            exact Or.inl (Or.inl (Or.inr (by rw [if_pos ha]; rfl)))
          · exact Or.inr (Or.inl ⟨⟨heG, huv_e⟩, he2_eq⟩)
    have hend_full : ∀ w : V, endCount (Q :: M :: R'.map φ) w + (if w = t₃ then 1 else 0) =
        endCount ((P₁ :: R').map φ) w + (if w = v then 2 else 0) + (if w = q₂ then 1 else 0) := by
      intro w
      rw [List.map_cons, endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, hQf, hQs]
      have hM := hM_ends w
      have hQ_eq : (if w = v ∨ w = q₂ then (1 : ℕ) else 0) =
          (if w = v then 1 else 0) + (if w = q₂ then 1 else 0) := by
        by_cases hwv : w = v
        · rw [if_pos (Or.inl hwv), if_pos hwv, if_neg (by rw [hwv]; exact hq2_ne_uv.2.symm)]
        · by_cases hw2 : w = q₂
          · rw [if_pos (Or.inr hw2), if_neg hwv, if_pos hw2]
          · rw [if_neg (by simp [hwv, hw2]), if_neg hwv, if_neg hw2]
      have h2v : (if w = v then (2 : ℕ) else 0) = (if w = v then 1 else 0) + (if w = v then 1 else 0) := by
        split_ifs <;> rfl
      omega
    refine ⟨Q, M :: R'.map φ, ⟨hpd_full, hu_full⟩, hQf, hQs, hQsupp, ?_, ?_, ?_, ?_⟩
    · intro P₂ hP₂_mem hnf hns hne1 hne2
      have hP₂_R : P₂ ∈ R' := by
        rcases List.mem_cons.mp (hperm'.subset hP₂_mem) with rfl | hR
        · exfalso; rcases hP₁_end with h | h
          · exact hnf (congrArg Subtype.val h)
          · exact hns (congrArg Subtype.val h)
        · exact hR
      refine ⟨φ P₂, List.mem_cons_of_mem _ (List.mem_map_of_mem hP₂_R), (hφ_ends P₂).1, (hφ_ends P₂).2, ?_⟩
      intro z hz
      have hzu : z ≠ u := fun h => by subst h; have := ((hφ_u P₂).mp hz).1; simp at this
      have hzv : z ≠ v := fun h => by subst h; exact hne2 ((hφ_v P₂).mp hz).2
      exact ⟨hzu, hzv, (hφ_supp P₂ z hzu hzv).mp hz⟩
    · have h := hend_full u; rw [hend_u, if_neg hut3, if_neg huv_ne, if_neg hq2_ne_uv.1.symm] at h; omega
    · have h := hend_full v; rw [hend_v, if_neg hvt3, if_pos rfl, if_neg hq2_ne_uv.2.symm] at h; omega
    · intro z
      have h := hend_full z.1
      rw [hend z, ← endCount_of_perm hperm' z, if_neg z.2.2] at h
      by_cases hz1 : z.1 = q₁
      · have hz_eq : z = q1' := Subtype.ext hz1
        have hzt : z.1 = t₃ := hz1.trans hq1_eq
        rw [if_pos hzt, if_neg (by rw [hz1]; exact hq12)] at h
        rw [if_pos hz1]
        have hq1_val : endCount L' z = 2 := by rw [hz_eq]; convert hq1_ec2
        omega
      · rw [if_neg (by rw [← hq1_eq]; exact hz1)] at h
        rw [if_neg hz1]
        by_cases hz2 : z.1 = q₂
        · rw [if_pos hz2] at h ⊢; omega
        · rw [if_neg hz2] at h ⊢; omega
  · -- `¬e₁_in`: `sub₁ = true, sub₂ = true`! Extend `φ P₁` by `[c₂ - v]`, add `Q = [v - u - c₁ (- w₃)]`!
    obtain ⟨φ, hφ_ends, hφ_supp, hφ_u, hφ_v, hpd, hunion, hend, hend_u, hend_v⟩ :=
      c3_lift_decomp huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ true true (by simp) (by simp) hL'_perm
    have hq1_eq : q₁ = c₂ := if_neg he1
    have hP₁_end' : c₂ = (φ P₁).fst ∨ c₂ = (φ P₁).snd := by
      rcases hP₁_end with h | h
      · exact Or.inl (hq1_eq.symm.trans ((congrArg Subtype.val h).trans (hφ_ends P₁).1.symm))
      · exact Or.inr (hq1_eq.symm.trans ((congrArg Subtype.val h).trans (hφ_ends P₁).2.symm))
    let wExt : G.Walk c₂ v := Walk.cons (hv_adj c₂ (by simp)).symm Walk.nil
    have hwExt_p : wExt.IsPath := by rw [Walk.isPath_def]; simp [wExt, hvc2.symm]
    have hwExt_e : wExt.toSubgraph.edgeSet = {s(c₂, v)} := by ext e; simp [wExt]
    have hinter_ext : ∀ z, z ∈ (φ P₁).walk.support → z ∈ wExt.support → z = c₂ := by
      intro z hzP hzW
      simp only [wExt, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
      rcases hzW with rfl | rfl
      · rfl
      · exfalso; exact hP₁_not_e2 ((hφ_v P₁).mp hzP).2
    obtain ⟨M, hMe, _, hM_ends⟩ := extend_piece_by_walk (φ P₁) hP₁_end' wExt hwExt_p hvc2.symm hinter_ext
    have hQ_ex : ∃ Q : PathPiece G, Q.fst = v ∧ Q.snd = q₂ ∧
        Q.walk.toSubgraph.edgeSet = {s(v, u), s(u, c₁)} ∪ (if G.Adj c₁ w₃ then {s(c₁, w₃)} else ∅) ∧
        (∀ z ∈ Q.walk.support, z = u ∨ z = v ∨ z = c₁ ∨ z = c₂ ∨ (G.Adj c₁ w₃ ∧ z = w₃)) := by
      by_cases he2 : G.Adj c₁ w₃
      · let Q := mkP3 huv.symm (hu_adj c₁ (by simp)) he2 hvc1 hvw3 huw3
        refine ⟨Q, rfl, by simp [Q, mkP3, q₂, he2], ?_, ?_⟩
        · ext e; simp only [Q, mkP3, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
            List.mem_cons, List.not_mem_nil, or_false, he2, ↓reduceIte, Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor <;> [rintro (rfl | rfl | rfl) <;> simp; rintro ((rfl | rfl) | rfl) <;> simp]
        · intro z hz; simp only [Q, mkP3, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> simp [he2]
      · let Q := mkP2 huv.symm (hu_adj c₁ (by simp)) hvc1
        refine ⟨Q, rfl, by simp [Q, mkP2, q₂, he2], ?_, ?_⟩
        · ext e; simp only [Q, mkP2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
            List.mem_cons, List.not_mem_nil, or_false, he2, ↓reduceIte, Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]
        · intro z hz; simp only [Q, mkP2, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl <;> simp
    obtain ⟨Q, hQf, hQs, hQe, hQsupp⟩ := hQ_ex
    -- Notice `Q.edgeSet ∪ wExt.edgeSet = Q_full.edgeSet` (since `¬G.Adj t₃ c₂`)!
    have hQW_eq : Q.walk.toSubgraph.edgeSet ∪ wExt.toSubgraph.edgeSet =
        {s(c₂, v), s(v, u), s(u, c₁)} ∪
          (if G.Adj t₃ c₂ then {s(t₃, c₂)} else ∅) ∪
          (if G.Adj c₁ w₃ then {s(c₁, w₃)} else ∅) := by
      rw [hQe, hwExt_e, if_neg he1, Set.union_empty]
      have h1 : ({s(v, u), s(u, c₁)} : Set (Sym2 V)) ∪ {s(c₂, v)} = {s(c₂, v), s(v, u), s(u, c₁)} := by
        rw [Set.union_comm, Set.singleton_union]
      rw [← h1]; ac_rfl
    obtain ⟨hQW_disj, hQW_union⟩ := c3_Q_disj_and_union huv hdu hdv hNu hNv htw hQW_eq hunion
    have hQ_disj_Ext : Disjoint Q.walk.toSubgraph.edgeSet wExt.toSubgraph.edgeSet := by
      rw [hQe, hwExt_e, Set.disjoint_left]
      intro e heQ heE; rw [Set.mem_singleton_iff] at heE; subst heE
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at heQ
      rcases heQ with (h | h) | heQ2
      · rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
      · rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
      · split_ifs at heQ2 with he2
        · rcases sym2_eq_iff_or.mp heQ2 with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
        · exact Set.notMem_empty _ heQ2
    rw [List.map_cons, PairwiseEdgeDisj, List.pairwise_cons] at hpd
    have hpd_full : PairwiseEdgeDisj (Q :: M :: R'.map φ) := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ?_, hpd.2⟩
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | hPR
        · rw [hMe]
          exact Disjoint.union_right
            ((Disjoint.mono_left Set.subset_union_left hQW_disj).mono_right
              (Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: R').map φ) => P.walk.toSubgraph.edgeSet) (φ P₁) (by simp)))
            hQ_disj_Ext
        · exact (Disjoint.mono_left Set.subset_union_left hQW_disj).mono_right
            (Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: R').map φ) => P.walk.toSubgraph.edgeSet) P (by simp [hPR]))
      · intro P hP
        rw [hMe]
        exact Disjoint.union_left (hpd.1 P hP)
          ((Disjoint.mono_left Set.subset_union_right hQW_disj).mono_right
            (Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: R').map φ) => P.walk.toSubgraph.edgeSet) P (by simp [hP])))
    have hu_full : edgeUnion (Q :: M :: R'.map φ) = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, hMe]
      have hEq : Q.walk.toSubgraph.edgeSet ∪ ((φ P₁).walk.toSubgraph.edgeSet ∪ wExt.toSubgraph.edgeSet ∪ edgeUnion (R'.map φ)) =
          (Q.walk.toSubgraph.edgeSet ∪ wExt.toSubgraph.edgeSet) ∪ edgeUnion ((P₁ :: R').map φ) := by
        rw [List.map_cons, edgeUnion_cons]; ac_rfl
      rw [hEq]; exact hQW_union
    have hend_full : ∀ w : V, endCount (Q :: M :: R'.map φ) w + (if w = c₂ then 1 else 0) =
        endCount ((P₁ :: R').map φ) w + (if w = v then 2 else 0) + (if w = q₂ then 1 else 0) := by
      intro w
      rw [List.map_cons, endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, hQf, hQs]
      have hM := hM_ends w
      have hQ_eq : (if w = v ∨ w = q₂ then (1 : ℕ) else 0) =
          (if w = v then 1 else 0) + (if w = q₂ then 1 else 0) := by
        by_cases hwv : w = v
        · rw [if_pos (Or.inl hwv), if_pos hwv, if_neg (by rw [hwv]; exact hq2_ne_uv.2.symm)]
        · by_cases hw2 : w = q₂
          · rw [if_pos (Or.inr hw2), if_neg hwv, if_pos hw2]
          · rw [if_neg (by simp [hwv, hw2]), if_neg hwv, if_neg hw2]
      have h2v : (if w = v then (2 : ℕ) else 0) = (if w = v then 1 else 0) + (if w = v then 1 else 0) := by
        split_ifs <;> rfl
      omega
    refine ⟨Q, M :: R'.map φ, ⟨hpd_full, hu_full⟩, hQf, hQs, hQsupp, ?_, ?_, ?_, ?_⟩
    · intro P₂ hP₂_mem hnf hns hne1 hne2
      have hP₂_R : P₂ ∈ R' := by
        rcases List.mem_cons.mp (hperm'.subset hP₂_mem) with rfl | hR
        · exfalso; rcases hP₁_end with h | h
          · exact hnf (congrArg Subtype.val h)
          · exact hns (congrArg Subtype.val h)
        · exact hR
      refine ⟨φ P₂, List.mem_cons_of_mem _ (List.mem_map_of_mem hP₂_R), (hφ_ends P₂).1, (hφ_ends P₂).2, ?_⟩
      intro z hz
      have hzu : z ≠ u := fun h => by subst h; exact hne1 ((hφ_u P₂).mp hz).2
      have hzv : z ≠ v := fun h => by subst h; exact hne2 ((hφ_v P₂).mp hz).2
      exact ⟨hzu, hzv, (hφ_supp P₂ z hzu hzv).mp hz⟩
    · have h := hend_full u; rw [hend_u, if_neg huc2, if_neg huv_ne, if_neg hq2_ne_uv.1.symm] at h; omega
    · have h := hend_full v; rw [hend_v, if_neg hvc2, if_pos rfl, if_neg hq2_ne_uv.2.symm] at h; omega
    · intro z
      have h := hend_full z.1
      rw [hend z, ← endCount_of_perm hperm' z, if_neg z.2.2] at h
      by_cases hz1 : z.1 = q₁
      · have hz_eq : z = q1' := Subtype.ext hz1
        have hzc : z.1 = c₂ := hz1.trans hq1_eq
        rw [if_pos hzc, if_neg (by rw [hz1]; exact hq12)] at h
        rw [if_pos hz1]
        have hq1_val : endCount L' z = 2 := by rw [hz_eq]; convert hq1_ec2
        omega
      · rw [if_neg (by rw [← hq1_eq]; exact hz1)] at h
        rw [if_neg hz1]
        by_cases hz2 : z.1 = q₂
        · rw [if_pos hz2] at h ⊢; omega
        · rw [if_neg hz2] at h ⊢; omega

/-- **Surgery 2M (`c3_surgery_ext1_keep2_merge2`):**
Corollary of `c3_surgery_ext1_keep2`: merges a disjoint piece `P₂ ∈ L'` (ending at `q₂`
and avoiding `V(Q) \ {q₂}` and `{q₁}`) into `Q` at `q₂`!
Result: `ec_G(q₁) = 1, ec_G(v) = 2, ec_G(u) = 0, ec_G(q₂) = ec'(q₂) - 1`, all others unchanged! -/
theorem c3_surgery_ext1_keep2_merge2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hL' : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L')
    (hq1_ec2 : endCount L' ⟨if G.Adj t₃ c₂ then t₃ else c₂, by
      obtain ⟨_, _, huc2, hut3, _, _, hvc2, hvt3, _, _, _, _, _, _, _⟩ :=
        c3_six_distinct huv hdu hdv hNu hNv htw
      split_ifs; exact ⟨hut3.symm, hvt3.symm⟩; exact ⟨huc2.symm, hvc2.symm⟩⟩ = 2)
    {P₂ : PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃)}
    (hP₂_mem : P₂ ∈ L')
    (hP₂_end : (if G.Adj c₁ w₃ then w₃ else c₁) = P₂.fst.1 ∨ (if G.Adj c₁ w₃ then w₃ else c₁) = P₂.snd.1)
    (hP₂_not_q1 : (if G.Adj t₃ c₂ then t₃ else c₂) ≠ P₂.fst.1 ∧ (if G.Adj t₃ c₂ then t₃ else c₂) ≠ P₂.snd.1)
    (hP₂_not_e1 : s(t₃, c₂) ∉ Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet)
    (hP₂_not_e2 : s(c₁, w₃) ∉ Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet)
    (hP₂_avoid : ∀ x ∈ P₂.walk.support,
      x.1 = c₁ ∨ x.1 = c₂ ∨ (G.Adj c₁ w₃ ∧ x.1 = w₃) →
      x.1 = (if G.Adj c₁ w₃ then w₃ else c₁)) :
    let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
    let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L u = 0 ∧ endCount L v = 2 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 =
          if z.1 = q₁ then 1
          else if z.1 = q₂ then endCount L' z - 1
          else endCount L' z) := by
  dsimp only
  let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
  let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
  obtain ⟨_, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, _, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hq2_ne_uv : q₂ ≠ u ∧ q₂ ≠ v := by dsimp [q₂]; split_ifs; exact ⟨huw3.symm, hvw3.symm⟩; exact ⟨huc1.symm, hvc1.symm⟩
  obtain ⟨Q, L_rest, hD, hQf, hQs, hQsupp, hP2_in, hu0, hv2, hz_ec⟩ :=
    c3_surgery_ext1_keep2 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ hL' hq1_ec2
  obtain ⟨P₂G, hP2G_mem, hP2G_f, hP2G_s, hP2G_supp⟩ :=
    hP2_in P₂ hP₂_mem hP₂_not_q1.1 hP₂_not_q1.2 hP₂_not_e1 hP₂_not_e2
  obtain ⟨R, hperm⟩ := list_mem_perm_cons hP2G_mem
  have hP2G_end : q₂ = P₂G.fst ∨ q₂ = P₂G.snd := by rw [hP2G_f, hP2G_s]; exact hP₂_end
  have hQf' : Q.fst = v := hQf
  have hQs' : Q.snd = q₂ := hQs
  obtain ⟨wQ, hwQ_p, hwQ_e, hwQ_s⟩ := piece_walk_cast Q hQf' hQs'
  have hinter : ∀ z, z ∈ P₂G.walk.support → z ∈ wQ.reverse.support → z = q₂ := by
    intro z hzP hzQ
    rw [Walk.support_reverse, List.mem_reverse, hwQ_s z] at hzQ
    obtain ⟨hzu, hzv, x, hx, rfl⟩ := hP2G_supp z hzP
    rcases hQsupp x.1 hzQ with h | h | hrest
    · exact absurd h hzu
    · exact absurd h hzv
    · exact hP₂_avoid x hx hrest
  obtain ⟨M, hMe, _, hM_ends⟩ :=
    extend_piece_by_walk P₂G hP2G_end wQ.reverse hwQ_p.reverse hq2_ne_uv.2 hinter
  have hD_perm : IsPathListDecomp G (Q :: P₂G :: R) :=
    ⟨pairwiseEdgeDisj_of_perm (hperm.cons Q) hD.1, (edgeUnion_of_perm (hperm.cons Q)).symm.trans hD.2⟩
  have hpd_QPR := hD_perm.1
  rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons] at hpd_QPR
  have hrev_e : wQ.reverse.toSubgraph.edgeSet = Q.walk.toSubgraph.edgeSet := by
    rw [← hwQ_e]; ext e; simp
  have hpd_M : PairwiseEdgeDisj (M :: R) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun P hP => ?_, hpd_QPR.2.2⟩
    rw [hMe, hrev_e]
    exact Disjoint.union_left (hpd_QPR.2.1 P hP) (hpd_QPR.1 P (List.mem_cons_of_mem _ hP))
  have hu_M : edgeUnion (M :: R) = G.edgeSet := by
    rw [edgeUnion_cons, hMe, hrev_e, ← hD_perm.2, edgeUnion_cons, edgeUnion_cons]; ac_rfl
  have hend_M : ∀ w : V, endCount (M :: R) w + (if w = q₂ then 2 else 0) =
      endCount (Q :: L_rest) w := by
    intro w
    rw [endCount_of_perm (hperm.cons Q) w, endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, hQf', hQs']
    have hM := hM_ends w
    have hQ_eq : (if w = v ∨ w = q₂ then (1 : ℕ) else 0) =
        (if w = v then 1 else 0) + (if w = q₂ then 1 else 0) := by
      by_cases hwv : w = v
      · rw [if_pos (Or.inl hwv), if_pos hwv, if_neg (by rw [hwv]; exact hq2_ne_uv.2.symm)]
      · by_cases hw2 : w = q₂
        · rw [if_pos (Or.inr hw2), if_neg hwv, if_pos hw2]
        · rw [if_neg (by simp [hwv, hw2]), if_neg hwv, if_neg hw2]
    have h2q : (if w = q₂ then (2 : ℕ) else 0) = (if w = q₂ then 1 else 0) + (if w = q₂ then 1 else 0) := by
      split_ifs <;> rfl
    omega
  refine ⟨M :: R, ⟨hpd_M, hu_M⟩, ?_, ?_, ?_⟩
  · have h := hend_M u; rw [hu0, if_neg hq2_ne_uv.1.symm] at h; omega
  · have h := hend_M v; rw [hv2, if_neg hq2_ne_uv.2.symm] at h; omega
  · intro z
    have h := hend_M z.1
    have hz_eq := hz_ec z
    change endCount (Q :: L_rest) z.1 =
        if z.1 = q₁ then 1 else if z.1 = q₂ then endCount L' z + 1 else endCount L' z at hz_eq
    rw [hz_eq] at h
    have hq12 : q₁ ≠ q₂ := by
      dsimp [q₁, q₂]; split_ifs
      · exact htw
      · exact hc1t3.symm
      · exact hc2w3
      · exact hc12.symm
    change endCount (M :: R) z.1 =
        if z.1 = q₁ then 1 else if z.1 = q₂ then endCount L' z - 1 else endCount L' z
    by_cases hz1 : z.1 = q₁
    · simp only [hz1, hq12, ↓reduceIte] at h ⊢; omega
    · by_cases hz2 : z.1 = q₂
      · simp only [hz2, hq12.symm, ↓reduceIte] at h ⊢; omega
      · simp only [hz1, hz2, ↓reduceIte] at h ⊢; omega

end Erdos583.C1HCC3
