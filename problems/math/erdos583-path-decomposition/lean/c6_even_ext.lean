import C6AllOdd
import C6MinCE

/-!
# Unconditional `g = 1, 2, 3` Path Decompositions & `PTree` Theorems (`C6EvenExt`)

Built on top of `C6AllOdd` (`lovasz_all_odd_list`, `absorb_uncovered_edge`) and `C6MinCE`
(`attachLeaf`, `leaf_attachment_endpoint`):

1. `path_decomp_two_even` (`g = 2`, connected): `n / 2` paths with `endCount a = 2`,
   `endCount b = 0`, and `endCount v = 1` for all `v ∉ {a, b}`.
2. `pTree_of_two_even`: Unconditional `PTree B` for every connected graph with 2 even vertices!
3. `lovasz_one_even_list` & `lovasz_one_even` (`g = 1`, any finite graph): `n / 2` paths with
   `endCount z = 0` and `endCount v = 1` for all `v ≠ z`.
4. `pTree_of_one_even`: Unconditional `PTree B` for every connected graph with 1 even vertex (`n ≥ 2`)!
5. `erdos_583_of_at_most_three_even`: Unconditional Erdős 583 (`≤ ⌈n/2⌉` paths) for every
   connected graph with at most 3 even-degree vertices (`g ≤ 3`)!
-/

set_option linter.style.moduleDocstring false

namespace Erdos583.C6AllOdd

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C6MinCE
  Erdos583.C5BlockReduction Erdos583.C5BlockExt

/-! ## 0. Small List / Path Helpers -/

lemma getVert_inj_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) : i = j := by
  have hlen : p.support.length = p.length + 1 := Walk.length_support p
  have hi' : i < p.support.length := by omega
  have hj' : j < p.support.length := by omega
  have hgi : p.support[i]'hi' = p.getVert i := (Walk.getVert_eq_support_getElem p hi).symm
  have hgj : p.support[j]'hj' = p.getVert j := (Walk.getVert_eq_support_getElem p hj).symm
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp (by rw [hgi, hgj, heq])

lemma endCount_map_eq_zero_of_not_mem_range {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    (L : List (PathPiece G)) {y : W} (hy : ∀ x : V, f x ≠ y) :
    endCount (L.map (PathPiece.map f hf)) y = 0 := by
  induction L with
  | nil => rfl
  | cons P rest ih =>
    rw [List.map_cons, endCount_cons, ih]
    have h1 : y ≠ f P.fst := fun h => hy P.fst h.symm
    have h2 : y ≠ f P.snd := fun h => hy P.snd h.symm
    simp [PathPiece.map, h1, h2]

lemma pairwiseEdgeDisj_append_iff {V : Type*} {G : SimpleGraph V}
    (L₁ L₂ : List (PathPiece G)) :
    PairwiseEdgeDisj (L₁ ++ L₂) ↔
      PairwiseEdgeDisj L₁ ∧ PairwiseEdgeDisj L₂ ∧
      (∀ P ∈ L₁, ∀ Q ∈ L₂, Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) := by
  exact List.pairwise_append

lemma edgeUnion_append {V : Type*} {G : SimpleGraph V}
    (L₁ L₂ : List (PathPiece G)) :
    edgeUnion (L₁ ++ L₂) = edgeUnion L₁ ∪ edgeUnion L₂ := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, Set.mem_union, List.mem_append, exists_prop]
  constructor
  · rintro ⟨P, h1 | h2, he⟩
    · exact Or.inl ⟨P, h1, he⟩
    · exact Or.inr ⟨P, h2, he⟩
  · rintro (⟨P, h1, he⟩ | ⟨P, h2, he⟩)
    · exact ⟨P, Or.inl h1, he⟩
    · exact ⟨P, Or.inr h2, he⟩

lemma endCount_append {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L₁ L₂ : List (PathPiece G)) (v : V) :
    endCount (L₁ ++ L₂) v = endCount L₁ v + endCount L₂ v := by
  unfold endCount
  exact List.countP_append

lemma extract_endpoint_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L) {z : V} (hz : 1 ≤ endCount L z) :
    ∃ (P : PathPiece G) (L_rest : List (PathPiece G)),
      (z = P.fst ∨ z = P.snd) ∧
      L.length = L_rest.length + 1 ∧
      PairwiseEdgeDisj (P :: L_rest) ∧
      edgeUnion (P :: L_rest) = edgeUnion L ∧
      (∀ v : V, endCount (P :: L_rest) v = endCount L v) := by
  have hpos : 0 < L.countP (fun P => decide (z = P.fst ∨ z = P.snd)) := by
    unfold endCount at hz; omega
  obtain ⟨P, hPL, hPz⟩ := List.countP_pos_iff.mp hpos
  obtain ⟨La, Lb, rfl⟩ := List.append_of_mem hPL
  refine ⟨P, La ++ Lb, of_decide_eq_true hPz, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · have h1 := (pairwiseEdgeDisj_append_iff La (P :: Lb)).mp hL
    have h2 := List.pairwise_cons.mp h1.2.1
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨?_, (pairwiseEdgeDisj_append_iff La Lb).mpr ⟨h1.1, h2.2, fun Q hQ R hR =>
      h1.2.2 Q hQ R (List.mem_cons_of_mem P hR)⟩⟩
    intro Q hQ
    rcases List.mem_append.mp hQ with hQa | hQb
    · exact (h1.2.2 Q hQa P List.mem_cons_self).symm
    · exact h2.1 Q hQb
  · rw [edgeUnion_cons, edgeUnion_append, edgeUnion_append, edgeUnion_cons]
    ext e
    simp only [Set.mem_union]
    tauto
  · intro v
    rw [endCount_cons, endCount_append, endCount_append, endCount_cons]
    omega

/-! ## 1. `g = 2`: Unconditional `n / 2` Path Decomposition & `PTree` -/

/-- **`path_decomp_two_even` (`g = 2`):**
For any connected graph `G` whose ONLY two even-degree vertices are `a ≠ b`, `G` decomposes into
`Fintype.card V / 2` edge-disjoint simple paths with `endCount L a = 2`, `endCount L b = 0`, and
`endCount L v = 1` for every `v ∉ {a, b}`! -/
theorem path_decomp_two_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {a b : V} (hab : a ≠ b)
    (ha : Even (G.degree a)) (hb : Even (G.degree b))
    (hodd : ∀ v : V, v ≠ a → v ≠ b → Odd (G.degree v)) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length = Fintype.card V / 2 ∧
      endCount L a = 2 ∧
      endCount L b = 0 ∧
      (∀ v : V, v ≠ a → v ≠ b → endCount L v = 1) := by
  classical
  -- Step 1: Pick a simple path `p` from `a` to `b` in `G`.
  obtain ⟨w_ab⟩ := hG a b
  let p := w_ab.toPath.val
  have hp : p.IsPath := w_ab.toPath.property
  have hnil : ¬ p.Nil := fun h => hab (Walk.Nil.eq h)
  have hplen_pos : 1 ≤ p.length := by
    cases p with
    | nil => exact absurd rfl hab
    | cons _ _ => simp
  -- Step 2: Delete `E(p)` from `G` — every vertex has ODD degree in `G'`!
  let G' := delEdges G p.toSubgraph.edgeSet
  have hG'_le : G' ≤ G := delEdges_le G _
  have hG'_odd : ∀ v : V, Odd (G'.degree v) := by
    intro v
    have hrel : G'.degree v + (incEdges p.toSubgraph v).card = G.degree v :=
      degree_delEdges_subgraph G p.toSubgraph v
    by_cases hva : v = a
    · subst hva
      have h1 : (incEdges p.toSubgraph v).card = 1 := card_incEdges_startpoint_of_isPath hp hab
      rcases ha with ⟨k, hk⟩
      have hpos : 1 ≤ G.degree v := by omega
      exact ⟨k - 1, by omega⟩
    · by_cases hvb : v = b
      · subst hvb
        have h1 : (incEdges p.toSubgraph v).card = 1 := card_incEdges_endpoint_of_isPath hp hab
        rcases hb with ⟨k, hk⟩
        have hpos : 1 ≤ G.degree v := by omega
        exact ⟨k - 1, by omega⟩
      · have hev := even_incEdges_of_isPath_of_ne_endpoints hp hva hvb
        rcases hodd v hva hvb with ⟨k, hk⟩
        rcases hev with ⟨r, hr⟩
        exact ⟨k - r, by omega⟩
  -- Step 3: Apply `lovasz_all_odd_list` to `G'` and map into `G`.
  obtain ⟨L₀', hL₀'_dec, hL₀'_len, hL₀'_end⟩ := lovasz_all_odd_list G' hG'_odd
  let L₀ : List (PathPiece G) :=
    L₀'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
  have hL₀_len : L₀.length = Fintype.card V / 2 := by simp [L₀, hL₀'_len]
  have hL₀_disj : PairwiseEdgeDisj L₀ :=
    hL₀'_dec.1.map (homLe hG'_le) (homLe_injective hG'_le)
  have hL₀_union : edgeUnion L₀ = G.edgeSet \ p.toSubgraph.edgeSet := by
    rw [edgeUnion_map, hL₀'_dec.2, delEdges_edgeSet]
    ext e
    simp only [Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      have heq : Sym2.map (homLe hG'_le) e₀ = e₀ := by
        induction e₀ using Sym2.ind with | _ x y => rfl
      rwa [heq]
    · intro he
      refine ⟨e, he, ?_⟩
      induction e using Sym2.ind with | _ x y => rfl
  have hL₀_end : ∀ v : V, endCount L₀ v = 1 := by
    intro v
    have h := endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) L₀' v
    exact h.trans (hL₀'_end v)
  -- Step 4: Absorb the edges of `p` sequentially from `a` to `b`!
  let r := p.length
  have hpe_distinct : ∀ i j : ℕ, i < r → j < r → i ≠ j →
      s(p.getVert i, p.getVert (i + 1)) ≠ s(p.getVert j, p.getVert (j + 1)) := by
    intro i j hi hj hij
    have hnd := hp.isTrail.edges_nodup
    have hlen_e : p.edges.length = r := Walk.length_edges p
    have hgi : p.edges[i]'(by omega) = s(p.getVert i, p.getVert (i + 1)) :=
      getElem_edges_eq_mk p i (by omega)
    have hgj : p.edges[j]'(by omega) = s(p.getVert j, p.getVert (j + 1)) :=
      getElem_edges_eq_mk p j (by omega)
    rw [← hgi, ← hgj]
    exact fun h => hij ((List.Nodup.getElem_inj_iff hnd).mp h)
  have hpe_in_p : ∀ i : ℕ, i < r → s(p.getVert i, p.getVert (i + 1)) ∈ p.toSubgraph.edgeSet :=
    fun i hi => p.toSubgraph_adj_getVert hi
  have hne_a : ∀ i : ℕ, 1 ≤ i → i ≤ r → p.getVert i ≠ a := by
    intro i hi1 hir heq
    have h0 : p.getVert 0 = a := Walk.getVert_zero p
    have := getVert_inj_of_isPath hp hir (Nat.zero_le _) (heq.trans h0.symm)
    omega
  have hstep_loop : ∀ k : ℕ, k ≤ r →
      ∃ L : List (PathPiece G),
        L.length = Fintype.card V / 2 ∧
        PairwiseEdgeDisj L ∧
        edgeUnion L = (G.edgeSet \ p.toSubgraph.edgeSet) ∪
          {e : Sym2 V | ∃ i < k, e = s(p.getVert i, p.getVert (i + 1))} ∧
        (if k = 0 then (∀ v : V, endCount L v = 1)
         else endCount L a = 2 ∧ endCount L (p.getVert k) = 0 ∧
           ∀ v : V, v ≠ a → v ≠ p.getVert k → endCount L v = 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨L₀, hL₀_len, hL₀_disj, ?_, ?_⟩
      · rw [hL₀_union]; ext e; simp
      · simp [hL₀_end]
    | succ k ihk =>
      intro hk_le
      obtain ⟨Lk, hLk_len, hLk_disj, hLk_union, hLk_end⟩ := ihk (by omega)
      have hk_lt : k < r := by omega
      have hadj_k : G.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ hk_lt
      have hnot_k : s(p.getVert k, p.getVert (k + 1)) ∉ edgeUnion Lk := by
        rw [hLk_union, Set.mem_union]
        rintro (⟨_, hnotp⟩ | ⟨i, hi, heq⟩)
        · exact hnotp (hpe_in_p k hk_lt)
        · exact hpe_distinct k i hk_lt (by omega) (by omega) heq
      have hend_pos : ∀ v : V, v ≠ p.getVert k → 1 ≤ endCount Lk v := by
        intro v hvk
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte] at hLk_end
          rw [hLk_end v]
        · simp only [hk0, ↓reduceIte] at hLk_end
          by_cases hva : v = a
          · rw [hva, hLk_end.1]; omega
          · rw [hLk_end.2.2 v hva hvk]
      obtain ⟨Lk', hLk'_len, hLk'_disj, hLk'_union, hLk'_p, hLk'_y, hLk'_other⟩ :=
        absorb_uncovered_edge Lk hLk_disj (p.getVert k) (p.getVert (k + 1))
          hadj_k hnot_k hend_pos
      refine ⟨Lk', hLk'_len.trans hLk_len, hLk'_disj, ?_, ?_⟩
      · rw [hLk'_union, hLk_union]
        ext e
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (rfl | hdiff | ⟨i, hi, rfl⟩)
          · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
          · exact Or.inl hdiff
          · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
        · rintro (hdiff | ⟨i, hi, rfl⟩)
          · exact Or.inr (Or.inl hdiff)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact Or.inr (Or.inr ⟨i, hlt, rfl⟩)
            · exact Or.inl rfl
      · simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hne_k1_a : p.getVert (k + 1) ≠ a := hne_a (k + 1) (by omega) hk_le
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte] at hLk_end
          have hgv0 : p.getVert 0 = a := Walk.getVert_zero p
          rw [hgv0] at hLk'_p hLk'_other
          refine ⟨by rw [hLk'_p, hLk_end a], ?_, ?_⟩
          · have h1 := hLk'_y; rw [hLk_end (p.getVert 1)] at h1; omega
          · intro v hva hv1; rw [hLk'_other v hva hv1, hLk_end v]
        · simp only [hk0, ↓reduceIte] at hLk_end
          have hne_k_a : p.getVert k ≠ a := hne_a k (by omega) (by omega)
          refine ⟨?_, ?_, ?_⟩
          · rw [hLk'_other a hne_k_a.symm hne_k1_a.symm, hLk_end.1]
          · have h1 := hLk'_y
            rw [hLk_end.2.2 (p.getVert (k + 1)) hne_k1_a hadj_k.ne.symm] at h1
            omega
          · intro v hva hv1
            by_cases hvk : v = p.getVert k
            · rw [hvk, hLk'_p, hLk_end.2.1]
            · rw [hLk'_other v hvk hv1, hLk_end.2.2 v hva hvk]
  obtain ⟨L, hL_len, hL_disj, hL_union, hL_end⟩ := hstep_loop r le_rfl
  have hr_ne0 : r ≠ 0 := by omega
  simp only [hr_ne0, ↓reduceIte] at hL_end
  have hgv_r : p.getVert r = b := p.getVert_length
  rw [hgv_r] at hL_end
  refine ⟨L, ⟨hL_disj, ?_⟩, hL_len, hL_end.1, hL_end.2.1, hL_end.2.2⟩
  rw [hL_union]
  ext e
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨heG, _⟩ | ⟨i, hi, rfl⟩)
    · exact heG
    · exact p.adj_getVert_succ hi
  · intro heG
    by_cases hep : e ∈ p.toSubgraph.edgeSet
    · right
      induction e using Sym2.ind with | _ x y =>
      rw [Subgraph.mem_edgeSet, Walk.toSubgraph_adj_iff] at hep
      rcases hep with ⟨i, heq, hi⟩
      exact ⟨i, hi, heq.symm⟩
    · exact Or.inl ⟨heG, hep⟩

/-- **Unconditional `PTree` for EVERY Connected Graph with Exactly 2 Even-Degree Vertices!** -/
theorem pTree_of_two_even {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hB : B.Connected) {a b : W} (hab : a ≠ b)
    (ha : Even (B.degree a)) (hb : Even (B.degree b))
    (hodd : ∀ v : W, v ≠ a → v ≠ b → Odd (B.degree v)) :
    PTree B := by
  obtain ⟨Lab, hLab, _, hLab_a, hLab_b, hLab_other⟩ :=
    path_decomp_two_even B hB hab ha hb hodd
  obtain ⟨Lba, hLba, _, hLba_b, hLba_a, hLba_other⟩ :=
    path_decomp_two_even B hB hab.symm hb ha (fun v hvb hva => hodd v hva hvb)
  intro y t ht
  have hcard_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
  -- Helper: bound `∑ v ∈ univ.erase y, dist(endCount L v, t v)` in the 3 cases!
  by_cases hya : y = a
  · subst hya
    by_cases htb : t b ≤ 1
    · refine ⟨Lab, hLab, ?_, ?_⟩
      · have hsum : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lab v) (t v) ≤
            Fintype.card W - 1 := by
          calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lab v) (t v)
              ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                have htv : t v ≤ 2 := ht v hvy
                by_cases hvb : v = b
                · subst hvb; rw [hLab_b]; unfold Nat.dist; omega
                · rw [hLab_other v hvy hvb]; unfold Nat.dist; omega
            _ = (Finset.univ.erase y).card := by simp
            _ = Fintype.card W - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
        omega
      · have hsum : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lab v) (t v) ≤
            Fintype.card W - 1 := by
          calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lab v) (t v)
              ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                have htv : t v ≤ 2 := ht v hvy
                by_cases hvb : v = b
                · subst hvb; rw [hLab_b]; unfold Nat.dist; omega
                · rw [hLab_other v hvy hvb]; unfold Nat.dist; omega
            _ = (Finset.univ.erase y).card := by simp
            _ = Fintype.card W - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
        rw [hLab_a]; omega
    · have htb2 : t b = 2 := by have := ht b hab.symm; omega
      refine ⟨Lba, hLba, ?_, ?_⟩
      · have hsum : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lba v) (t v) ≤
            Fintype.card W - 1 := by
          calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lba v) (t v)
              ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                have htv : t v ≤ 2 := ht v hvy
                by_cases hvb : v = b
                · subst hvb; rw [hLba_b, htb2]; simp [Nat.dist]
                · rw [hLba_other v hvb hvy]; unfold Nat.dist; omega
            _ = (Finset.univ.erase y).card := by simp
            _ = Fintype.card W - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
        omega
      · have hsum : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lba v) (t v) ≤
            Fintype.card W - 1 := by
          calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lba v) (t v)
              ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                have htv : t v ≤ 2 := ht v hvy
                by_cases hvb : v = b
                · subst hvb; rw [hLba_b, htb2]; simp [Nat.dist]
                · rw [hLba_other v hvb hvy]; unfold Nat.dist; omega
            _ = (Finset.univ.erase y).card := by simp
            _ = Fintype.card W - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
        rw [hLba_a]; omega
  · by_cases hyb : y = b
    · subst hyb
      by_cases hta : t a ≤ 1
      · refine ⟨Lba, hLba, ?_, ?_⟩
        · have hsum : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lba v) (t v) ≤
              Fintype.card W - 1 := by
            calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lba v) (t v)
                ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                  have htv : t v ≤ 2 := ht v hvy
                  by_cases hva : v = a
                  · subst hva; rw [hLba_a]; unfold Nat.dist; omega
                  · rw [hLba_other v hvy hva]; unfold Nat.dist; omega
              _ = (Finset.univ.erase y).card := by simp
              _ = Fintype.card W - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
          omega
        · have hsum : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lba v) (t v) ≤
              Fintype.card W - 1 := by
            calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lba v) (t v)
                ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                  have htv : t v ≤ 2 := ht v hvy
                  by_cases hva : v = a
                  · subst hva; rw [hLba_a]; unfold Nat.dist; omega
                  · rw [hLba_other v hvy hva]; unfold Nat.dist; omega
              _ = (Finset.univ.erase y).card := by simp
              _ = Fintype.card W - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
          rw [hLba_b]; omega
      · have hta2 : t a = 2 := by have := ht a hab; omega
        refine ⟨Lab, hLab, ?_, ?_⟩
        · have hsum : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lab v) (t v) ≤
              Fintype.card W - 1 := by
            calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lab v) (t v)
                ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                  have htv : t v ≤ 2 := ht v hvy
                  by_cases hva : v = a
                  · subst hva; rw [hLab_a, hta2]; simp [Nat.dist]
                  · rw [hLab_other v hva hvy]; unfold Nat.dist; omega
              _ = (Finset.univ.erase y).card := by simp
              _ = Fintype.card W - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
          omega
        · have hsum : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lab v) (t v) ≤
              Fintype.card W - 1 := by
            calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lab v) (t v)
                ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                  have htv : t v ≤ 2 := ht v hvy
                  by_cases hva : v = a
                  · subst hva; rw [hLab_a, hta2]; simp [Nat.dist]
                  · rw [hLab_other v hva hvy]; unfold Nat.dist; omega
              _ = (Finset.univ.erase y).card := by simp
              _ = Fintype.card W - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
          rw [hLab_b]; omega
    · -- Case 3: `y ∉ {a, b}`. Both `a, b ∈ univ.erase y`!
      have ha_mem : a ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨Ne.symm hya, Finset.mem_univ _⟩
      have hb_mem : b ∈ (Finset.univ.erase y).erase a :=
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨Ne.symm hyb, Finset.mem_univ _⟩⟩
      have hcard_rest : (((Finset.univ.erase y).erase a).erase b).card + 3 = Fintype.card W := by
        rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem,
            Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
        have h3 : 3 ≤ Fintype.card W := by
          have hsub : ({y, a, b} : Finset W).card ≤ Fintype.card W := Finset.card_le_univ _
          have hc3 : ({y, a, b} : Finset W).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hab]
            · simp [hya, hyb]
          omega
        omega
      have hta_le : t a ≤ 2 := ht a (Ne.symm hya)
      have htb_le : t b ≤ 2 := ht b (Ne.symm hyb)
      have hsum_split : ∀ L : List (PathPiece B),
          (∀ v, v ≠ a → v ≠ b → endCount L v = 1) →
          ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤
            Nat.dist (endCount L a) (t a) + Nat.dist (endCount L b) (t b) +
            (((Finset.univ.erase y).erase a).erase b).card := by
        intro L hLo
        rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ hb_mem]
        have hrest : ∑ v ∈ ((Finset.univ.erase y).erase a).erase b, Nat.dist (endCount L v) (t v) ≤
            (((Finset.univ.erase y).erase a).erase b).card := by
          calc ∑ v ∈ ((Finset.univ.erase y).erase a).erase b, Nat.dist (endCount L v) (t v)
              ≤ ∑ _v ∈ ((Finset.univ.erase y).erase a).erase b, 1 := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
                have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
                have hvy : v ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).1
                have htv : t v ≤ 2 := ht v hvy
                rw [hLo v hva hvb]; unfold Nat.dist; omega
            _ = (((Finset.univ.erase y).erase a).erase b).card := by simp
        omega
      by_cases hcmp : t b ≤ t a
      · refine ⟨Lab, hLab, ?_, ?_⟩
        · have hs := hsum_split Lab hLab_other
          rw [hLab_a, hLab_b] at hs
          have hd : Nat.dist 2 (t a) + Nat.dist 0 (t b) ≤ 2 := by unfold Nat.dist; omega
          omega
        · have hs := hsum_split Lab hLab_other
          rw [hLab_a, hLab_b] at hs
          have hd : Nat.dist 2 (t a) + Nat.dist 0 (t b) ≤ 2 := by unfold Nat.dist; omega
          rw [hLab_other y hya hyb]; omega
      · refine ⟨Lba, hLba, ?_, ?_⟩
        · have hs := hsum_split Lba (fun v hva hvb => hLba_other v hvb hva)
          rw [hLba_a, hLba_b] at hs
          have hd : Nat.dist 0 (t a) + Nat.dist 2 (t b) ≤ 2 := by unfold Nat.dist; omega
          omega
        · have hs := hsum_split Lba (fun v hva hvb => hLba_other v hvb hva)
          rw [hLba_a, hLba_b] at hs
          have hd : Nat.dist 0 (t a) + Nat.dist 2 (t b) ≤ 2 := by unfold Nat.dist; omega
          rw [hLba_other y hyb hya]; omega

/-! ## 2. `g = 1`: Unconditional `lovasz_one_even` & `PTree` -/

/-- **`lovasz_one_even_list` (`g = 1`, List/PathPiece form):**
For ANY finite simple graph `G` with a unique even-degree vertex `z`, `G` decomposes into
`Fintype.card V / 2` edge-disjoint simple paths with `endCount L z = 0` and `endCount L v = 1`
for every `v ≠ z`! -/
theorem lovasz_one_even_list {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hz : Even (G.degree z)) (hodd : ∀ v : V, v ≠ z → Odd (G.degree v)) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length = Fintype.card V / 2 ∧
      endCount L z = 0 ∧
      (∀ v : V, v ≠ z → endCount L v = 1) := by
  classical
  suffices ∀ (m : ℕ) {W : Type u} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj] (z : W),
      G.edgeFinset.card = m →
      Even (G.degree z) →
      (∀ v : W, v ≠ z → Odd (G.degree v)) →
      ∃ L : List (PathPiece G),
        IsPathListDecomp G L ∧
        L.length = Fintype.card W / 2 ∧
        endCount L z = 0 ∧
        (∀ v : W, v ≠ z → endCount L v = 1) from
    this G.edgeFinset.card G z rfl hz hodd
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W _ _ G _ z hm hz hodd
    by_cases hdeg0 : G.degree z = 0
    · -- Case 1: `z` is isolated! Apply `lovasz_all_odd_list` to `G - z`!
      have hno_adj : ∀ u : W, ¬ G.Adj z u := by
        intro u hu
        have : u ∈ G.neighborFinset z := (mem_neighborFinset G z u).mpr hu
        have hpos : 0 < (G.neighborFinset z).card := Finset.card_pos.mpr ⟨u, this⟩
        rw [card_neighborFinset_eq_degree] at hpos; omega
      let S : Set W := {v | v ≠ z}
      let Gz := G.induce S
      have hGz_odd : ∀ x : S, Odd (Gz.degree x) := by
        intro x
        have hdeg_eq : Gz.degree x = G.degree x.val := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun (y : S) _ => y.val) ?_ ?_ ?_
          · intro y hy
            rw [mem_neighborFinset] at hy ⊢
            exact hy
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro u hu
            rw [mem_neighborFinset] at hu
            have huz : u ≠ z := fun h => hno_adj x.val (h ▸ hu.symm)
            exact ⟨⟨u, huz⟩, (mem_neighborFinset _ _ _).mpr hu, rfl⟩
        rw [hdeg_eq]
        exact hodd x.val x.property
      obtain ⟨L', hL'_dec, hL'_len, hL'_end⟩ := lovasz_all_odd_list Gz hGz_odd
      let f : Gz →g G := indHom G S
      have hf : Function.Injective f := Subtype.val_injective
      let L := L'.map (PathPiece.map f hf)
      have hcard_S : Fintype.card S + 1 = Fintype.card W := by
        have h : Fintype.card S = Fintype.card W - Fintype.card {v : W // v = z} :=
          Fintype.card_subtype_compl (fun v : W => v = z)
        have h1 : Fintype.card {v : W // v = z} = 1 := Fintype.card_unique
        have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨z⟩
        omega
      have hev_S : Even (Fintype.card S) := by
        have h := even_card_oddVerts Gz
        have hall : oddVerts Gz = Finset.univ := by ext x; simp [oddVerts, hGz_odd x]
        rw [hall, Finset.card_univ] at h
        exact h
      refine ⟨L, ⟨hL'_dec.1.map f hf, ?_⟩, ?_, ?_, ?_⟩
      · rw [edgeUnion_map, hL'_dec.2]
        ext e
        simp only [Set.mem_image]
        induction e using Sym2.ind with | _ a b =>
        constructor
        · rintro ⟨e₀, he₀, heq⟩
          induction e₀ using Sym2.ind with | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he₀
          · exact he₀.symm
        · intro hab
          have haz : a ≠ z := fun h => hno_adj b (h ▸ hab)
          have hbz : b ≠ z := fun h => hno_adj a (h ▸ hab.symm)
          exact ⟨s(⟨a, haz⟩, ⟨b, hbz⟩), hab, rfl⟩
      · rw [List.length_map, hL'_len]
        rcases hev_S with ⟨k, hk⟩; omega
      · exact endCount_map_eq_zero_of_not_mem_range f hf L' (fun x => x.property)
      · intro v hvz
        have h := endCount_map_apply f hf L' ⟨v, hvz⟩
        exact h.trans (hL'_end ⟨v, hvz⟩)
    · by_cases hcyc : ∃ c : G.Walk z z, c.IsCycle
      · -- Case 2: There is a simple cycle `c` through `z`!
        rcases hcyc with ⟨c, hc⟩
        let G' := delEdges G c.toSubgraph.edgeSet
        have hG'_le : G' ≤ G := delEdges_le G _
        have hG'_z : Even (G'.degree z) := by
          have hrel : G'.degree z + (incEdges c.toSubgraph z).card = G.degree z :=
            degree_delEdges_subgraph G c.toSubgraph z
          have hev := even_incEdges_of_isCycle hc z
          rcases hz with ⟨a, ha⟩
          rcases hev with ⟨b, hb⟩
          exact ⟨a - b, by omega⟩
        have hG'_odd : ∀ v : W, v ≠ z → Odd (G'.degree v) := by
          intro v hvz
          have hrel : G'.degree v + (incEdges c.toSubgraph v).card = G.degree v :=
            degree_delEdges_subgraph G c.toSubgraph v
          have hev := even_incEdges_of_isCycle hc v
          rcases hodd v hvz with ⟨a, ha⟩
          rcases hev with ⟨b, hb⟩
          exact ⟨a - b, by omega⟩
        have hG'_lt : G'.edgeFinset.card < m := by
          rw [← hm]
          exact card_edgeFinset_delEdges_lt G c.toSubgraph.edgeSet (e := s(z, c.snd))
            (c.adj_snd hc.not_nil) (c.toSubgraph_adj_snd hc.not_nil)
        obtain ⟨L₀', hL₀'_dec, hL₀'_len, hL₀'_z, hL₀'_end⟩ :=
          ih G'.edgeFinset.card hG'_lt G' z rfl hG'_z hG'_odd
        let L₀ : List (PathPiece G) :=
          L₀'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
        have hL₀_len : L₀.length = Fintype.card W / 2 := by simp [L₀, hL₀'_len]
        have hL₀_disj : PairwiseEdgeDisj L₀ :=
          hL₀'_dec.1.map (homLe hG'_le) (homLe_injective hG'_le)
        have hL₀_union : edgeUnion L₀ = G.edgeSet \ c.toSubgraph.edgeSet := by
          rw [edgeUnion_map, hL₀'_dec.2, delEdges_edgeSet]
          ext e
          simp only [Set.mem_image]
          constructor
          · rintro ⟨e₀, he₀, rfl⟩
            have heq : Sym2.map (homLe hG'_le) e₀ = e₀ := by
              induction e₀ using Sym2.ind with | _ a b => rfl
            rwa [heq]
          · intro he
            refine ⟨e, he, ?_⟩
            induction e using Sym2.ind with | _ a b => rfl
        have hL₀_z : endCount L₀ z = 0 := by
          have h := endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) L₀' z
          exact h.trans hL₀'_z
        have hL₀_end : ∀ v : W, v ≠ z → endCount L₀ v = 1 := by
          intro v hvz
          have h := endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) L₀' v
          exact h.trans (hL₀'_end v hvz)
        let r := c.length
        have hr3 : 3 ≤ r := hc.three_le_length
        have hce_distinct : ∀ i j : ℕ, i < r → j < r → i ≠ j →
            s(c.getVert i, c.getVert (i + 1)) ≠ s(c.getVert j, c.getVert (j + 1)) := by
          intro i j hi hj hij
          have hnd := hc.isTrail.edges_nodup
          have hlen_e : c.edges.length = r := Walk.length_edges c
          have hgi : c.edges[i]'(by omega) = s(c.getVert i, c.getVert (i + 1)) :=
            getElem_edges_eq_mk c i (by omega)
          have hgj : c.edges[j]'(by omega) = s(c.getVert j, c.getVert (j + 1)) :=
            getElem_edges_eq_mk c j (by omega)
          rw [← hgi, ← hgj]
          exact fun h => hij ((List.Nodup.getElem_inj_iff hnd).mp h)
        have hce_in_c : ∀ i : ℕ, i < r → s(c.getVert i, c.getVert (i + 1)) ∈ c.toSubgraph.edgeSet :=
          fun i hi => c.toSubgraph_adj_getVert hi
        have hstep_loop : ∀ k : ℕ, k ≤ r →
            ∃ L : List (PathPiece G),
              L.length = Fintype.card W / 2 ∧
              PairwiseEdgeDisj L ∧
              edgeUnion L = (G.edgeSet \ c.toSubgraph.edgeSet) ∪
                {e : Sym2 W | ∃ i < k, e = s(c.getVert i, c.getVert (i + 1))} ∧
              (if k = 0 ∨ k = r then (endCount L z = 0 ∧ ∀ v : W, v ≠ z → endCount L v = 1)
               else endCount L z = 1 ∧ endCount L (c.getVert k) = 0 ∧
                 ∀ v : W, v ≠ z → v ≠ c.getVert k → endCount L v = 1) := by
          intro k
          induction k with
          | zero =>
            intro _
            refine ⟨L₀, hL₀_len, hL₀_disj, ?_, ?_⟩
            · rw [hL₀_union]; ext e; simp
            · simp only [true_or, ↓reduceIte]; exact ⟨hL₀_z, hL₀_end⟩
          | succ k ihk =>
            intro hk_le
            obtain ⟨Lk, hLk_len, hLk_disj, hLk_union, hLk_end⟩ := ihk (by omega)
            have hk_lt : k < r := by omega
            have hadj_k : G.Adj (c.getVert k) (c.getVert (k + 1)) := c.adj_getVert_succ hk_lt
            have hnot_k : s(c.getVert k, c.getVert (k + 1)) ∉ edgeUnion Lk := by
              rw [hLk_union, Set.mem_union]
              rintro (⟨_, hnotc⟩ | ⟨i, hi, heq⟩)
              · exact hnotc (hce_in_c k hk_lt)
              · exact hce_distinct k i hk_lt (by omega) (by omega) heq
            have hend_pos : ∀ v : W, v ≠ c.getVert k → 1 ≤ endCount Lk v := by
              intro v hvk
              by_cases hk0 : k = 0
              · subst hk0
                simp only [true_or, ↓reduceIte] at hLk_end
                have hvz : v ≠ z := by rwa [Walk.getVert_zero] at hvk
                rw [hLk_end.2 v hvz]
              · have hkr : k ≠ r := by omega
                simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
                by_cases hvz : v = z
                · rw [hvz, hLk_end.1]
                · rw [hLk_end.2.2 v hvz hvk]
            obtain ⟨Lk', hLk'_len, hLk'_disj, hLk'_union, hLk'_p, hLk'_y, hLk'_other⟩ :=
              absorb_uncovered_edge Lk hLk_disj (c.getVert k) (c.getVert (k + 1))
                hadj_k hnot_k hend_pos
            refine ⟨Lk', hLk'_len.trans hLk_len, hLk'_disj, ?_, ?_⟩
            · rw [hLk'_union, hLk_union]
              ext e
              simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
              constructor
              · rintro (rfl | hdiff | ⟨i, hi, rfl⟩)
                · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
                · exact Or.inl hdiff
                · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
              · rintro (hdiff | ⟨i, hi, rfl⟩)
                · exact Or.inr (Or.inl hdiff)
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                  · exact Or.inr (Or.inr ⟨i, hlt, rfl⟩)
                  · exact Or.inl rfl
            · by_cases hk_last : k + 1 = r
              · simp only [hk_last, or_true, ↓reduceIte]
                have hk0 : k ≠ 0 := by omega
                have hkr : k ≠ r := by omega
                simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
                have hgv_end : c.getVert (k + 1) = z := by rw [hk_last]; exact c.getVert_length
                refine ⟨?_, ?_⟩
                · have h1 : endCount Lk' (c.getVert (k + 1)) + 1 = endCount Lk (c.getVert (k + 1)) := hLk'_y
                  rw [hgv_end, hLk_end.1] at h1; omega
                · intro v hvz
                  by_cases hvk : v = c.getVert k
                  · rw [hvk, hLk'_p, hLk_end.2.1]
                  · have hv_ne_end : v ≠ c.getVert (k + 1) := fun h => hvz (h.trans hgv_end)
                    rw [hLk'_other v hvk hv_ne_end, hLk_end.2.2 v hvz hvk]
              · simp only [Nat.succ_ne_zero, hk_last, or_self, ↓reduceIte]
                have hk1_lt : k + 1 < r := by omega
                have hne_k1_z : c.getVert (k + 1) ≠ z := by
                  intro heq
                  have := (hc.getVert_endpoint_iff (le_of_lt hk1_lt)).mp heq
                  omega
                by_cases hk0 : k = 0
                · subst hk0
                  simp only [true_or, ↓reduceIte] at hLk_end
                  have hgv0 : c.getVert 0 = z := Walk.getVert_zero c
                  rw [hgv0] at hLk'_p hLk'_other
                  refine ⟨by rw [hLk'_p, hLk_end.1], ?_, ?_⟩
                  · have h1 := hLk'_y; rw [hLk_end.2 (c.getVert 1) hne_k1_z] at h1; omega
                  · intro v hvz hv1; rw [hLk'_other v hvz hv1, hLk_end.2 v hvz]
                · have hkr : k ≠ r := by omega
                  simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
                  have hne_k_z : c.getVert k ≠ z := by
                    intro heq
                    have := (hc.getVert_endpoint_iff (le_of_lt hk_lt)).mp heq
                    omega
                  refine ⟨?_, ?_, ?_⟩
                  · rw [hLk'_other z hne_k_z.symm hne_k1_z.symm, hLk_end.1]
                  · have h1 := hLk'_y
                    rw [hLk_end.2.2 (c.getVert (k + 1)) hne_k1_z hadj_k.ne.symm] at h1
                    omega
                  · intro v hvz hv1
                    by_cases hvk : v = c.getVert k
                    · rw [hvk, hLk'_p, hLk_end.2.1]
                    · rw [hLk'_other v hvk hv1, hLk_end.2.2 v hvz hvk]
        obtain ⟨L, hL_len, hL_disj, hL_union, hL_end⟩ := hstep_loop r le_rfl
        simp only [or_true, ↓reduceIte] at hL_end
        refine ⟨L, ⟨hL_disj, ?_⟩, hL_len, hL_end.1, hL_end.2⟩
        rw [hL_union]
        ext e
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨heG, _⟩ | ⟨i, hi, rfl⟩)
          · exact heG
          · exact c.adj_getVert_succ hi
        · intro heG
          by_cases hec : e ∈ c.toSubgraph.edgeSet
          · right
            induction e using Sym2.ind with | _ a b =>
            rw [Subgraph.mem_edgeSet, Walk.toSubgraph_adj_iff] at hec
            rcases hec with ⟨i, heq, hi⟩
            exact ⟨i, hi, heq.symm⟩
          · exact Or.inl ⟨heG, hec⟩
      · -- Case 3: `G.degree z ≥ 2` and NO simple cycle of `G` contains `z`!
        have hdeg_ge2 : 2 ≤ G.degree z := by rcases hz with ⟨k, hk⟩; omega
        have hcard_nbr : 1 < (G.neighborFinset z).card := by
          rw [card_neighborFinset_eq_degree]; omega
        obtain ⟨a₁, ha₁_mem, a₂, ha₂_mem, ha₁₂⟩ := Finset.one_lt_card.mp hcard_nbr
        have ha₁ : G.Adj z a₁ := (mem_neighborFinset G z a₁).mp ha₁_mem
        have ha₂ : G.Adj z a₂ := (mem_neighborFinset G z a₂).mp ha₂_mem
        let Sz : Set W := {v | v ≠ z}
        let Gz := G.induce Sz
        -- No two distinct neighbors of `z` are reachable in `G - z`!
        have hno_reach : ∀ {b₁ b₂ : W}, G.Adj z b₁ → G.Adj z b₂ → b₁ ≠ b₂ →
            ∀ (hb₁z : b₁ ≠ z) (hb₂z : b₂ ≠ z), ¬ Gz.Reachable ⟨b₁, hb₁z⟩ ⟨b₂, hb₂z⟩ := by
          intro b₁ b₂ hb₁ hb₂ hb₁₂ hb₁z hb₂z hreach
          obtain ⟨w⟩ := hreach
          let p := w.toPath.val
          have hp : p.IsPath := w.toPath.property
          let q := p.map (indHom G Sz)
          have hq : q.IsPath := hp.map Subtype.val_injective
          have hz_not_q : z ∉ q.support := by
            rw [Walk.support_map, List.mem_map]
            rintro ⟨x, _, hxz⟩
            exact x.property hxz
          have hcl := close_path_by_fresh_vertex q hq hb₁₂ hz_not_q hb₁ hb₂.symm
          exact hcyc ⟨_, hcl.1⟩
        let K₁ : Set W := {v | ∃ h : v ≠ z, Gz.Reachable ⟨a₁, ha₁.ne'⟩ ⟨v, h⟩}
        let K₂ : Set W := {v | ∃ h : v ≠ z, Gz.Reachable ⟨a₂, ha₂.ne'⟩ ⟨v, h⟩}
        have ha₁_K₁ : a₁ ∈ K₁ := ⟨ha₁.ne', Reachable.refl _⟩
        have ha₂_K₂ : a₂ ∈ K₂ := ⟨ha₂.ne', Reachable.refl _⟩
        have hz_not_K₁ : z ∉ K₁ := fun ⟨h, _⟩ => h rfl
        have hz_not_K₂ : z ∉ K₂ := fun ⟨h, _⟩ => h rfl
        have hdisj_K₁₂ : ∀ v, ¬(v ∈ K₁ ∧ v ∈ K₂) := by
          rintro v ⟨⟨hvz, h1⟩, ⟨_, h2⟩⟩
          exact hno_reach ha₁ ha₂ ha₁₂ ha₁.ne' ha₂.ne' (h1.trans h2.symm)
        have hz_nbr_K₁ : ∀ v ∈ K₁, G.Adj z v → v = a₁ := by
          rintro v ⟨hvz, h1⟩ hadj
          by_contra hne
          exact hno_reach ha₁ hadj (Ne.symm hne) ha₁.ne' hvz h1
        have hz_nbr_K₂ : ∀ v ∈ K₂, G.Adj z v → v = a₂ := by
          rintro v ⟨hvz, h2⟩ hadj
          by_contra hne
          exact hno_reach ha₂ hadj (Ne.symm hne) ha₂.ne' hvz h2
        have hK₁_closed : ∀ u ∈ K₁, ∀ v : W, G.Adj u v → v = z ∨ v ∈ K₁ := by
          rintro u ⟨huz, hu1⟩ v huv
          by_cases hvz : v = z
          · exact Or.inl hvz
          · right
            exact ⟨hvz, hu1.trans (Adj.reachable (show Gz.Adj ⟨u, huz⟩ ⟨v, hvz⟩ from huv))⟩
        have hK₂_closed : ∀ u ∈ K₂, ∀ v : W, G.Adj u v → v = z ∨ v ∈ K₂ := by
          rintro u ⟨huz, hu2⟩ v huv
          by_cases hvz : v = z
          · exact Or.inl hvz
          · right
            exact ⟨hvz, hu2.trans (Adj.reachable (show Gz.Adj ⟨u, huz⟩ ⟨v, hvz⟩ from huv))⟩
        -- Define the three induced subgraphs `H₁ = G[K₁ ∪ {z}]`, `H₂ = G[K₂ ∪ {z}]`, `H₃ = G[V \ (K₁ ∪ K₂)]`!
        let S₁ : Set W := K₁ ∪ {z}
        let S₂ : Set W := K₂ ∪ {z}
        let S₃ : Set W := {v | v ∉ K₁ ∧ v ∉ K₂}
        let H₁ := G.induce S₁
        let H₂ := G.induce S₂
        let H₃ := G.induce S₃
        have hH₁_odd : ∀ x : S₁, Odd (H₁.degree x) := by
          intro x
          rcases x.property with hxK | hxz
          · have hdeg : H₁.degree x = G.degree x.val := by
              rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
              refine Finset.card_bij (fun (y : S₁) _ => y.val) ?_ ?_ ?_
              · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact hy
              · intro y₁ _ y₂ _ h; exact Subtype.ext h
              · intro v hv
                rw [mem_neighborFinset] at hv
                have hvS₁ : v ∈ S₁ := by
                  rcases hK₁_closed x.val hxK v hv with rfl | hvK
                  · exact Or.inr rfl
                  · exact Or.inl hvK
                exact ⟨⟨v, hvS₁⟩, (mem_neighborFinset _ _ _).mpr hv, rfl⟩
            rw [hdeg]
            exact hodd x.val (fun h => hz_not_K₁ (h ▸ hxK))
          · have hxz' : x.val = z := hxz
            have hdeg : H₁.degree x = 1 := by
              rw [← card_neighborFinset_eq_degree]
              have heq : H₁.neighborFinset x = {⟨a₁, Or.inl ha₁_K₁⟩} := by
                ext y
                simp only [mem_neighborFinset, Finset.mem_singleton]
                constructor
                · intro hy
                  have hy' : G.Adj z y.val := hxz' ▸ hy
                  apply Subtype.ext
                  rcases y.property with hyK | hyz
                  · exact hz_nbr_K₁ y.val hyK hy'
                  · exfalso; exact G.loopless.irrefl z (hyz ▸ hy')
                · intro hy; rw [hy]; exact show G.Adj x.val a₁ from hxz'.symm ▸ ha₁
              rw [heq, Finset.card_singleton]
            rw [hdeg]; exact ⟨0, rfl⟩
        have hH₂_odd : ∀ x : S₂, Odd (H₂.degree x) := by
          intro x
          rcases x.property with hxK | hxz
          · have hdeg : H₂.degree x = G.degree x.val := by
              rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
              refine Finset.card_bij (fun (y : S₂) _ => y.val) ?_ ?_ ?_
              · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact hy
              · intro y₁ _ y₂ _ h; exact Subtype.ext h
              · intro v hv
                rw [mem_neighborFinset] at hv
                have hvS₂ : v ∈ S₂ := by
                  rcases hK₂_closed x.val hxK v hv with rfl | hvK
                  · exact Or.inr rfl
                  · exact Or.inl hvK
                exact ⟨⟨v, hvS₂⟩, (mem_neighborFinset _ _ _).mpr hv, rfl⟩
            rw [hdeg]
            exact hodd x.val (fun h => hz_not_K₂ (h ▸ hxK))
          · have hxz' : x.val = z := hxz
            have hdeg : H₂.degree x = 1 := by
              rw [← card_neighborFinset_eq_degree]
              have heq : H₂.neighborFinset x = {⟨a₂, Or.inl ha₂_K₂⟩} := by
                ext y
                simp only [mem_neighborFinset, Finset.mem_singleton]
                constructor
                · intro hy
                  have hy' : G.Adj z y.val := hxz' ▸ hy
                  apply Subtype.ext
                  rcases y.property with hyK | hyz
                  · exact hz_nbr_K₂ y.val hyK hy'
                  · exfalso; exact G.loopless.irrefl z (hyz ▸ hy')
                · intro hy; rw [hy]; exact show G.Adj x.val a₂ from hxz'.symm ▸ ha₂
              rw [heq, Finset.card_singleton]
            rw [hdeg]; exact ⟨0, rfl⟩
        let z₃ : S₃ := ⟨z, ⟨hz_not_K₁, hz_not_K₂⟩⟩
        have hH₃_z : Even (H₃.degree z₃) := by
          have hdeg : H₃.degree z₃ + 2 = G.degree z := by
            rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
            have hbi : (H₃.neighborFinset z₃).card = ((G.neighborFinset z) \ {a₁, a₂}).card := by
              refine Finset.card_bij (fun (y : S₃) _ => y.val) ?_ ?_ ?_
              · intro y hy
                rw [mem_neighborFinset] at hy
                rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
                refine ⟨hy, ?_⟩
                rintro (h1 | h2)
                · exact y.property.1 (h1.symm ▸ ha₁_K₁)
                · exact y.property.2 (h2.symm ▸ ha₂_K₂)
              · intro y₁ _ y₂ _ h; exact Subtype.ext h
              · intro v hv
                rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hv
                have hvS₃ : v ∈ S₃ := by
                  refine ⟨fun hK1 => hv.2 (Or.inl (hz_nbr_K₁ v hK1 hv.1)),
                          fun hK2 => hv.2 (Or.inr (hz_nbr_K₂ v hK2 hv.1))⟩
                exact ⟨⟨v, hvS₃⟩, (mem_neighborFinset _ _ _).mpr hv.1, rfl⟩
            rw [hbi, Finset.card_sdiff_of_subset]
            · rw [Finset.card_pair ha₁₂]
              have : 2 ≤ (G.neighborFinset z).card := by rw [card_neighborFinset_eq_degree]; omega
              omega
            · intro v hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact ha₁_mem
              · exact ha₂_mem
          rcases hz with ⟨k, hk⟩
          exact ⟨k - 1, by omega⟩
        have hH₃_odd : ∀ x : S₃, x ≠ z₃ → Odd (H₃.degree x) := by
          intro x hxz
          have hxz_val : x.val ≠ z := fun h => hxz (Subtype.ext h)
          have hdeg : H₃.degree x = G.degree x.val := by
            rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun (y : S₃) _ => y.val) ?_ ?_ ?_
            · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact hy
            · intro y₁ _ y₂ _ h; exact Subtype.ext h
            · intro v hv
              rw [mem_neighborFinset] at hv
              have hvS₃ : v ∈ S₃ := by
                refine ⟨fun hvK1 => ?_, fun hvK2 => ?_⟩
                · rcases hK₁_closed v hvK1 x.val hv.symm with h | h
                  · exact hxz_val h
                  · exact x.property.1 h
                · rcases hK₂_closed v hvK2 x.val hv.symm with h | h
                  · exact hxz_val h
                  · exact x.property.2 h
              exact ⟨⟨v, hvS₃⟩, (mem_neighborFinset _ _ _).mpr hv, rfl⟩
          rw [hdeg]
          exact hodd x.val hxz_val
        have hH₃_lt : H₃.edgeFinset.card < m := by
          rw [← hm]
          have hsub : H₃.edgeFinset.image (Sym2.map Subtype.val) ⊂ G.edgeFinset := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨s(z, a₁), mem_edgeFinset.mpr ha₁, ?_⟩
              rw [Finset.mem_image]
              rintro ⟨e, _, heq⟩
              induction e using Sym2.ind with | _ x y =>
              simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨_, hya⟩ | ⟨hxa, _⟩
              · exact y.property.1 (hya ▸ ha₁_K₁)
              · exact x.property.1 (hxa ▸ ha₁_K₁)
            · intro e he
              rw [Finset.mem_image] at he
              rcases he with ⟨e₀, he₀, rfl⟩
              rw [mem_edgeFinset] at he₀ ⊢
              induction e₀ using Sym2.ind with | _ x y =>
              exact he₀
          have hcard_img : (H₃.edgeFinset.image (Sym2.map Subtype.val)).card = H₃.edgeFinset.card :=
            Finset.card_image_of_injective _ (sym2_map_injective Subtype.val_injective)
          rw [← hcard_img]
          exact Finset.card_lt_card hsub
        -- Solve `H₁`, `H₂` by `lovasz_all_odd_list` and `H₃` by `ih`!
        obtain ⟨L₁, hL₁_dec, hL₁_len, hL₁_end⟩ := lovasz_all_odd_list H₁ hH₁_odd
        obtain ⟨L₂, hL₂_dec, hL₂_len, hL₂_end⟩ := lovasz_all_odd_list H₂ hH₂_odd
        obtain ⟨L₃, hL₃_dec, hL₃_len, hL₃_z, hL₃_end⟩ :=
          ih H₃.edgeFinset.card hH₃_lt H₃ z₃ rfl hH₃_z hH₃_odd
        -- Extract the unique path `P₁` in `L₁` ending at `z` and `P₂` in `L₂` ending at `z`!
        let z₁ : S₁ := ⟨z, Or.inr rfl⟩
        let z₂ : S₂ := ⟨z, Or.inr rfl⟩
        obtain ⟨P₁, L₁_r, hP₁_z, hL₁_r_len, hL₁_r_disj, hL₁_r_union, hL₁_r_end⟩ :=
          extract_endpoint_path L₁ hL₁_dec.1 (by rw [hL₁_end z₁])
        obtain ⟨P₂, L₂_r, hP₂_z, hL₂_r_len, hL₂_r_disj, hL₂_r_union, hL₂_r_end⟩ :=
          extract_endpoint_path L₂ hL₂_dec.1 (by rw [hL₂_end z₂])
        -- Map `P₁`, `L₁_r`, `P₂`, `L₂_r`, `L₃` into `G`!
        let f₁ : H₁ →g G := indHom G S₁
        let f₂ : H₂ →g G := indHom G S₂
        let f₃ : H₃ →g G := indHom G S₃
        have hf₁ : Function.Injective f₁ := Subtype.val_injective
        have hf₂ : Function.Injective f₂ := Subtype.val_injective
        have hf₃ : Function.Injective f₃ := Subtype.val_injective
        -- Orient `P₁` in `H₁` to walk from `u₁` (`≠ z₁`) to `z₁`, and `P₂` in `H₂` from `z₂` to `u₂` (`≠ z₂`)!
        have hP₁_or : ∃ (u₁ : S₁) (q₁ : H₁.Walk u₁ z₁), q₁.IsPath ∧ u₁ ≠ z₁ ∧
            ((P₁.fst = u₁ ∧ P₁.snd = z₁) ∨ (P₁.fst = z₁ ∧ P₁.snd = u₁)) ∧
            q₁.toSubgraph.edgeSet = P₁.walk.toSubgraph.edgeSet := by
          have haux : ∀ (P : PathPiece H₁), z₁ = P.fst ∨ z₁ = P.snd →
              ∃ (u₁ : S₁) (q₁ : H₁.Walk u₁ z₁), q₁.IsPath ∧ u₁ ≠ z₁ ∧
                ((P.fst = u₁ ∧ P.snd = z₁) ∨ (P.fst = z₁ ∧ P.snd = u₁)) ∧
                q₁.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
            rintro ⟨fst, snd, walk, isPath, ne_ends⟩ (rfl | rfl)
            · exact ⟨snd, walk.reverse, isPath.reverse, ne_ends.symm, Or.inr ⟨rfl, rfl⟩,
                by rw [Walk.toSubgraph_reverse]⟩
            · exact ⟨fst, walk, isPath, ne_ends, Or.inl ⟨rfl, rfl⟩, rfl⟩
          exact haux P₁ hP₁_z
        have hP₂_or : ∃ (u₂ : S₂) (q₂ : H₂.Walk z₂ u₂), q₂.IsPath ∧ u₂ ≠ z₂ ∧
            ((P₂.fst = z₂ ∧ P₂.snd = u₂) ∨ (P₂.fst = u₂ ∧ P₂.snd = z₂)) ∧
            q₂.toSubgraph.edgeSet = P₂.walk.toSubgraph.edgeSet := by
          have haux : ∀ (P : PathPiece H₂), z₂ = P.fst ∨ z₂ = P.snd →
              ∃ (u₂ : S₂) (q₂ : H₂.Walk z₂ u₂), q₂.IsPath ∧ u₂ ≠ z₂ ∧
                ((P.fst = z₂ ∧ P.snd = u₂) ∨ (P.fst = u₂ ∧ P.snd = z₂)) ∧
                q₂.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
            rintro ⟨fst, snd, walk, isPath, ne_ends⟩ (rfl | rfl)
            · exact ⟨snd, walk, isPath, ne_ends.symm, Or.inl ⟨rfl, rfl⟩, rfl⟩
            · exact ⟨fst, walk.reverse, isPath.reverse, ne_ends, Or.inr ⟨rfl, rfl⟩,
                by rw [Walk.toSubgraph_reverse]⟩
          exact haux P₂ hP₂_z
        rcases hP₁_or with ⟨u₁, q₁, hq₁, hu₁_ne, hP₁_ends, hq₁_edge⟩
        rcases hP₂_or with ⟨u₂, q₂, hq₂, hu₂_ne, hP₂_ends, hq₂_edge⟩
        have hu₁_K₁ : u₁.val ∈ K₁ := by
          rcases u₁.property with h | h
          · exact h
          · have h' : u₁.val = z₁.val := h
            exact absurd (Subtype.ext h') hu₁_ne
        have hu₂_K₂ : u₂.val ∈ K₂ := by
          rcases u₂.property with h | h
          · exact h
          · have h' : u₂.val = z₂.val := h
            exact absurd (Subtype.ext h') hu₂_ne
        have hu₁₂_ne : u₁.val ≠ u₂.val := fun h => hdisj_K₁₂ u₁.val ⟨hu₁_K₁, h ▸ hu₂_K₂⟩
        -- Glue `q₁.map f₁` and `q₂.map f₂` at `z` into a single simple path `P₁₂` in `G`!
        let q₁G : G.Walk u₁.val z := q₁.map f₁
        let q₂G : G.Walk z u₂.val := q₂.map f₂
        have hq₁G : q₁G.IsPath := hq₁.map hf₁
        have hq₂G : q₂G.IsPath := hq₂.map hf₂
        have hdisj_sup : q₁G.support.Disjoint q₂G.support.tail := by
          intro v hv1 hv2
          change v ∈ (q₁.map f₁).support at hv1
          rw [Walk.support_map, List.mem_map] at hv1
          rcases hv1 with ⟨x₁, _, rfl⟩
          have hv2_sup : x₁.val ∈ (q₂.map f₂).support := List.mem_of_mem_tail hv2
          have hv2_ne_z : x₁.val ≠ z := by
            intro hxz
            have hnd := hq₂G.support_nodup
            cases hsup : q₂G.support with
            | nil => exact absurd hsup (Walk.support_ne_nil q₂G)
            | cons hd tl =>
              have hhd : hd = z := by
                have h := Walk.head_support q₂G
                simp only [hsup, List.head_cons] at h
                exact h
              rw [hsup, List.nodup_cons] at hnd
              rw [hsup, List.tail_cons] at hv2
              exact hnd.1 (hhd ▸ hxz ▸ hv2)
          rw [Walk.support_map, List.mem_map] at hv2_sup
          rcases hv2_sup with ⟨x₂, _, hx₂_eq⟩
          have hx1K : x₁.val ∈ K₁ := x₁.property.resolve_right hv2_ne_z
          have hx2v : x₂.val = x₁.val := hx₂_eq
          have hx2K : x₁.val ∈ K₂ := by
            rw [← hx2v]
            exact x₂.property.resolve_right (fun h => hv2_ne_z (hx2v.symm.trans h))
          exact hdisj_K₁₂ x₁.val ⟨hx1K, hx2K⟩
        let q₁₂ : G.Walk u₁.val u₂.val := q₁G.append q₂G
        have hq₁₂ : q₁₂.IsPath := isPath_append_of_disjoint hq₁G hq₂G hdisj_sup
        let P₁₂ : PathPiece G := ⟨u₁.val, u₂.val, q₁₂, hq₁₂, hu₁₂_ne⟩
        have hP₁₂_edge : P₁₂.walk.toSubgraph.edgeSet =
            (Sym2.map f₁ '' P₁.walk.toSubgraph.edgeSet) ∪ (Sym2.map f₂ '' P₂.walk.toSubgraph.edgeSet) := by
          have h1 : q₁G.toSubgraph.edgeSet = Sym2.map f₁ '' P₁.walk.toSubgraph.edgeSet := by
            change (q₁.map f₁).toSubgraph.edgeSet = _
            rw [Walk.toSubgraph_map, Subgraph.edgeSet_map, hq₁_edge]
          have h2 : q₂G.toSubgraph.edgeSet = Sym2.map f₂ '' P₂.walk.toSubgraph.edgeSet := by
            change (q₂.map f₂).toSubgraph.edgeSet = _
            rw [Walk.toSubgraph_map, Subgraph.edgeSet_map, hq₂_edge]
          change (q₁G.append q₂G).toSubgraph.edgeSet = _
          rw [Walk.toSubgraph_append, Subgraph.edgeSet_sup, h1, h2]
        -- Helper: edges of `H₁, H₂, H₃` mapped into `G` are pairwise disjoint and partition `G.edgeSet`!
        let E₁ : Set (Sym2 W) := Sym2.map f₁ '' H₁.edgeSet
        let E₂ : Set (Sym2 W) := Sym2.map f₂ '' H₂.edgeSet
        let E₃ : Set (Sym2 W) := Sym2.map f₃ '' H₃.edgeSet
        have hE₁_mem : ∀ {a b : W}, s(a, b) ∈ E₁ → (a ∈ K₁ ∨ b ∈ K₁) := by
          rintro a b ⟨e₀, he₀, heq⟩
          induction e₀ using Sym2.ind with | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          have hxy : x ≠ y := H₁.ne_of_adj he₀
          have h1 : x.val ∈ K₁ ∨ y.val ∈ K₁ := by
            rcases x.property with hx | hx
            · exact Or.inl hx
            · rcases y.property with hy | hy
              · exact Or.inr hy
              · exfalso; exact hxy (Subtype.ext (hx.trans hy.symm))
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h1
          · exact h1.symm
        have hE₁_sub_S₁ : ∀ {a b : W}, s(a, b) ∈ E₁ → a ∈ S₁ ∧ b ∈ S₁ := by
          rintro a b ⟨e₀, _, heq⟩
          induction e₀ using Sym2.ind with | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨x.property, y.property⟩
          · exact ⟨y.property, x.property⟩
        have hE₂_mem : ∀ {a b : W}, s(a, b) ∈ E₂ → (a ∈ K₂ ∨ b ∈ K₂) := by
          rintro a b ⟨e₀, he₀, heq⟩
          induction e₀ using Sym2.ind with | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          have hxy : x ≠ y := H₂.ne_of_adj he₀
          have h2 : x.val ∈ K₂ ∨ y.val ∈ K₂ := by
            rcases x.property with hx | hx
            · exact Or.inl hx
            · rcases y.property with hy | hy
              · exact Or.inr hy
              · exfalso; exact hxy (Subtype.ext (hx.trans hy.symm))
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h2
          · exact h2.symm
        have hE₂_sub_S₂ : ∀ {a b : W}, s(a, b) ∈ E₂ → a ∈ S₂ ∧ b ∈ S₂ := by
          rintro a b ⟨e₀, _, heq⟩
          induction e₀ using Sym2.ind with | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨x.property, y.property⟩
          · exact ⟨y.property, x.property⟩
        have hE₃_sub_S₃ : ∀ {a b : W}, s(a, b) ∈ E₃ → a ∈ S₃ ∧ b ∈ S₃ := by
          rintro a b ⟨e₀, _, heq⟩
          induction e₀ using Sym2.ind with | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨x.property, y.property⟩
          · exact ⟨y.property, x.property⟩
        have hdisj_E12 : Disjoint E₁ E₂ := by
          rw [Set.disjoint_left]
          intro e he1 he2
          induction e using Sym2.ind with | _ a b =>
          rcases hE₁_mem he1 with haK | hbK
          · rcases (hE₂_sub_S₂ he2).1 with haK2 | rfl
            · exact hdisj_K₁₂ a ⟨haK, haK2⟩
            · exact hz_not_K₁ haK
          · rcases (hE₂_sub_S₂ he2).2 with hbK2 | rfl
            · exact hdisj_K₁₂ b ⟨hbK, hbK2⟩
            · exact hz_not_K₁ hbK
        have hdisj_E13 : Disjoint E₁ E₃ := by
          rw [Set.disjoint_left]
          intro e he1 he3
          induction e using Sym2.ind with | _ a b =>
          rcases hE₁_mem he1 with haK | hbK
          · exact (hE₃_sub_S₃ he3).1.1 haK
          · exact (hE₃_sub_S₃ he3).2.1 hbK
        have hdisj_E23 : Disjoint E₂ E₃ := by
          rw [Set.disjoint_left]
          intro e he2 he3
          induction e using Sym2.ind with | _ a b =>
          rcases hE₂_mem he2 with haK | hbK
          · exact (hE₃_sub_S₃ he3).1.2 haK
          · exact (hE₃_sub_S₃ he3).2.2 hbK
        -- Assemble `L := P₁₂ :: (L₁_G ++ L₂_G ++ L₃_G)`!
        let L₁_G := L₁_r.map (PathPiece.map f₁ hf₁)
        let L₂_G := L₂_r.map (PathPiece.map f₂ hf₂)
        let L₃_G := L₃.map (PathPiece.map f₃ hf₃)
        let L : List (PathPiece G) := P₁₂ :: (L₁_G ++ L₂_G ++ L₃_G)
        have hsub_P1 : Sym2.map f₁ '' P₁.walk.toSubgraph.edgeSet ⊆ E₁ :=
          Set.image_mono (fun e he => P₁.walk.toSubgraph.edgeSet_subset he)
        have hsub_P2 : Sym2.map f₂ '' P₂.walk.toSubgraph.edgeSet ⊆ E₂ :=
          Set.image_mono (fun e he => P₂.walk.toSubgraph.edgeSet_subset he)
        have hsub_L1 : ∀ Q ∈ L₁_G, Q.walk.toSubgraph.edgeSet ⊆ E₁ := by
          intro Q hQ
          rcases List.mem_map.mp hQ with ⟨Q', _, rfl⟩
          rw [PathPiece.map_edgeSet]
          exact Set.image_mono (fun e he => Q'.walk.toSubgraph.edgeSet_subset he)
        have hsub_L2 : ∀ Q ∈ L₂_G, Q.walk.toSubgraph.edgeSet ⊆ E₂ := by
          intro Q hQ
          rcases List.mem_map.mp hQ with ⟨Q', _, rfl⟩
          rw [PathPiece.map_edgeSet]
          exact Set.image_mono (fun e he => Q'.walk.toSubgraph.edgeSet_subset he)
        have hsub_L3 : ∀ Q ∈ L₃_G, Q.walk.toSubgraph.edgeSet ⊆ E₃ := by
          intro Q hQ
          rcases List.mem_map.mp hQ with ⟨Q', _, rfl⟩
          rw [PathPiece.map_edgeSet]
          exact Set.image_mono (fun e he => Q'.walk.toSubgraph.edgeSet_subset he)
        have hL₁_r_pair := List.pairwise_cons.mp hL₁_r_disj
        have hL₂_r_pair := List.pairwise_cons.mp hL₂_r_disj
        refine ⟨L, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · -- `PairwiseEdgeDisj L`
          rw [PairwiseEdgeDisj, List.pairwise_cons]
          refine ⟨?_, ?_⟩
          · intro Q hQ
            rw [hP₁₂_edge, Set.disjoint_union_left]
            rcases List.mem_append.mp hQ with hQ12 | hQ3
            · rcases List.mem_append.mp hQ12 with hQ1 | hQ2
              · rcases List.mem_map.mp hQ1 with ⟨Q', hQ', rfl⟩
                refine ⟨?_, hdisj_E12.symm.mono hsub_P2 (hsub_L1 _ hQ1)⟩
                rw [PathPiece.map_edgeSet]
                exact Set.disjoint_image_of_injective (sym2_map_injective hf₁) (hL₁_r_pair.1 Q' hQ')
              · rcases List.mem_map.mp hQ2 with ⟨Q', hQ', rfl⟩
                refine ⟨hdisj_E12.mono hsub_P1 (hsub_L2 _ hQ2), ?_⟩
                rw [PathPiece.map_edgeSet]
                exact Set.disjoint_image_of_injective (sym2_map_injective hf₂) (hL₂_r_pair.1 Q' hQ')
            · exact ⟨hdisj_E13.mono hsub_P1 (hsub_L3 _ hQ3),
                     hdisj_E23.mono hsub_P2 (hsub_L3 _ hQ3)⟩
          · change PairwiseEdgeDisj (L₁_G ++ L₂_G ++ L₃_G)
            rw [pairwiseEdgeDisj_append_iff, pairwiseEdgeDisj_append_iff]
            refine ⟨⟨(show PairwiseEdgeDisj L₁_r from hL₁_r_pair.2).map f₁ hf₁,
              (show PairwiseEdgeDisj L₂_r from hL₂_r_pair.2).map f₂ hf₂,
              fun P hP Q hQ => hdisj_E12.mono (hsub_L1 P hP) (hsub_L2 Q hQ)⟩,
              hL₃_dec.1.map f₃ hf₃, ?_⟩
            intro P hP Q hQ
            rcases List.mem_append.mp hP with hP1 | hP2
            · exact hdisj_E13.mono (hsub_L1 P hP1) (hsub_L3 Q hQ)
            · exact hdisj_E23.mono (hsub_L2 P hP2) (hsub_L3 Q hQ)
        · -- `edgeUnion L = G.edgeSet`
          rw [show L = P₁₂ :: (L₁_G ++ L₂_G ++ L₃_G) from rfl,
              edgeUnion_cons, edgeUnion_append, edgeUnion_append, hP₁₂_edge]
          have hu1 : (Sym2.map f₁ '' P₁.walk.toSubgraph.edgeSet) ∪ edgeUnion L₁_G = E₁ := by
            rw [show L₁_G = L₁_r.map (PathPiece.map f₁ hf₁) from rfl, edgeUnion_map,
                ← Set.image_union, ← edgeUnion_cons, hL₁_r_union, hL₁_dec.2]
          have hu2 : (Sym2.map f₂ '' P₂.walk.toSubgraph.edgeSet) ∪ edgeUnion L₂_G = E₂ := by
            rw [show L₂_G = L₂_r.map (PathPiece.map f₂ hf₂) from rfl, edgeUnion_map,
                ← Set.image_union, ← edgeUnion_cons, hL₂_r_union, hL₂_dec.2]
          have hu3 : edgeUnion L₃_G = E₃ := by
            rw [show L₃_G = L₃.map (PathPiece.map f₃ hf₃) from rfl, edgeUnion_map, hL₃_dec.2]
          have hunion_eq :
              ((Sym2.map f₁ '' P₁.walk.toSubgraph.edgeSet) ∪ (Sym2.map f₂ '' P₂.walk.toSubgraph.edgeSet)) ∪
              (edgeUnion L₁_G ∪ edgeUnion L₂_G ∪ edgeUnion L₃_G) = E₁ ∪ E₂ ∪ E₃ := by
            rw [← hu1, ← hu2, ← hu3]
            ac_rfl
          rw [hunion_eq]
          ext e
          simp only [Set.mem_union]
          induction e using Sym2.ind with | _ a b =>
          constructor
          · rintro ((⟨e₀, he₀, heq⟩ | ⟨e₀, he₀, heq⟩) | ⟨e₀, he₀, heq⟩)
            · induction e₀ using Sym2.ind with | _ x y =>
              simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he₀
              · exact he₀.symm
            · induction e₀ using Sym2.ind with | _ x y =>
              simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he₀
              · exact he₀.symm
            · induction e₀ using Sym2.ind with | _ x y =>
              simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he₀
              · exact he₀.symm
          · intro hab
            by_cases ha1 : a ∈ K₁
            · left; left
              have hbS1 : b ∈ S₁ := by
                rcases hK₁_closed a ha1 b hab with rfl | hb1
                · exact Or.inr rfl
                · exact Or.inl hb1
              exact ⟨s(⟨a, Or.inl ha1⟩, ⟨b, hbS1⟩), hab, rfl⟩
            · by_cases hb1 : b ∈ K₁
              · left; left
                have haS1 : a ∈ S₁ := by
                  rcases hK₁_closed b hb1 a hab.symm with rfl | ha1'
                  · exact Or.inr rfl
                  · exact Or.inl ha1'
                exact ⟨s(⟨a, haS1⟩, ⟨b, Or.inl hb1⟩), hab, rfl⟩
              · by_cases ha2 : a ∈ K₂
                · left; right
                  have hbS2 : b ∈ S₂ := by
                    rcases hK₂_closed a ha2 b hab with rfl | hb2
                    · exact Or.inr rfl
                    · exact Or.inl hb2
                  exact ⟨s(⟨a, Or.inl ha2⟩, ⟨b, hbS2⟩), hab, rfl⟩
                · by_cases hb2 : b ∈ K₂
                  · left; right
                    have haS2 : a ∈ S₂ := by
                      rcases hK₂_closed b hb2 a hab.symm with rfl | ha2'
                      · exact Or.inr rfl
                      · exact Or.inl ha2'
                    exact ⟨s(⟨a, haS2⟩, ⟨b, Or.inl hb2⟩), hab, rfl⟩
                  · right
                    exact ⟨s(⟨a, ⟨ha1, ha2⟩⟩, ⟨b, ⟨hb1, hb2⟩⟩), hab, rfl⟩
        · -- `L.length = Fintype.card W / 2`
          have hlen_L : L.length = 1 + L₁_r.length + L₂_r.length + L₃.length := by
            simp [L, L₁_G, L₂_G, L₃_G]; omega
          have hev1 : Even (Fintype.card S₁) := by
            have h := even_card_oddVerts H₁
            have hall : oddVerts H₁ = Finset.univ := by ext x; simp [oddVerts, hH₁_odd x]
            rw [hall, Finset.card_univ] at h; exact h
          have hev2 : Even (Fintype.card S₂) := by
            have h := even_card_oddVerts H₂
            have hall : oddVerts H₂ = Finset.univ := by ext x; simp [oddVerts, hH₂_odd x]
            rw [hall, Finset.card_univ] at h; exact h
          have hcard_sum : Fintype.card S₁ + Fintype.card S₂ + Fintype.card S₃ = Fintype.card W + 2 := by
            have hc1 : Fintype.card S₁ = (Finset.univ.filter (fun v : W => v ∈ S₁)).card := by
              rw [Fintype.card_subtype]
            have hc2 : Fintype.card S₂ = (Finset.univ.filter (fun v : W => v ∈ S₂)).card := by
              rw [Fintype.card_subtype]
            have hc3 : Fintype.card S₃ = (Finset.univ.filter (fun v : W => v ∈ S₃)).card := by
              rw [Fintype.card_subtype]
            let F₁ := Finset.univ.filter (fun v : W => v ∈ K₁)
            let F₂ := Finset.univ.filter (fun v : W => v ∈ K₂)
            let F₃ := Finset.univ.filter (fun v : W => v ∈ S₃)
            have hc3' : Fintype.card S₃ = F₃.card := hc3
            have hS1_eq : Finset.univ.filter (fun v : W => v ∈ S₁) = insert z F₁ := by
              ext v; simp [S₁, F₁]
            have hS2_eq : Finset.univ.filter (fun v : W => v ∈ S₂) = insert z F₂ := by
              ext v; simp [S₂, F₂]
            have hz1 : z ∉ F₁ := by simp [F₁, hz_not_K₁]
            have hz2 : z ∉ F₂ := by simp [F₂, hz_not_K₂]
            have hd12 : Disjoint F₁ F₂ := by
              rw [Finset.disjoint_left]; intro v h1 h2
              exact hdisj_K₁₂ v ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
            have hd12_3 : Disjoint (F₁ ∪ F₂) F₃ := by
              rw [Finset.disjoint_left]; intro v h12 h3
              have h3' := (Finset.mem_filter.mp h3).2
              rcases Finset.mem_union.mp h12 with h1 | h2
              · exact h3'.1 (Finset.mem_filter.mp h1).2
              · exact h3'.2 (Finset.mem_filter.mp h2).2
            have huniv : F₁ ∪ F₂ ∪ F₃ = Finset.univ := by
              ext v
              simp only [Finset.mem_union, F₁, F₂, F₃, Finset.mem_filter, Finset.mem_univ,
                true_and, S₃, iff_true]
              by_cases h1 : v ∈ K₁
              · exact Or.inl (Or.inl h1)
              · by_cases h2 : v ∈ K₂
                · exact Or.inl (Or.inr h2)
                · exact Or.inr ⟨h1, h2⟩
            rw [hc1, hc2, hc3', hS1_eq, hS2_eq,
                Finset.card_insert_of_notMem hz1, Finset.card_insert_of_notMem hz2]
            have htot : F₁.card + F₂.card + F₃.card = Fintype.card W := by
              rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd12_3,
                  huniv, Finset.card_univ]
            omega
          have hpos1 : 2 ≤ Fintype.card S₁ := by
            have h1 : ({z₁, ⟨a₁, Or.inl ha₁_K₁⟩} : Finset S₁).card ≤ Fintype.card S₁ :=
              Finset.card_le_univ _
            have hne : z₁ ≠ ⟨a₁, Or.inl ha₁_K₁⟩ := fun h => ha₁.ne (congrArg Subtype.val h)
            rw [Finset.card_pair hne] at h1; exact h1
          have hpos2 : 2 ≤ Fintype.card S₂ := by
            have h2 : ({z₂, ⟨a₂, Or.inl ha₂_K₂⟩} : Finset S₂).card ≤ Fintype.card S₂ :=
              Finset.card_le_univ _
            have hne : z₂ ≠ ⟨a₂, Or.inl ha₂_K₂⟩ := fun h => ha₂.ne (congrArg Subtype.val h)
            rw [Finset.card_pair hne] at h2; exact h2
          rcases hev1 with ⟨k₁, hk₁⟩
          rcases hev2 with ⟨k₂, hk₂⟩
          omega
        · -- `endCount L z = 0`
          rw [show L = P₁₂ :: (L₁_G ++ L₂_G ++ L₃_G) from rfl,
              endCount_cons, endCount_append, endCount_append]
          have hz_not_P12 : ¬(z = P₁₂.fst ∨ z = P₁₂.snd) := by
            push Not
            exact ⟨fun h => hz_not_K₁ (h ▸ hu₁_K₁), fun h => hz_not_K₂ (h ▸ hu₂_K₂)⟩
          have hz_L1 : endCount L₁_G z = 0 := by
            have h1 := endCount_map_apply f₁ hf₁ L₁_r z₁
            have h2 := hL₁_r_end z₁
            rw [endCount_cons, hL₁_end z₁] at h2
            have hp1 : z₁ = P₁.fst ∨ z₁ = P₁.snd := hP₁_z
            simp only [hp1, ↓reduceIte] at h2
            change endCount L₁_G z = endCount L₁_r z₁ at h1
            omega
          have hz_L2 : endCount L₂_G z = 0 := by
            have h1 := endCount_map_apply f₂ hf₂ L₂_r z₂
            have h2 := hL₂_r_end z₂
            rw [endCount_cons, hL₂_end z₂] at h2
            have hp2 : z₂ = P₂.fst ∨ z₂ = P₂.snd := hP₂_z
            simp only [hp2, ↓reduceIte] at h2
            change endCount L₂_G z = endCount L₂_r z₂ at h1
            omega
          have hz_L3 : endCount L₃_G z = 0 := by
            have h1 := endCount_map_apply f₃ hf₃ L₃ z₃
            change endCount L₃_G z = endCount L₃ z₃ at h1
            rw [h1, hL₃_z]
          simp [hz_not_P12, hz_L1, hz_L2, hz_L3]
        · -- `∀ v ≠ z, endCount L v = 1`
          intro v hvz
          rw [show L = P₁₂ :: (L₁_G ++ L₂_G ++ L₃_G) from rfl,
              endCount_cons, endCount_append, endCount_append]
          by_cases hv1 : v ∈ K₁
          · have hv_not_S2 : ∀ x : S₂, f₂ x ≠ v := by
              intro x hx
              rcases x.property with hxK2 | hxz
              · exact hdisj_K₁₂ v ⟨hv1, hx ▸ hxK2⟩
              · exact hvz (hx.symm.trans hxz)
            have hv_not_S3 : ∀ x : S₃, f₃ x ≠ v := fun x hx =>
              x.property.1 ((show x.val = v from hx).symm ▸ hv1)
            have he2 : endCount L₂_G v = 0 := endCount_map_eq_zero_of_not_mem_range f₂ hf₂ L₂_r hv_not_S2
            have he3 : endCount L₃_G v = 0 := endCount_map_eq_zero_of_not_mem_range f₃ hf₃ L₃ hv_not_S3
            let v₁ : S₁ := ⟨v, Or.inl hv1⟩
            have he1 : endCount L₁_G v = endCount L₁_r v₁ := endCount_map_apply f₁ hf₁ L₁_r v₁
            have htot1 := hL₁_r_end v₁
            rw [endCount_cons, hL₁_end v₁] at htot1
            have hv_ne_u2 : v ≠ u₂.val := fun h => hdisj_K₁₂ v ⟨hv1, h ▸ hu₂_K₂⟩
            have hp1_iff : (v₁ = P₁.fst ∨ v₁ = P₁.snd) ↔ v = u₁.val := by
              rcases hP₁_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]
                have hne : v₁ ≠ z₁ := fun h => hvz (congrArg Subtype.val h)
                simp [hne, Subtype.ext_iff, v₁]
              · rw [h1, h2]
                have hne : v₁ ≠ z₁ := fun h => hvz (congrArg Subtype.val h)
                simp [hne, Subtype.ext_iff, v₁]
            rw [he1, he2, he3]
            by_cases hvu : v = u₁.val
            · have hp1 : v₁ = P₁.fst ∨ v₁ = P₁.snd := hp1_iff.mpr hvu
              simp only [hp1, ↓reduceIte] at htot1
              simp [P₁₂, hvu]; omega
            · have hp1 : ¬(v₁ = P₁.fst ∨ v₁ = P₁.snd) := fun h => hvu (hp1_iff.mp h)
              simp only [hp1, ↓reduceIte] at htot1
              simp [P₁₂, hvu, hv_ne_u2]; omega
          · by_cases hv2 : v ∈ K₂
            · have hv_not_S1 : ∀ x : S₁, f₁ x ≠ v := by
                intro x hx
                rcases x.property with hxK1 | hxz
                · exact hv1 (hx ▸ hxK1)
                · exact hvz (hx.symm.trans hxz)
              have hv_not_S3 : ∀ x : S₃, f₃ x ≠ v := fun x hx =>
                x.property.2 ((show x.val = v from hx).symm ▸ hv2)
              have he1 : endCount L₁_G v = 0 := endCount_map_eq_zero_of_not_mem_range f₁ hf₁ L₁_r hv_not_S1
              have he3 : endCount L₃_G v = 0 := endCount_map_eq_zero_of_not_mem_range f₃ hf₃ L₃ hv_not_S3
              let v₂ : S₂ := ⟨v, Or.inl hv2⟩
              have he2 : endCount L₂_G v = endCount L₂_r v₂ := endCount_map_apply f₂ hf₂ L₂_r v₂
              have htot2 := hL₂_r_end v₂
              rw [endCount_cons, hL₂_end v₂] at htot2
              have hv_ne_u1 : v ≠ u₁.val := fun h => hv1 (h ▸ hu₁_K₁)
              have hp2_iff : (v₂ = P₂.fst ∨ v₂ = P₂.snd) ↔ v = u₂.val := by
                rcases hP₂_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h1, h2]
                  have hne : v₂ ≠ z₂ := fun h => hvz (congrArg Subtype.val h)
                  simp [hne, Subtype.ext_iff, v₂]
                · rw [h1, h2]
                  have hne : v₂ ≠ z₂ := fun h => hvz (congrArg Subtype.val h)
                  simp [hne, Subtype.ext_iff, v₂]
              rw [he1, he2, he3]
              by_cases hvu : v = u₂.val
              · have hp2 : v₂ = P₂.fst ∨ v₂ = P₂.snd := hp2_iff.mpr hvu
                simp only [hp2, ↓reduceIte] at htot2
                simp [P₁₂, hvu]; omega
              · have hp2 : ¬(v₂ = P₂.fst ∨ v₂ = P₂.snd) := fun h => hvu (hp2_iff.mp h)
                simp only [hp2, ↓reduceIte] at htot2
                simp [P₁₂, hv_ne_u1, hvu]; omega
            · -- `v ∈ S₃ \ {z}`!
              have hv_not_S1 : ∀ x : S₁, f₁ x ≠ v := by
                intro x hx
                rcases x.property with hxK1 | hxz
                · exact hv1 (hx ▸ hxK1)
                · exact hvz (hx.symm.trans hxz)
              have hv_not_S2 : ∀ x : S₂, f₂ x ≠ v := by
                intro x hx
                rcases x.property with hxK2 | hxz
                · exact hv2 (hx ▸ hxK2)
                · exact hvz (hx.symm.trans hxz)
              have he1 : endCount L₁_G v = 0 := endCount_map_eq_zero_of_not_mem_range f₁ hf₁ L₁_r hv_not_S1
              have he2 : endCount L₂_G v = 0 := endCount_map_eq_zero_of_not_mem_range f₂ hf₂ L₂_r hv_not_S2
              let v₃ : S₃ := ⟨v, ⟨hv1, hv2⟩⟩
              have hv₃_ne : v₃ ≠ z₃ := fun h => hvz (congrArg Subtype.val h)
              have he3 : endCount L₃_G v = 1 :=
                (endCount_map_apply f₃ hf₃ L₃ v₃).trans (hL₃_end v₃ hv₃_ne)
              have hv_ne_u1 : v ≠ u₁.val := fun h => hv1 (h ▸ hu₁_K₁)
              have hv_ne_u2 : v ≠ u₂.val := fun h => hv2 (h ▸ hu₂_K₂)
              simp [P₁₂, hv_ne_u1, hv_ne_u2, he1, he2, he3]

/-- **`lovasz_one_even` (`Finset G.Subgraph` form):** -/
theorem lovasz_one_even {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hz : Even (G.degree z)) (hodd : ∀ v : V, v ≠ z → Odd (G.degree v)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ Fintype.card V / 2 := by
  classical
  obtain ⟨L, hL, hlen, _, _⟩ := lovasz_one_even_list G z hz hodd
  obtain ⟨D, hP, hDec, hCard⟩ := hL.toFinset_decomp
  exact ⟨D, hP, hDec, hCard.trans (le_of_eq hlen)⟩

/-- **Unconditional `PTree` for EVERY Connected Graph with 1 Even-Degree Vertex (`n ≥ 2`)!** -/
theorem pTree_of_one_even {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hB : B.Connected) (hcard2 : 2 ≤ Fintype.card W)
    (z : W) (hz : Even (B.degree z)) (hodd : ∀ v : W, v ≠ z → Odd (B.degree v)) :
    PTree B := by
  obtain ⟨L, hL, hlen, _, _⟩ := lovasz_one_even_list B z hz hodd
  have hodd_many : Fintype.card W - 1 ≤ (oddVerts B).card := by
    have hsub : Finset.univ.erase z ⊆ oddVerts B := by
      intro v hv
      rw [Finset.mem_erase] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hodd v hv.1⟩
    calc Fintype.card W - 1
        = (Finset.univ.erase z).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
      _ ≤ (oddVerts B).card := Finset.card_le_card hsub
  exact pTree_of_at_most_one_even_decomp B hB hcard2 hodd_many hL (le_of_eq hlen)

/-! ## 3. Unconditional Erdős 583 for ALL Connected Graphs with `≤ 3` Even-Degree Vertices! -/

/-- **`erdos_583_of_at_most_three_even` (`g ≤ 3`):**
Every connected finite simple graph `G` with at most 3 even-degree vertices satisfies
Erdős–Gallai's Path Decomposition Conjecture (`≤ ⌈n / 2⌉` simple paths)! -/
theorem erdos_583_of_at_most_three_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected)
    (heven : (Finset.univ.filter (fun v : V => Even (G.degree v))).card ≤ 3) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  rw [ceil_div_two_eq]
  let E := Finset.univ.filter (fun v : V => Even (G.degree v))
  have hmemE : ∀ v : V, v ∈ E ↔ Even (G.degree v) := by
    intro v; simp [E]
  have hnotE_odd : ∀ v : V, v ∉ E → Odd (G.degree v) := by
    intro v hv
    rw [hmemE] at hv
    exact Nat.not_even_iff_odd.mp hv
  have hcard_le : E.card ≤ 3 := heven
  have hcases : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 ∨ E.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · -- `g = 0`: all odd!
    have hodd : ∀ v : V, Odd (G.degree v) := fun v =>
      hnotE_odd v (by rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty v)
    obtain ⟨D, hP, hDec, hCard⟩ := lovasz_all_odd G hodd
    exact ⟨D, hP, hDec, le_trans hCard (by omega)⟩
  · -- `g = 1`: unique even vertex `z`!
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp h1
    have hz : Even (G.degree z) := (hmemE z).mp (by rw [hz_eq]; exact Finset.mem_singleton_self z)
    have hodd : ∀ v : V, v ≠ z → Odd (G.degree v) := fun v hvz =>
      hnotE_odd v (by rw [hz_eq, Finset.mem_singleton]; exact hvz)
    obtain ⟨D, hP, hDec, hCard⟩ := lovasz_one_even G z hz hodd
    exact ⟨D, hP, hDec, le_trans hCard (by omega)⟩
  · -- `g = 2`: two even vertices `a ≠ b`!
    obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp h2
    have ha : Even (G.degree a) := (hmemE a).mp (by rw [hab_eq]; simp)
    have hb : Even (G.degree b) := (hmemE b).mp (by rw [hab_eq]; simp)
    have hodd : ∀ v : V, v ≠ a → v ≠ b → Odd (G.degree v) := fun v hva hvb =>
      hnotE_odd v (by rw [hab_eq]; simp [hva, hvb])
    obtain ⟨L, hL, hlen, _, _, _⟩ := path_decomp_two_even G hG hab ha hb hodd
    obtain ⟨D, hP, hDec, hCard⟩ := hL.toFinset_decomp
    exact ⟨D, hP, hDec, le_trans hCard (by omega)⟩
  · -- `g = 3`: three even vertices `{a, b, c}` (`n` is ODD!). Attach a leaf at `c` → `g = 2`!
    obtain ⟨a, b, c, hab, hac, hbc, habc_eq⟩ := Finset.card_eq_three.mp h3
    have ha : Even (G.degree a) := (hmemE a).mp (by rw [habc_eq]; simp)
    have hb : Even (G.degree b) := (hmemE b).mp (by rw [habc_eq]; simp)
    have hc : Even (G.degree c) := (hmemE c).mp (by rw [habc_eq]; simp)
    have hodd_rest : ∀ v : V, v ≠ a → v ≠ b → v ≠ c → Odd (G.degree v) := fun v hva hvb hvc =>
      hnotE_odd v (by rw [habc_eq]; simp [hva, hvb, hvc])
    have hodd_n : Odd (Fintype.card V) := by
      have hpart : E.card + (oddVerts G).card = Fintype.card V := by
        have hd : Disjoint E (oddVerts G) := by
          rw [Finset.disjoint_left]; intro v h1 h2
          exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2) ((hmemE v).mp h1)
        have hu : E ∪ oddVerts G = Finset.univ := by
          ext v; simp only [Finset.mem_union, E, oddVerts, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          exact Nat.even_or_odd (G.degree v)
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]
      rcases even_card_oddVerts G with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    let G' := attachLeaf G c
    have hG'_conn : G'.Connected := attachLeaf_connected hG c
    have hdeg_none : G'.degree none = 1 := by
      rw [← card_neighborFinset_eq_degree]
      have heq : G'.neighborFinset none = {some c} := by
        ext x
        rw [mem_neighborFinset, Finset.mem_singleton]
        cases x <;> simp [G', attachLeaf]
      rw [heq, Finset.card_singleton]
    have hdeg_some_c : G'.degree (some c) = G.degree c + 1 := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      have hbi : (G'.neighborFinset (some c) \ {none}).card = (G.neighborFinset c).card := by
        refine Finset.card_bij (fun (x : Option V) _ => x.getD c) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hx
          cases x with
          | none => exact absurd rfl hx.2
          | some u => exact (mem_neighborFinset G c u).mpr hx.1
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hx₁ hx₂
          cases x₁ with
          | none => exact absurd rfl hx₁.2
          | some u₁ =>
            cases x₂ with
            | none => exact absurd rfl hx₂.2
            | some u₂ => exact congrArg some heq
        · intro u hu
          rw [mem_neighborFinset] at hu
          refine ⟨some u, ?_, rfl⟩
          rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton]
          exact ⟨hu, Option.some_ne_none u⟩
      have hnone_mem : none ∈ G'.neighborFinset (some c) :=
        (mem_neighborFinset _ _ _).mpr rfl
      rw [← hbi, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hnone_mem),
          Finset.card_singleton]
      have hpos : 1 ≤ (G'.neighborFinset (some c)).card := Finset.card_pos.mpr ⟨none, hnone_mem⟩
      omega
    have hdeg_some_ne : ∀ v : V, v ≠ c → G'.degree (some v) = G.degree v := by
      intro v hvc
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun (x : Option V) _ => x.getD v) ?_ ?_ ?_
      · intro x hx
        rw [mem_neighborFinset] at hx
        cases x with
        | none => exact absurd hx hvc
        | some u => exact (mem_neighborFinset G v u).mpr hx
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [mem_neighborFinset] at hx₁ hx₂
        cases x₁ with
        | none => exact absurd hx₁ hvc
        | some u₁ =>
          cases x₂ with
          | none => exact absurd hx₂ hvc
          | some u₂ => exact congrArg some heq
      · intro u hu
        rw [mem_neighborFinset] at hu
        exact ⟨some u, (mem_neighborFinset _ _ _).mpr hu, rfl⟩
    have hG'_a : Even (G'.degree (some a)) := by rw [hdeg_some_ne a hac]; exact ha
    have hG'_b : Even (G'.degree (some b)) := by rw [hdeg_some_ne b hbc]; exact hb
    have hG'_odd : ∀ x : Option V, x ≠ some a → x ≠ some b → Odd (G'.degree x) := by
      intro x hxa hxb
      cases x with
      | none => rw [hdeg_none]; exact ⟨0, rfl⟩
      | some v =>
        have hva : v ≠ a := fun h => hxa (congrArg some h)
        have hvb : v ≠ b := fun h => hxb (congrArg some h)
        by_cases hvc : v = c
        · subst hvc
          rw [hdeg_some_c]
          rcases hc with ⟨k, hk⟩
          exact ⟨k, by omega⟩
        · rw [hdeg_some_ne v hvc]
          exact hodd_rest v hva hvb hvc
    obtain ⟨L', hL', hlen', _, _, _⟩ :=
      path_decomp_two_even G' hG'_conn (fun h => hab (Option.some.inj h)) hG'_a hG'_b hG'_odd
    obtain ⟨D', hP', hDec', hCard'⟩ := hL'.toFinset_decomp
    have hcard_opt : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
    have hplus : HasPathDecomp (attachLeaf G c) ((Fintype.card V + 1 + 1) / 2) :=
      ⟨D', hP', hDec', le_trans hCard' (by rw [hlen', hcard_opt]; omega)⟩
    rcases leaf_attachment_endpoint G c hodd_n hplus with ⟨D, hP, hDec, hCard⟩ | ⟨D, hP, hDec, hCard, _⟩
    · exact ⟨D, hP, hDec, le_trans hCard (by omega)⟩
    · exact ⟨D, hP, hDec, hCard⟩

end Erdos583.C6AllOdd
