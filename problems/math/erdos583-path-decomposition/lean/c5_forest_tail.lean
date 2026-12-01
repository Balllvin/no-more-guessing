/- ### 2. Generalized Phase-1 Chain Map (`phase1_extract_sidx`) & Phase-2 (`phase2_absorb_deferred_gen`) -/

/-- **Generalized Phase-1 Chain Extractor (`phase1_extract_sidx`):**
Given `L` (`PairwiseEdgeDisj L`), pivot `a`, uncovered neighbors `B` of `a`, and an optional single
excluded neighbor `p_opt` (the ONLY neighbor of `a` allowed to have `endCount L = 0`), produces:
- `B_good ⊆ B` with `B_good = B` if `p_opt = none` and `(B \ B_good).card ≤ 1` if `p_opt = some p`,
- a sink-index map `sidx : V → ℕ` whose fibers on `B_good` have size `≤ 2`,
- such that for **ANY** subset `A ⊆ B_good` on which `Set.InjOn sidx A`, all edges `{s(a, w) | w ∈ A}`
  absorb cleanly into `L` with ZERO new paths, `endCount L₁ a = endCount L a + A.card`,
  `endCount L₁ w + 1 = endCount L w` for `w ∈ A`, and all other `endCount`s unchanged! -/
theorem phase1_extract_sidx {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (a : V) (B : Finset V) (hadj : ∀ b ∈ B, G.Adj a b)
    (hnot : ∀ b ∈ B, s(a, b) ∉ edgeUnion L)
    (p_opt : Option V) (hp_notB : ∀ p, p_opt = some p → p ∉ B)
    (hend_pos : ∀ v : V, G.Adj a v → (∀ p, p_opt = some p → v ≠ p) → 1 ≤ endCount L v) :
    ∃ (B_good : Finset V) (sidx : V → ℕ),
      B_good ⊆ B ∧
      (p_opt = none → B_good = B) ∧
      (∀ p, p_opt = some p → (B \ B_good).card ≤ 1) ∧
      (∀ i : ℕ, (B_good.filter (fun b => sidx b = i)).card ≤ 2) ∧
      (∀ A : Finset V, A ⊆ B_good → Set.InjOn sidx A →
        ∃ L₁ : List (PathPiece G),
          L₁.length = L.length ∧
          PairwiseEdgeDisj L₁ ∧
          edgeUnion L₁ = edgeUnion L ∪ {e | ∃ w ∈ A, e = s(a, w)} ∧
          endCount L₁ a = endCount L a + A.card ∧
          (∀ w ∈ A, endCount L₁ w + 1 = endCount L w) ∧
          (∀ v : V, v ≠ a → v ∉ A → endCount L₁ v = endCount L v)) := by
  classical
  by_cases hBne : B.Nonempty
  swap
  · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
    subst hB0
    refine ⟨∅, fun _ => 0, Finset.Subset.refl _, fun _ => rfl, fun _ _ => by simp,
      fun _ => by simp, ?_⟩
    intro A hA _
    have hA0 : A = ∅ := Finset.subset_empty.mp hA
    subst hA0
    exact ⟨L, rfl, hL, by ext e; simp, by simp, by simp, fun _ _ _ => rfl⟩
  rcases hBne with ⟨b₀, hb₀B⟩
  let U := {v : V // G.Adj a v}
  let u₀ : U := ⟨b₀, hadj b₀ hb₀B⟩
  let isGood : U → Prop := fun u => ∀ p, p_opt = some p → u.val ≠ p
  have hpos_good : ∀ u : U, isGood u → 1 ≤ endCount L u.val := fun u hg => hend_pos u.val u.property hg
  have hex_idx : ∀ u : U, isGood u → ∃ i : Fin L.length, u.val = (L[i.val]).fst ∨ u.val = (L[i.val]).snd := by
    intro u hg
    have hpos : 0 < endCount L u.val := by have := hpos_good u hg; omega
    obtain ⟨P, hP_mem, hP_end⟩ := exists_mem_end_of_endCount_pos hpos
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hP_mem
    exact ⟨⟨i, hi⟩, hP_end⟩
  have hL_pos : 0 < L.length := by
    obtain ⟨i, _⟩ := hex_idx u₀ (fun p hp heq => hp_notB p hp (heq ▸ hb₀B))
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let i₀ : Fin L.length := ⟨0, hL_pos⟩
  let idx : U → Fin L.length := fun u =>
    if hg : isGood u then Classical.choose (hex_idx u hg) else i₀
  have hidx_good : ∀ u : U, isGood u → u.val = (L[(idx u).val]).fst ∨ u.val = (L[(idx u).val]).snd := by
    intro u hg
    dsimp only [idx]; rw [dif_pos hg]
    exact Classical.choose_spec (hex_idx u hg)
  have hex_step : ∀ u : U,
      ∃ o : Option U,
        (o = none ∧ (¬isGood u ∨ a ∉ (L[(idx u).val]).walk.support)) ∨
        (∃ w : U, o = some w ∧ isGood u ∧ IsFirstStepFrom (L[(idx u).val]) a u.val w.val) := by
    intro u
    by_cases hg : isGood u
    · by_cases ha_in : a ∈ (L[(idx u).val]).walk.support
      · obtain ⟨w, hfs⟩ := exists_firstStepFrom (L[(idx u).val]) ha_in (hidx_good u hg) u.property.ne.symm
        have haw : G.Adj a w := Walk.adj_of_mem_edges (L[(idx u).val]).walk
          ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs))
        exact ⟨some ⟨w, haw⟩, Or.inr ⟨⟨w, haw⟩, rfl, hg, hfs⟩⟩
      · exact ⟨none, Or.inl ⟨rfl, Or.inr ha_in⟩⟩
    · exact ⟨none, Or.inl ⟨rfl, Or.inl hg⟩⟩
  choose step hstep using hex_step
  have hstep_inj : ∀ u₁ u₂ w : U, step u₁ = some w → step u₂ = some w → u₁ = u₂ := by
    intro u₁ u₂ w h1 h2
    rcases hstep u₁ with ⟨hnone, _⟩ | ⟨w₁, hsome₁, _, hfs₁⟩
    · rw [hnone] at h1; cases h1
    rcases hstep u₂ with ⟨hnone, _⟩ | ⟨w₂, hsome₂, _, hfs₂⟩
    · rw [hnone] at h2; cases h2
    have hw1 : w₁ = w := Option.some.inj (hsome₁.symm.trans h1)
    have hw2 : w₂ = w := Option.some.inj (hsome₂.symm.trans h2)
    subst hw1; subst hw2
    have he₁ := isFirstStepFrom_edge_mem hfs₁
    have he₂ := isFirstStepFrom_edge_mem hfs₂
    have hidx_eq : idx u₁ = idx u₂ := by
      by_contra hne
      have hdisj := pairwiseEdgeDisj_getElem hL (idx u₁).isLt (idx u₂).isLt (fun h => hne (Fin.ext h))
      exact Set.disjoint_left.mp hdisj he₁ he₂
    have hfs₂' : IsFirstStepFrom (L[(idx u₁).val]) a u₂.val w.val := by
      have hget : L[(idx u₁).val] = L[(idx u₂).val] := by
        have hval : (idx u₁).val = (idx u₂).val := congrArg Fin.val hidx_eq
        simp only [hval]
      rwa [hget]
    exact Subtype.ext (isFirstStepFrom_unique_end hfs₁ hfs₂')
  have hB_not_range : ∀ b (hb : b ∈ B) (u : U), step u ≠ some ⟨b, hadj b hb⟩ := by
    intro b hb u h
    rcases hstep u with ⟨hnone, _⟩ | ⟨w, hsome, _, hfs⟩
    · rw [hnone] at h; cases h
    have hw : w = ⟨b, hadj b hb⟩ := Option.some.inj (hsome.symm.trans h)
    subst hw
    exact hnot b hb (Set.mem_iUnion₂.mpr ⟨L[(idx u).val], List.getElem_mem _, isFirstStepFrom_edge_mem hfs⟩)
  let iter : U → ℕ → Option U := fun u n => Nat.rec (some u) (fun _ acc => acc.bind step) n
  have hiter_disj_or_eq : ∀ {b₁ b₂ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (i j : ℕ) (u : U),
      iter ⟨b₁, hadj b₁ hb₁⟩ i = some u → iter ⟨b₂, hadj b₂ hb₂⟩ j = some u →
      b₁ = b₂ ∧ i = j := by
    intro b₁ b₂ hb₁ hb₂ i
    induction i with
    | zero =>
      intro j u hi hj
      have hu : u = ⟨b₁, hadj b₁ hb₁⟩ := (Option.some.inj hi).symm
      subst hu
      cases j with
      | zero => exact ⟨congrArg Subtype.val (Option.some.inj hj).symm, rfl⟩
      | succ j' =>
        exfalso
        change (iter _ j').bind step = some _ at hj
        cases hprev : iter ⟨b₂, hadj b₂ hb₂⟩ j' with
        | none => rw [hprev] at hj; simp at hj
        | some v => rw [hprev] at hj; exact hB_not_range b₁ hb₁ v hj
    | succ i' ih =>
      intro j u hi hj
      cases j with
      | zero =>
        exfalso
        have hu : u = ⟨b₂, hadj b₂ hb₂⟩ := (Option.some.inj hj).symm
        subst hu
        change (iter _ i').bind step = some _ at hi
        cases hprev : iter ⟨b₁, hadj b₁ hb₁⟩ i' with
        | none => rw [hprev] at hi; simp at hi
        | some v => rw [hprev] at hi; exact hB_not_range b₂ hb₂ v hi
      | succ j' =>
        change (iter _ i').bind step = some u at hi
        change (iter _ j').bind step = some u at hj
        cases h1 : iter ⟨b₁, hadj b₁ hb₁⟩ i' with
        | none => rw [h1] at hi; simp at hi
        | some v₁ =>
          cases h2 : iter ⟨b₂, hadj b₂ hb₂⟩ j' with
          | none => rw [h2] at hj; simp at hj
          | some v₂ =>
            rw [h1] at hi; rw [h2] at hj
            have hv : v₁ = v₂ := hstep_inj v₁ v₂ u hi hj
            subst hv
            obtain ⟨hb, hij⟩ := ih j' v₁ h1 h2
            exact ⟨hb, congrArg Nat.succ hij⟩
  have hex_chain : ∀ b : V, ∃ (m : ℕ) (w : Fin (m + 1) → U),
      ∀ hbB : b ∈ B,
        (∀ i : Fin (m + 1), iter ⟨b, hadj b hbB⟩ i.val = some (w i)) ∧
        step (w (Fin.last m)) = none := by
    intro b
    by_cases hbB : b ∈ B
    · let y₀ : U := ⟨b, hadj b hbB⟩
      have hex_none : ∃ n : ℕ, iter y₀ n = none := by
        refine Classical.byContradiction fun hall => ?_
        push Not at hall
        let N := Fintype.card U
        have hsome : ∀ i : Fin (N + 1), ∃ u, iter y₀ i.val = some u :=
          fun i => Option.ne_none_iff_exists'.mp (hall i.val)
        choose val hval using hsome
        obtain ⟨x, c, hxc, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val (by simp [N])
        exact hxc (Fin.ext (hiter_disj_or_eq hbB hbB x.val c.val (val x) (hval x) (heq ▸ hval c)).2)
      let kmin := @Nat.find (fun n => iter y₀ n = none) (Classical.decPred _) hex_none
      have hkmin_spec : iter y₀ kmin = none :=
        @Nat.find_spec (fun n => iter y₀ n = none) (Classical.decPred _) hex_none
      have hkmin_pos : 0 < kmin := by
        by_contra h0; have : kmin = 0 := by omega
        rw [this] at hkmin_spec; cases hkmin_spec
      let m := kmin - 1
      have hsome_le : ∀ i : Fin (m + 1), ∃ u : U, iter y₀ i.val = some u := fun i =>
        Option.ne_none_iff_exists'.mp
          (@Nat.find_min (fun n => iter y₀ n = none) (Classical.decPred _) hex_none i.val (by omega))
      choose w hw using hsome_le
      refine ⟨m, w, fun _ => ⟨hw, ?_⟩⟩
      have hlast : iter y₀ (m + 1) = none := by
        have hm1 : m + 1 = kmin := by omega
        rw [hm1]; exact hkmin_spec
      change (iter y₀ m).bind step = none at hlast
      have hwlast := hw (Fin.last m)
      simp only [Fin.val_last] at hwlast
      rw [hwlast, Option.bind_some] at hlast
      exact hlast
    · exact ⟨0, fun _ => u₀, fun h => absurd h hbB⟩
  choose mlen ch hch using hex_chain
  let sink : V → U := fun b => ch b (Fin.last (mlen b))
  let sidx_fin : V → Fin L.length := fun b => idx (sink b)
  let sidx : V → ℕ := fun b => (sidx_fin b).val
  have hsink_inj : Set.InjOn sink B := by
    intro b₁ hb₁ b₂ hb₂ heq
    have h1 := (hch b₁ hb₁).1 (Fin.last (mlen b₁))
    have h2 := (hch b₂ hb₂).1 (Fin.last (mlen b₂))
    dsimp only [sink] at heq
    rw [← heq] at h2
    exact (hiter_disj_or_eq hb₁ hb₂ _ _ (sink b₁) h1 h2).1
  let B_good : Finset V := B.filter (fun b => isGood (sink b))
  have hBg_sub : B_good ⊆ B := Finset.filter_subset _ _
  have hBg_none : p_opt = none → B_good = B := by
    intro hp0
    ext b; simp only [B_good, Finset.mem_filter, and_iff_left_iff_imp]
    intro _ p hp; rw [hp0] at hp; cases hp
  have hBg_some : ∀ p, p_opt = some p → (B \ B_good).card ≤ 1 := by
    intro p hp
    refine Finset.card_le_one.mpr ?_
    intro b₁ hb₁ b₂ hb₂
    simp only [Finset.mem_sdiff, B_good, Finset.mem_filter, not_and] at hb₁ hb₂
    have h1 : (sink b₁).val = p := by
      have := hb₁.2 hb₁.1; dsimp only [isGood] at this; push Not at this
      rcases this with ⟨p', hp', heq⟩
      rwa [← Option.some.inj (hp.symm.trans hp')] at heq
    have h2 : (sink b₂).val = p := by
      have := hb₂.2 hb₂.1; dsimp only [isGood] at this; push Not at this
      rcases this with ⟨p', hp', heq⟩
      rwa [← Option.some.inj (hp.symm.trans hp')] at heq
    exact hsink_inj hb₁.1 hb₂.1 (Subtype.ext (h1.trans h2.symm))
  have hch_good : ∀ b ∈ B_good, ∀ i : Fin (mlen b + 1), isGood (ch b i) := by
    intro b hbBg i
    have hbB : b ∈ B := hBg_sub hbBg
    by_cases hlast : i = Fin.last (mlen b)
    · subst hlast; exact (Finset.mem_filter.mp hbBg).2
    · have hilt : i.val < mlen b := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hlast (Fin.ext h))
      have h1 := (hch b hbB).1 i
      have h2 := (hch b hbB).1 ⟨i.val + 1, by omega⟩
      change (iter _ i.val).bind step = some _ at h2
      rw [h1, Option.bind_some] at h2
      rcases hstep (ch b i) with ⟨hnone, _⟩ | ⟨_, _, hg, _⟩
      · rw [hnone] at h2; cases h2
      · exact hg
  have ha_not_sink : ∀ b ∈ B_good, a ∉ (L[(sidx_fin b).val]).walk.support := by
    intro b hbBg
    have hbB : b ∈ B := hBg_sub hbBg
    have hnone := (hch b hbB).2
    have hg : isGood (sink b) := (Finset.mem_filter.mp hbBg).2
    rcases hstep (sink b) with ⟨_, hng | hnot_a⟩ | ⟨_, hsome, _, _⟩
    · exact absurd hg hng
    · exact hnot_a
    · rw [hsome] at hnone; cases hnone
  have hfib : ∀ i : ℕ, (B_good.filter (fun b => sidx b = i)).card ≤ 2 := by
    intro i
    by_cases hi : i < L.length
    · have hsub : (B_good.filter (fun b => sidx b = i)).image (fun b => (sink b).val) ⊆
          {(L[i]).fst, (L[i]).snd} := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
        rcases Finset.mem_filter.mp hb with ⟨hbBg, hbi⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hend := hidx_good (sink b) (Finset.mem_filter.mp hbBg).2
        have hget : L[(sidx_fin b).val] = L[i] := by
          have hval : (sidx_fin b).val = i := hbi
          simp only [hval]
        change (sink b).val = (L[(sidx_fin b).val]).fst ∨ (sink b).val = (L[(sidx_fin b).val]).snd at hend
        rwa [hget] at hend
      have hval_inj : Set.InjOn (fun b => (sink b).val) (B_good.filter (fun b => sidx b = i)) := by
        intro b₁ hb₁ b₂ hb₂ heq
        exact hsink_inj (hBg_sub (Finset.mem_filter.mp hb₁).1)
          (hBg_sub (Finset.mem_filter.mp hb₂).1) (Subtype.ext heq)
      calc (B_good.filter (fun b => sidx b = i)).card
          = ((B_good.filter (fun b => sidx b = i)).image (fun b => (sink b).val)).card :=
            (Finset.card_image_of_injOn hval_inj).symm
        _ ≤ ({(L[i]).fst, (L[i]).snd} : Finset V).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    · have hemp : B_good.filter (fun b => sidx b = i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b _ hbi
        exact hi (hbi ▸ (sidx_fin b).isLt)
      rw [hemp]; simp
  refine ⟨B_good, sidx, hBg_sub, hBg_none, hBg_some, hfib, ?_⟩
  intro A hA_sub hA_inj_nat
  have hA_inj : Set.InjOn sidx_fin A := fun x hx y hy hxy =>
    hA_inj_nat hx hy (congrArg Fin.val hxy)
  have hexec_sub : ∀ (T : List V), T.Nodup → (∀ x ∈ T, x ∈ A) →
      ∃ L₁ : List (PathPiece G),
        ∃ hlen : L₁.length = L.length,
        PairwiseEdgeDisj L₁ ∧
        edgeUnion L₁ = edgeUnion L ∪ {e | ∃ x ∈ T, e = s(a, x)} ∧
        endCount L₁ a = endCount L a + T.length ∧
        (∀ x ∈ T, endCount L₁ x + 1 = endCount L x) ∧
        (∀ v : V, v ≠ a → v ∉ T → endCount L₁ v = endCount L v) ∧
        (∀ x ∈ A, x ∉ T →
          (∀ i : Fin (mlen x + 1), (ch x i).val = (L₁[(idx (ch x i)).val]'(hlen.symm ▸ (idx (ch x i)).isLt)).fst ∨
                                   (ch x i).val = (L₁[(idx (ch x i)).val]'(hlen.symm ▸ (idx (ch x i)).isLt)).snd) ∧
          (∀ i : Fin (mlen x), IsFirstStepFrom (L₁[(idx (ch x i.castSucc)).val]'(hlen.symm ▸ (idx (ch x i.castSucc)).isLt))
                                 a (ch x i.castSucc).val (ch x i.succ).val) ∧
          a ∉ (L₁[(sidx_fin x).val]'(hlen.symm ▸ (sidx_fin x).isLt)).walk.support) := by
    intro T
    induction T with
    | nil =>
      intro _ _
      refine ⟨L, rfl, hL, by ext e; simp, by simp, by simp, fun _ _ _ => rfl, ?_⟩
      intro x hxA _
      have hxBg : x ∈ B_good := hA_sub hxA
      have hxB : x ∈ B := hBg_sub hxBg
      refine ⟨fun i => hidx_good (ch x i) (hch_good x hxBg i), ?_, ha_not_sink x hxBg⟩
      intro i
      have hi1 := (hch x hxB).1 i.castSucc
      have hi2 := (hch x hxB).1 i.succ
      simp only [Fin.val_castSucc] at hi1
      change (iter _ i.val).bind step = some (ch x i.succ) at hi2
      rw [hi1, Option.bind_some] at hi2
      rcases hstep (ch x i.castSucc) with ⟨hnone, _⟩ | ⟨w, hsome, _, hfs⟩
      · rw [hnone] at hi2; cases hi2
      · rw [hsome] at hi2
        have hw : w = ch x i.succ := Option.some.inj hi2
        exact hw ▸ hfs
    | cons a₀ T ih =>
      intro hnd hTA
      rw [List.nodup_cons] at hnd
      have ha₀A : a₀ ∈ A := hTA a₀ List.mem_cons_self
      have ha₀Bg : a₀ ∈ B_good := hA_sub ha₀A
      have ha₀B : a₀ ∈ B := hBg_sub ha₀Bg
      obtain ⟨L₀, hlen₀, hL₀_disj, hL₀_union, hL₀_eca, hL₀_ecT, hL₀_ecO, hL₀_rem⟩ :=
        ih hnd.2 (fun x hx => hTA x (List.mem_cons_of_mem _ hx))
      obtain ⟨ha₀_ends, ha₀_steps, ha₀_sink_not⟩ := hL₀_rem a₀ ha₀A hnd.1
      have hch0_eq : (ch a₀ 0).val = a₀ := by
        have h0 := (hch a₀ ha₀B).1 0
        exact congrArg Subtype.val (Option.some.inj h0).symm
      have ha₀_not_L₀ : s(a, (ch a₀ 0).val) ∉ edgeUnion L₀ := by
        rw [hch0_eq, hL₀_union]
        rintro (hm | ⟨x, hxT, heq⟩)
        · exact hnot a₀ ha₀B hm
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · subst h; exact hnd.1 hxT
          · exact (hadj x (hBg_sub (hA_sub (hTA x (List.mem_cons_of_mem _ hxT))))).ne h
      let w₀ : Fin (mlen a₀ + 1) → V := fun i => (ch a₀ i).val
      let idx₀ : Fin (mlen a₀ + 1) → Fin L₀.length :=
        fun i => ⟨(idx (ch a₀ i)).val, hlen₀.symm ▸ (idx (ch a₀ i)).isLt⟩
      have hw₀_inj : Function.Injective w₀ := fun i j hij =>
        Fin.ext (hiter_disj_or_eq ha₀B ha₀B i.val j.val (ch a₀ i)
          ((hch a₀ ha₀B).1 i) (Subtype.ext hij ▸ (hch a₀ ha₀B).1 j)).2
      have hadj0 : G.Adj a (w₀ 0) := by dsimp only [w₀]; rw [hch0_eq]; exact hadj a₀ ha₀B
      obtain ⟨L₁, hlen₁, hL₁_disj, hL₁_union, hL₁_eca, hL₁_eca0, hL₁_ecO, hL₁_unch, hL₁_pres⟩ :=
        absorb_chain_tracking_ec (mlen a₀) L₀ hL₀_disj a w₀ idx₀
          hw₀_inj (fun i => (ch a₀ i).property.ne.symm) hadj0
          ha₀_not_L₀ ha₀_ends ha₀_steps ha₀_sink_not
      have hw0_eq : w₀ 0 = a₀ := hch0_eq
      rw [hw0_eq] at hL₁_union hL₁_eca0 hL₁_ecO
      refine ⟨L₁, hlen₁.trans hlen₀, hL₁_disj, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hL₁_union, hL₀_union]
        ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons]
        constructor
        · rintro (rfl | heL | ⟨x, hxT, rfl⟩)
          · exact Or.inr ⟨a₀, Or.inl rfl, rfl⟩
          · exact Or.inl heL
          · exact Or.inr ⟨x, Or.inr hxT, rfl⟩
        · rintro (heL | ⟨x, rfl | hxT, rfl⟩)
          · exact Or.inr (Or.inl heL)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨x, hxT, rfl⟩)
      · rw [hL₁_eca, hL₀_eca, List.length_cons]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxT
        · rw [hL₁_eca0, hL₀_ecO x (hadj x ha₀B).ne.symm hnd.1]
        · have hx_ne : x ≠ a₀ := fun h => hnd.1 (h ▸ hxT)
          have hx_nea : x ≠ a := (hadj x (hBg_sub (hA_sub (hTA x (List.mem_cons_of_mem _ hxT))))).ne.symm
          rw [hL₁_ecO x hx_nea hx_ne, hL₀_ecT x hxT]
      · intro v hva hvnot
        rw [List.mem_cons, not_or] at hvnot
        rw [hL₁_ecO v hva hvnot.1, hL₀_ecO v hva hvnot.2]
      · intro x hxA hx_not_cons
        rw [List.mem_cons, not_or] at hx_not_cons
        have hx_ne_a₀ : x ≠ a₀ := hx_not_cons.1
        have hxBg : x ∈ B_good := hA_sub hxA
        have hxB : x ∈ B := hBg_sub hxBg
        obtain ⟨hx_ends, hx_steps, hx_sink_not⟩ := hL₀_rem x hxA hx_not_cons.2
        have hdisj_ch : ∀ (i : Fin (mlen x + 1)) (k' : Fin (mlen a₀ + 1)), (ch x i).val ≠ w₀ k' := by
          intro i k' heq
          have := (hiter_disj_or_eq hxB ha₀B i.val k'.val (ch x i)
            ((hch x hxB).1 i) (Subtype.ext heq ▸ (hch a₀ ha₀B).1 k')).1
          exact hx_ne_a₀ this
        have hsidx_not_in_idx₀ : ∀ k' : Fin (mlen a₀ + 1),
            idx₀ k' ≠ ⟨(sidx_fin x).val, hlen₀.symm ▸ (sidx_fin x).isLt⟩ := by
          intro k' heq
          have heq' : idx (ch a₀ k') = sidx_fin x := Fin.ext (by simpa [idx₀] using congrArg Fin.val heq)
          by_cases hlast : k' = Fin.last (mlen a₀)
          · subst hlast
            exact hx_ne_a₀ (hA_inj hxA ha₀A heq'.symm)
          · have hk_lt : k'.val < mlen a₀ :=
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k'.isLt) (fun h => hlast (Fin.ext h))
            have hk1 := (hch a₀ ha₀B).1 k'
            have hk2 := (hch a₀ ha₀B).1 ⟨k'.val + 1, by omega⟩
            change (iter _ k'.val).bind step = some _ at hk2
            rw [hk1, Option.bind_some] at hk2
            rcases hstep (ch a₀ k') with ⟨hnone, _⟩ | ⟨_, _, _, hfs⟩
            · rw [hnone] at hk2; cases hk2
            · have ha_in : a ∈ (L[(idx (ch a₀ k')).val]).walk.support :=
                Walk.fst_mem_support_of_mem_edges _
                  ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs))
              have hget : L[(idx (ch a₀ k')).val] = L[(sidx_fin x).val] := by
                have hval : (idx (ch a₀ k')).val = (sidx_fin x).val := congrArg Fin.val heq'
                simp only [hval]
              rw [hget] at ha_in
              exact ha_not_sink x hxBg ha_in
        have hsidx_unch : L₁[(sidx_fin x).val]'((hlen₁.trans hlen₀).symm ▸ (sidx_fin x).isLt) =
            L₀[(sidx_fin x).val]'(hlen₀.symm ▸ (sidx_fin x).isLt) :=
          hL₁_unch ⟨(sidx_fin x).val, hlen₀.symm ▸ (sidx_fin x).isLt⟩ hsidx_not_in_idx₀
        have hstep_ne_sink₀ : ∀ (i : Fin (mlen x)),
            (⟨(idx (ch x i.castSucc)).val, hlen₀.symm ▸ (idx (ch x i.castSucc)).isLt⟩ : Fin L₀.length) ≠
              idx₀ (Fin.last (mlen a₀)) := by
          intro i heq
          have heq' : idx (ch x i.castSucc) = sidx_fin a₀ :=
            Fin.ext (by simpa [idx₀, sidx_fin, sink] using congrArg Fin.val heq)
          have hk1 := (hch x hxB).1 i.castSucc
          have hk2 := (hch x hxB).1 i.succ
          simp only [Fin.val_castSucc] at hk1
          change (iter _ i.val).bind step = some _ at hk2
          rw [hk1, Option.bind_some] at hk2
          rcases hstep (ch x i.castSucc) with ⟨hnone, _⟩ | ⟨_, _, _, hfs0⟩
          · rw [hnone] at hk2; cases hk2
          · have ha_in : a ∈ (L[(idx (ch x i.castSucc)).val]).walk.support :=
              Walk.fst_mem_support_of_mem_edges _
                ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs0))
            have hget : L[(idx (ch x i.castSucc)).val] = L[(sidx_fin a₀).val] := by
              have hval : (idx (ch x i.castSucc)).val = (sidx_fin a₀).val := congrArg Fin.val heq'
              simp only [hval]
            rw [hget] at ha_in
            exact ha_not_sink a₀ ha₀Bg ha_in
        refine ⟨?_, ?_, ?_⟩
        · intro i
          by_cases hlast : i = Fin.last (mlen x)
          · subst hlast
            have h1 := hx_ends (Fin.last (mlen x))
            change (sink x).val = (L₀[(sidx_fin x).val]'(hlen₀.symm ▸ (sidx_fin x).isLt)).fst ∨
                   (sink x).val = (L₀[(sidx_fin x).val]'(hlen₀.symm ▸ (sidx_fin x).isLt)).snd at h1
            change (sink x).val = (L₁[(sidx_fin x).val]'((hlen₁.trans hlen₀).symm ▸ (sidx_fin x).isLt)).fst ∨
                   (sink x).val = (L₁[(sidx_fin x).val]'((hlen₁.trans hlen₀).symm ▸ (sidx_fin x).isLt)).snd
            rw [hsidx_unch]; exact h1
          · have hi_lt : i.val < mlen x :=
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hlast (Fin.ext h))
            let i' : Fin (mlen x) := ⟨i.val, hi_lt⟩
            have hi_eq : i = i'.castSucc := Fin.ext rfl
            rw [hi_eq]
            exact (hL₁_pres ⟨(idx (ch x i'.castSucc)).val, hlen₀.symm ▸ (idx (ch x i'.castSucc)).isLt⟩
              (ch x i'.castSucc).val (ch x i'.succ).val (hstep_ne_sink₀ i') (hdisj_ch i'.castSucc)
              (hx_ends i'.castSucc) (hx_steps i')).1
        · intro i
          exact (hL₁_pres ⟨(idx (ch x i.castSucc)).val, hlen₀.symm ▸ (idx (ch x i.castSucc)).isLt⟩
            (ch x i.castSucc).val (ch x i.succ).val (hstep_ne_sink₀ i) (hdisj_ch i.castSucc)
            (hx_ends i.castSucc) (hx_steps i)).2
        · rw [hsidx_unch]; exact hx_sink_not
  obtain ⟨L₁, hlen₁, hL₁_disj, hL₁_union, hL₁_eca, hL₁_ecA, hL₁_ecO, _⟩ :=
    hexec_sub A.toList (Finset.nodup_toList A) (fun x hx => (Finset.mem_toList).mp hx)
  refine ⟨L₁, hlen₁, hL₁_disj, ?_, ?_, ?_, ?_⟩
  · rw [hL₁_union]; ext e; simp [Finset.mem_toList]
  · rw [hL₁_eca, Finset.length_toList]
  · intro x hx; exact hL₁_ecA x (Finset.mem_toList.mpr hx)
  · intro v hva hvA; exact hL₁_ecO v hva (by simpa [Finset.mem_toList] using hvA)

/-- **Generalized Phase-2 Sequential Local Absorption (`phase2_absorb_deferred_gen`):**
Absorbs `{s(a, w) | w ∈ D}` around each `w ∈ D` (where every `G`-neighbor `u ≠ a` of `w` is odd in
`G` and has `endCount L u = 1`), turning `endCount L a = D.card + c₀` into `c₀` (for ANY `c₀ : ℕ`,
including `c₀ = 0, 1, 2`!), `endCount L w = 1 → 2` for `w ∈ D`, and keeping all other `endCount`s
and `L.length` unchanged! -/
private lemma phase2_absorb_deferred_gen {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (D : Finset V) (c₀ : ℕ)
    (hD_adj : ∀ w ∈ D, G.Adj a w)
    (hD_ev : ∀ w ∈ D, Even (G.degree w))
    (hD_nb_odd : ∀ w ∈ D, ∀ u : V, u ≠ a → G.Adj w u → Odd (G.degree u))
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (hD_not : ∀ w ∈ D, s(a, w) ∉ edgeUnion L)
    (hL_a : endCount L a = D.card + c₀)
    (hL_D : ∀ w ∈ D, endCount L w = 1)
    (hL_odd : ∀ u : V, u ≠ a → Odd (G.degree u) → endCount L u = 1) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = edgeUnion L ∪ {e | ∃ w ∈ D, e = s(a, w)} ∧
      endCount L' a = c₀ ∧
      (∀ w ∈ D, endCount L' w = 2) ∧
      (∀ v : V, v ≠ a → v ∉ D → endCount L' v = endCount L v) := by
  induction D using Finset.induction_on generalizing L with
  | empty =>
    refine ⟨L, rfl, hL, by ext e; simp, by simpa using hL_a, by simp, fun _ _ _ => rfl⟩
  | insert w₀ s hw₀s ih =>
    have hw₀_adj : G.Adj a w₀ := hD_adj w₀ (Finset.mem_insert_self w₀ s)
    have hw₀_ev : Even (G.degree w₀) := hD_ev w₀ (Finset.mem_insert_self w₀ s)
    have hw₀_not : s(w₀, a) ∉ edgeUnion L := by
      rw [Sym2.eq_swap]; exact hD_not w₀ (Finset.mem_insert_self w₀ s)
    have ha_pos : 1 ≤ endCount L a := by
      have hcard_ins : (insert w₀ s).card = s.card + 1 := Finset.card_insert_of_notMem hw₀s
      omega
    have hnb_pos : ∀ u : V, s(w₀, u) ∈ edgeUnion L → 1 ≤ endCount L u := by
      intro u hu
      have hw₀u : G.Adj w₀ u := adj_of_edgeUnion hu
      by_cases hua : u = a
      · rwa [hua]
      · have hu_odd : Odd (G.degree u) := hD_nb_odd w₀ (Finset.mem_insert_self w₀ s) u hua hw₀u
        rw [hL_odd u hua hu_odd]
    obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_union, hL₁_w0, hL₁_a, hL₁_other⟩ :=
      local_absorb_uncovered_edge L hL w₀ a hw₀_adj.symm hw₀_not ha_pos hnb_pos
    have hcard_ins : (insert w₀ s).card = s.card + 1 := Finset.card_insert_of_notMem hw₀s
    have hL₁_a_eq : endCount L₁ a = s.card + c₀ := by omega
    have hL₁_w0_eq : endCount L₁ w₀ = 2 := by
      have := hL_D w₀ (Finset.mem_insert_self w₀ s); omega
    have hs_not : ∀ w ∈ s, s(a, w) ∉ edgeUnion L₁ := by
      intro w hws
      rw [hL₁_union]
      rintro (heq | hm)
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨haw0, _⟩ | ⟨_, hww0⟩
        · exact hw₀_adj.ne haw0
        · exact hw₀s (hww0 ▸ hws)
      · exact hD_not w (Finset.mem_insert_of_mem hws) hm
    have hs_ec : ∀ w ∈ s, endCount L₁ w = 1 := by
      intro w hws
      have hww0 : w ≠ w₀ := fun h => hw₀s (h ▸ hws)
      have hwa : w ≠ a := (hD_adj w (Finset.mem_insert_of_mem hws)).ne.symm
      rw [hL₁_other w hww0 hwa]
      exact hL_D w (Finset.mem_insert_of_mem hws)
    have hL₁_odd : ∀ u : V, u ≠ a → Odd (G.degree u) → endCount L₁ u = 1 := by
      intro u hua hu_odd
      have huw0 : u ≠ w₀ := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ hw₀_ev)
      rw [hL₁_other u huw0 hua]
      exact hL_odd u hua hu_odd
    obtain ⟨L', hL'_len, hL'_disj, hL'_union, hL'_a, hL'_s, hL'_other⟩ :=
      ih (fun w hw => hD_adj w (Finset.mem_insert_of_mem hw))
         (fun w hw => hD_ev w (Finset.mem_insert_of_mem hw))
         (fun w hw => hD_nb_odd w (Finset.mem_insert_of_mem hw))
         L₁ hL₁_disj hs_not hL₁_a_eq hs_ec hL₁_odd
    refine ⟨L', hL'_len.trans hL₁_len, hL'_disj, ?_, hL'_a, ?_, ?_⟩
    · rw [hL'_union, hL₁_union, Sym2.eq_swap]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, Finset.mem_insert]
      constructor
      · rintro ((rfl | heL) | ⟨w, hws, rfl⟩)
        · exact Or.inr ⟨w₀, Or.inl rfl, rfl⟩
        · exact Or.inl heL
        · exact Or.inr ⟨w, Or.inr hws, rfl⟩
      · rintro (heL | ⟨w, rfl | hws, rfl⟩)
        · exact Or.inl (Or.inr heL)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨w, hws, rfl⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hws
      · rw [hL'_other w hw₀_adj.ne.symm hw₀s, hL₁_w0_eq]
      · exact hL'_s w hws
    · intro v hva hvnot
      have hvw0 : v ≠ w₀ := fun h => hvnot (h ▸ Finset.mem_insert_self w₀ s)
      have hvs : v ∉ s := fun h => hvnot (Finset.mem_insert_of_mem h)
      rw [hL'_other v hva hvs, hL₁_other v hvw0 hva]

/- ### 3. Unconditional `HasCleanPair` for ALL `IsEvenIndepSet` Graphs (Arbitrary `Δ`!) -/

/-- **Unconditional `HasCleanPair` for Even Independent Sets (`hasCleanPair_of_evenIndepSet`):**
Every finite simple graph `G` (connected or disconnected, arbitrary `Δ`!) whose even-degree
vertices form an independent set satisfies `HasCleanPair G`! -/
theorem hasCleanPair_of_evenIndepSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hind : IsEvenIndepSet G) : HasCleanPair G := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → IsEvenIndepSet G → HasCleanPair G from
    this G.edgeFinset.card G rfl hind
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hind
    by_cases hcase0 : ∀ v : V, Even (G.degree v) → G.degree v = 0
    · obtain ⟨L, hclean, _⟩ := pyber_clean_case0 G hcase0
      have hemp : evenSupport G L = ∅ := by
        ext v; simp only [mem_evenSupport, Finset.notMem_empty, iff_false, not_and]
        intro hv_ev h2
        have h0 := hcase0 v hv_ev
        -- `endCount L v = 2` contradicts `G.degree v = 0`!
        obtain ⟨P, hP_mem, hP_end⟩ := exists_mem_end_of_endCount_pos (by omega : 0 < endCount L v)
        have hne : P.fst ≠ P.snd := P.ne_ends
        have hlen : 0 < P.walk.length := by
          cases hw : P.walk with
          | nil => exact absurd rfl hne
          | cons _ _ => simp
        have hadj : ∃ w, G.Adj v w := by
          rcases hP_end with rfl | rfl
          · cases hw : P.walk with
            | nil => exact absurd rfl hne
            | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
          · cases hw : P.walk.reverse with
            | nil =>
              have := Walk.Nil.eq (by simp [hw] : P.walk.reverse.Nil)
              exact absurd this.symm hne
            | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
        rcases hadj with ⟨w, hvw⟩
        have hpos := deg_pos_of_adj hvw
        omega
      exact ⟨L, L, hclean, hclean, by rw [hemp]; exact Finset.disjoint_empty_left _⟩
    · push Not at hcase0
      rcases hcase0 with ⟨w₀, hw₀_ev, hw₀_ne0⟩
      have hw₀_pos : 0 < (G.neighborFinset w₀).card := by
        rw [G.card_neighborFinset_eq_degree]; omega
      obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hw₀_pos
      have hpw₀ : G.Adj p w₀ := ((mem_neighborFinset G w₀ p).mp hp_mem).symm
      have hp_odd : Odd (G.degree p) := hind w₀ p hpw₀.symm hw₀_ev
      let Ep : Finset V := Finset.univ.filter (fun w => G.Adj p w ∧ Even (G.degree w))
      have hEp_adj : ∀ w ∈ Ep, G.Adj p w := fun w hw => (Finset.mem_filter.mp hw).2.1
      have hEp_ev : ∀ w ∈ Ep, Even (G.degree w) := fun w hw => (Finset.mem_filter.mp hw).2.2
      have hw₀_Ep : w₀ ∈ Ep := Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hpw₀, hw₀_ev⟩
      let S : Set (Sym2 V) := {e | ∃ w ∈ Ep, e = s(p, w)}
      let H := delEdges G S
      have hH_le : H ≤ G := delEdges_le G S
      obtain ⟨hdeg_p, hdeg_Ep, hdeg_other⟩ := degree_delStar G p Ep hEp_adj
      have hH_lt : H.edgeFinset.card < m := by
        rw [← hm]
        exact card_edgeFinset_delEdges_lt G S (e := s(p, w₀)) hpw₀ ⟨w₀, hw₀_Ep, rfl⟩
      have hH_odd_Ep : ∀ w ∈ Ep, Odd (H.degree w) := by
        intro w hw
        have hpos := deg_pos_of_adj (hEp_adj w hw).symm
        have hd := hdeg_Ep w hw
        rcases hEp_ev w hw with ⟨r, hr⟩
        exact ⟨r - 1, by omega⟩
      have hH_ind : IsEvenIndepSet H := by
        intro u v huv hev_u
        have huv_G : G.Adj u v := huv.1
        have huv_notS : s(u, v) ∉ S := huv.2
        have hu_notEp : u ∉ Ep := fun huEp =>
          (Nat.not_even_iff_odd.mpr (hH_odd_Ep u huEp)) hev_u
        have hv_notEp : v ∉ Ep := by
          intro hvEp
          by_cases hup : u = p
          · subst hup; exact huv_notS ⟨v, hvEp, rfl⟩
          · have hu_ev_G : Even (G.degree u) := by rwa [← hdeg_other u hup hu_notEp]
            exact (Nat.not_even_iff_odd.mpr (hind u v huv_G hu_ev_G)) (hEp_ev v hvEp)
        by_cases hup : u = p
        · subst hup
          have hvp : v ≠ u := huv_G.ne.symm
          have hv_odd_G : Odd (G.degree v) := by
            rw [← Nat.not_even_iff_odd]; intro hv_ev
            exact hv_notEp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv_G, hv_ev⟩)
          rwa [hdeg_other v hvp hv_notEp]
        · have hu_ev_G : Even (G.degree u) := by rwa [← hdeg_other u hup hu_notEp]
          have hv_odd_G : Odd (G.degree v) := hind u v huv_G hu_ev_G
          by_cases hvp : v = p
          · subst hvp
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv_G.symm, hu_ev_G⟩) hu_notEp
          · rwa [hdeg_other v hvp hv_notEp]
      obtain ⟨L₁', L₂', hcl₁', hcl₂', hdisj'⟩ := ih H.edgeFinset.card hH_lt H rfl hH_ind
      -- Map helper `H → G`
      have mapH : ∀ (LH : List (PathPiece H)), IsCleanDecomp H LH →
          let LM := LH.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
          PairwiseEdgeDisj LM ∧ edgeUnion LM = H.edgeSet ∧
          (∀ v : V, endCount LM v = endCount LH v) ∧
          (∀ w ∈ Ep, s(p, w) ∉ edgeUnion LM) ∧
          (∀ v : V, G.Adj p v → 1 ≤ endCount LM v) := by
        intro LH hclH
        refine ⟨hclH.1.1.map _ _, ?_,
          fun v => endCount_map_apply (homLe hH_le) (homLe_injective hH_le) LH v, ?_, ?_⟩
        · rw [edgeUnion_map, hclH.1.2]
          ext e; simp only [Set.mem_image]
          constructor
          · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact he'
          · intro he; induction e using Sym2.ind with | _ a b => exact ⟨s(a, b), he, by simp [homLe]⟩
        · intro w hw hm
          rw [edgeUnion_map, hclH.1.2] at hm
          rcases Set.mem_image.mp hm with ⟨e', he', heq⟩
          have he_eq : e' = s(p, w) := by
            induction e' using Sym2.ind with | _ x y => simpa [homLe] using heq
          rw [he_eq] at he'
          exact he'.2 ⟨w, hw, rfl⟩
        · intro v hpv
          rw [endCount_map_apply (homLe hH_le) (homLe_injective hH_le) LH v]
          by_cases hvEp : v ∈ Ep
          · rw [hclH.2.1 v (hH_odd_Ep v hvEp)]
          · have hv_odd_G : Odd (G.degree v) := by
              rw [← Nat.not_even_iff_odd]; intro hev
              exact hvEp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpv, hev⟩)
            have hv_odd_H : Odd (H.degree v) := by rwa [hdeg_other v hpv.ne.symm hvEp]
            rw [hclH.2.1 v hv_odd_H]
      let LM₁ := L₁'.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
      let LM₂ := L₂'.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
      obtain ⟨hLM1_disj, hLM1_union, hLM1_ec, hLM1_not, hLM1_nb⟩ := mapH L₁' hcl₁'
      obtain ⟨hLM2_disj, hLM2_union, hLM2_ec, hLM2_not, hLM2_nb⟩ := mapH L₂' hcl₂'
      obtain ⟨Bg₁, sidx₁, _, hBg1_eq, _, hfib₁, hexec₁⟩ :=
        phase1_extract_sidx LM₁ hLM1_disj p Ep hEp_adj hLM1_not none (fun _ h => by cases h)
          (fun v hpv _ => hLM1_nb v hpv)
      obtain ⟨Bg₂, sidx₂, _, hBg2_eq, _, hfib₂, hexec₂⟩ :=
        phase1_extract_sidx LM₂ hLM2_disj p Ep hEp_adj hLM2_not none (fun _ h => by cases h)
          (fun v hpv _ => hLM2_nb v hpv)
      have hBg1 : Bg₁ = Ep := hBg1_eq rfl
      have hBg2 : Bg₂ = Ep := hBg2_eq rfl
      subst hBg1; subst hBg2
      obtain ⟨C₁, C₂, hCdisj, hCunion, hCc1, hCc2, hC1f1, hC2f1, hC1f2, hC2f2, _⟩ :=
        balanced_two_fiber_partition Ep sidx₁ hfib₁ sidx₂ hfib₂ none (fun _ h => by cases h)
      -- Helper to lift `LM` using Phase 1 on `A ⊆ Ep` + Phase 2 on `D = Ep \ A`!
      have lift_side : ∀ (LH : List (PathPiece H)) (hclH : IsCleanDecomp H LH)
          (LM : List (PathPiece G)),
          LM = LH.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le)) →
          ∀ (A : Finset V), A ⊆ Ep →
          (∃ L₁ : List (PathPiece G),
            L₁.length = LM.length ∧ PairwiseEdgeDisj L₁ ∧
            edgeUnion L₁ = edgeUnion LM ∪ {e | ∃ w ∈ A, e = s(p, w)} ∧
            endCount L₁ p = endCount LM p + A.card ∧
            (∀ w ∈ A, endCount L₁ w + 1 = endCount LM w) ∧
            (∀ v : V, v ≠ p → v ∉ A → endCount L₁ v = endCount LM v)) →
          endCount LM p + A.card = (Ep \ A).card + 1 →
          ∃ L_G : List (PathPiece G),
            IsCleanDecomp G L_G ∧
            (∀ v : V, Even (G.degree v) → v ∈ evenSupport G L_G →
              (v ∈ Ep \ A) ∨ (v ∉ Ep ∧ v ∈ evenSupport H LH)) := by
        intro LH hclH LM hLM_eq A hA_sub hP1 hbal
        subst hLM_eq
        obtain ⟨_, hLM_union, hLM_ec, hLM_not, _⟩ := mapH LH hclH
        obtain ⟨L₁, _, hL₁_disj, hL₁_union, hL₁_ecp, hL₁_ecA, hL₁_ecO⟩ := hP1
        let D := Ep \ A
        have hD_not : ∀ w ∈ D, s(p, w) ∉ edgeUnion L₁ := by
          intro w hwD
          have hwEp := (Finset.mem_sdiff.mp hwD).1
          have hwA := (Finset.mem_sdiff.mp hwD).2
          rw [hL₁_union]
          rintro (hm | ⟨x, hxA, heq⟩)
          · exact hLM_not w hwEp hm
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨_, hwx⟩ | ⟨hpx, _⟩
            · exact hwA (hwx ▸ hxA)
            · exact (hEp_adj x (hA_sub hxA)).ne hpx
        have hL₁_D : ∀ w ∈ D, endCount L₁ w = 1 := by
          intro w hwD
          have hwEp := (Finset.mem_sdiff.mp hwD).1
          have hwA := (Finset.mem_sdiff.mp hwD).2
          rw [hL₁_ecO w (hEp_adj w hwEp).ne.symm hwA, hLM_ec w]
          exact hclH.2.1 w (hH_odd_Ep w hwEp)
        have hL₁_odd : ∀ u : V, u ≠ p → Odd (G.degree u) → endCount L₁ u = 1 := by
          intro u hup hu_odd
          have huEp : u ∉ Ep := fun hu => (Nat.not_even_iff_odd.mpr hu_odd) (hEp_ev u hu)
          have huA : u ∉ A := fun hu => huEp (hA_sub hu)
          rw [hL₁_ecO u hup huA, hLM_ec u]
          exact hclH.2.1 u (by rwa [hdeg_other u hup huEp])
        obtain ⟨L₂, _, hL₂_disj, hL₂_union, hL₂_ecp, hL₂_ecD, hL₂_ecO⟩ :=
          phase2_absorb_deferred_gen G p D 1
            (fun w hw => hEp_adj w (Finset.mem_sdiff.mp hw).1)
            (fun w hw => hEp_ev w (Finset.mem_sdiff.mp hw).1)
            (fun w hw u _ hwu => hind w u hwu (hEp_ev w (Finset.mem_sdiff.mp hw).1))
            L₁ hL₁_disj hD_not (by rw [hL₁_ecp]; exact hbal) hL₁_D hL₁_odd
        have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
          rw [hL₂_union, hL₁_union, hLM_union]
          ext e; simp only [Set.mem_union, Set.mem_ofPred_eq, H, delEdges_edgeSet, Set.mem_sdiff, S]
          constructor
          · rintro ((⟨heG, _⟩ | ⟨x, hxA, rfl⟩) | ⟨w, hwD, rfl⟩)
            · exact heG
            · exact hEp_adj x (hA_sub hxA)
            · exact hEp_adj w (Finset.mem_sdiff.mp hwD).1
          · intro heG
            by_cases heS : ∃ w ∈ Ep, e = s(p, w)
            · rcases heS with ⟨w, hwEp, rfl⟩
              by_cases hwA : w ∈ A
              · exact Or.inl (Or.inr ⟨w, hwA, rfl⟩)
              · exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwEp, hwA⟩, rfl⟩
            · exact Or.inl (Or.inl ⟨heG, heS⟩)
        refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, ?_⟩
        · intro v hv_odd
          by_cases hvp : v = p
          · subst hvp; exact hL₂_ecp
          · have hvEp : v ∉ Ep := fun hv => (Nat.not_even_iff_odd.mpr hv_odd) (hEp_ev v hv)
            have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
            rw [hL₂_ecO v hvp hvD]; exact hL₁_odd v hvp hv_odd
        · intro v hv_ev
          have hvp : v ≠ p := fun h => (Nat.not_even_iff_odd.mpr hp_odd) (h ▸ hv_ev)
          by_cases hvEp : v ∈ Ep
          · by_cases hvA : v ∈ A
            · left
              have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
              rw [hL₂_ecO v hvp hvD]
              have h1 := hL₁_ecA v hvA
              have h2 : endCount (LH.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))) v = 1 := by
                rw [hLM_ec v]; exact hclH.2.1 v (hH_odd_Ep v hvEp)
              omega
            · right; exact hL₂_ecD v (Finset.mem_sdiff.mpr ⟨hvEp, hvA⟩)
          · have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
            have hvA : v ∉ A := fun hv => hvEp (hA_sub hv)
            rw [hL₂_ecO v hvp hvD, hL₁_ecO v hvp hvA, hLM_ec v]
            exact hclH.2.2 v (by rwa [hdeg_other v hvp hvEp])
        · intro v hv_ev hv_supp
          have h2 := (mem_evenSupport.mp hv_supp).2
          have hvp : v ≠ p := fun h => (Nat.not_even_iff_odd.mpr hp_odd) (h ▸ hv_ev)
          by_cases hvEp : v ∈ Ep
          · by_cases hvA : v ∈ A
            · exfalso
              have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
              rw [hL₂_ecO v hvp hvD] at h2
              have h1 := hL₁_ecA v hvA
              have h3 : endCount (LH.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))) v = 1 := by
                rw [hLM_ec v]; exact hclH.2.1 v (hH_odd_Ep v hvEp)
              omega
            · exact Or.inl (Finset.mem_sdiff.mpr ⟨hvEp, hvA⟩)
          · refine Or.inr ⟨hvEp, mem_evenSupport.mpr ⟨by rwa [hdeg_other v hvp hvEp], ?_⟩⟩
            have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
            have hvA : v ∉ A := fun hv => hvEp (hA_sub hv)
            rwa [hL₂_ecO v hvp hvD, hL₁_ecO v hvp hvA, hLM_ec v] at h2
      have hC1_sub : C₁ ⊆ Ep := hCunion ▸ Finset.subset_union_left
      have hC2_sub : C₂ ⊆ Ep := hCunion ▸ Finset.subset_union_right
      have hEp_sdiff_C1 : Ep \ C₁ = C₂ := by
        rw [← hCunion, Finset.union_sdiff_cancel_left hCdisj]
      have hEp_sdiff_C2 : Ep \ C₂ = C₁ := by
        rw [← hCunion, Finset.union_sdiff_cancel_right hCdisj]
      -- Finish by checking parity of `Ep.card`!
      by_cases hEv : Even Ep.card
      · have hp_odd_H : Odd (H.degree p) := by
          rcases hp_odd with ⟨r, hr⟩; rcases hEv with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
        have he1p : endCount LM₁ p = 1 := by rw [hLM1_ec p, hcl₁'.2.1 p hp_odd_H]
        have he2p : endCount LM₂ p = 1 := by rw [hLM2_ec p, hcl₂'.2.1 p hp_odd_H]
        obtain ⟨LG₁, hclG₁, hsup₁⟩ := lift_side L₁' hcl₁' LM₁ rfl C₁ hC1_sub (hexec₁ C₁ hC1_sub hC1f1)
          (by rw [hEp_sdiff_C1, he1p, hCc1, hCc2]; rcases hEv with ⟨s, hs⟩; omega)
        obtain ⟨LG₂, hclG₂, hsup₂⟩ := lift_side L₂' hcl₂' LM₂ rfl C₂ hC2_sub (hexec₂ C₂ hC2_sub hC2f2)
          (by rw [hEp_sdiff_C2, he2p, hCc1, hCc2]; rcases hEv with ⟨s, hs⟩; omega)
        refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have hv_ev := (mem_evenSupport.mp hv1).1
        rcases hsup₁ v hv_ev hv1 with hvC2 | ⟨hvnot, hvH1⟩ <;>
          rcases hsup₂ v hv_ev hv2 with hvC1 | ⟨hvnot2, hvH2⟩
        · rw [hEp_sdiff_C1] at hvC2; rw [hEp_sdiff_C2] at hvC1
          exact Finset.disjoint_left.mp hCdisj hvC1 hvC2
        · exact hvnot2 (Finset.sdiff_subset hvC2)
        · exact hvnot (Finset.sdiff_subset hvC1)
        · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2
      · have hOdd : Odd Ep.card := Nat.not_even_iff_odd.mp hEv
        have hp_ev_H : Even (H.degree p) := by
          rcases hp_odd with ⟨r, hr⟩; rcases hOdd with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
        have hcases1 := hcl₁'.2.2 p hp_ev_H
        have hcases2 := hcl₂'.2.2 p hp_ev_H
        rcases hcases1 with he1p0 | he1p2 <;> rcases hcases2 with he2p0 | he2p2
        · -- `(0, 0)`: `A₁ = C₁` (`m+1`), `A₂ = insert x₀ C₂` (`m+1`) via 3-line pigeonhole!
          have hlt_C : C₂.card < C₁.card := by rcases hOdd with ⟨s, hs⟩; omega
          obtain ⟨x₀, hx₀C1, hx₀_notC2, hinjA2⟩ := exists_insert_injOn_of_card_gt hlt_C hC1f2 hC2f2
          let A₂ : Finset V := insert x₀ C₂
          have hA2_sub : A₂ ⊆ Ep := Finset.insert_subset (hC1_sub hx₀C1) hC2_sub
          have hA2_card : A₂.card = C₂.card + 1 := Finset.card_insert_of_notMem hx₀_notC2
          have hD2_card : (Ep \ A₂).card = C₂.card := by
            have := Finset.card_sdiff_add_card_eq_card hA2_sub; rcases hOdd with ⟨s, hs⟩; omega
          have hD2_sub_C1 : Ep \ A₂ ⊆ C₁ := by
            intro x hx
            have hxEp := (Finset.mem_sdiff.mp hx).1
            have hxnotA2 := (Finset.mem_sdiff.mp hx).2
            rw [← hCunion, Finset.mem_union] at hxEp
            exact hxEp.resolve_right (fun hxC2 => hxnotA2 (Finset.mem_insert_of_mem hxC2))
          obtain ⟨LG₁, hclG₁, hsup₁⟩ := lift_side L₁' hcl₁' LM₁ rfl C₁ hC1_sub (hexec₁ C₁ hC1_sub hC1f1)
            (by rw [hEp_sdiff_C1, hLM1_ec p, he1p0, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
          obtain ⟨LG₂, hclG₂, hsup₂⟩ := lift_side L₂' hcl₂' LM₂ rfl A₂ hA2_sub (hexec₂ A₂ hA2_sub hinjA2)
            (by rw [hLM2_ec p, he2p0, hA2_card, hD2_card]; omega)
          refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have hv_ev := (mem_evenSupport.mp hv1).1
          rcases hsup₁ v hv_ev hv1 with hvC2 | ⟨hvnot, hvH1⟩ <;>
            rcases hsup₂ v hv_ev hv2 with hvD2 | ⟨hvnot2, hvH2⟩
          · rw [hEp_sdiff_C1] at hvC2
            exact Finset.disjoint_left.mp hCdisj (hD2_sub_C1 hvD2) hvC2
          · exact hvnot2 (Finset.sdiff_subset hvC2)
          · exact hvnot (Finset.sdiff_subset hvD2)
          · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2
        · -- `(0, 2)`: `A₁ = C₁` (`m+1`, `D₁ = C₂`), `A₂ = C₂` (`m`, `D₂ = C₁`)!
          obtain ⟨LG₁, hclG₁, hsup₁⟩ := lift_side L₁' hcl₁' LM₁ rfl C₁ hC1_sub (hexec₁ C₁ hC1_sub hC1f1)
            (by rw [hEp_sdiff_C1, hLM1_ec p, he1p0, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
          obtain ⟨LG₂, hclG₂, hsup₂⟩ := lift_side L₂' hcl₂' LM₂ rfl C₂ hC2_sub (hexec₂ C₂ hC2_sub hC2f2)
            (by rw [hEp_sdiff_C2, hLM2_ec p, he2p2, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
          refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have hv_ev := (mem_evenSupport.mp hv1).1
          rcases hsup₁ v hv_ev hv1 with hvC2 | ⟨hvnot, hvH1⟩ <;>
            rcases hsup₂ v hv_ev hv2 with hvC1 | ⟨hvnot2, hvH2⟩
          · rw [hEp_sdiff_C1] at hvC2; rw [hEp_sdiff_C2] at hvC1
            exact Finset.disjoint_left.mp hCdisj hvC1 hvC2
          · exact hvnot2 (Finset.sdiff_subset hvC2)
          · exact hvnot (Finset.sdiff_subset hvC1)
          · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2
        · -- `(2, 0)`: `A₁ = C₂` (`m`, `D₁ = C₁`), `A₂ = C₁` (`m+1`, `D₂ = C₂`)!
          obtain ⟨LG₁, hclG₁, hsup₁⟩ := lift_side L₁' hcl₁' LM₁ rfl C₂ hC2_sub (hexec₁ C₂ hC2_sub hC2f1)
            (by rw [hEp_sdiff_C2, hLM1_ec p, he1p2, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
          obtain ⟨LG₂, hclG₂, hsup₂⟩ := lift_side L₂' hcl₂' LM₂ rfl C₁ hC1_sub (hexec₂ C₁ hC1_sub hC1f2)
            (by rw [hEp_sdiff_C1, hLM2_ec p, he2p0, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
          refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have hv_ev := (mem_evenSupport.mp hv1).1
          rcases hsup₁ v hv_ev hv1 with hvC1 | ⟨hvnot, hvH1⟩ <;>
            rcases hsup₂ v hv_ev hv2 with hvC2 | ⟨hvnot2, hvH2⟩
          · rw [hEp_sdiff_C2] at hvC1; rw [hEp_sdiff_C1] at hvC2
            exact Finset.disjoint_left.mp hCdisj hvC1 hvC2
          · exact hvnot2 (Finset.sdiff_subset hvC1)
          · exact hvnot (Finset.sdiff_subset hvC2)
          · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2
        · -- `(2, 2)`: IMPOSSIBLE by `Disjoint (evenSupport H L₁') (evenSupport H L₂')`!
          exfalso
          exact Finset.disjoint_left.mp hdisj'
            (mem_evenSupport.mpr ⟨hp_ev_H, he1p2⟩) (mem_evenSupport.mpr ⟨hp_ev_H, he2p2⟩)

/- ### 4. Penultimate Leaf-Star Lemma & Full `IsEvenForest G → HasCleanPair G` Theorem -/

/-- Every nonempty finite forest `F` has a vertex `a` with a nonempty set `B` of leaf neighbors
and AT MOST ONE non-leaf neighbor `p_opt`! -/
private lemma exists_leaf_star_of_isAcyclic_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hacyc : F.IsAcyclic) (hne : F.edgeSet.Nonempty) :
    ∃ (a : V) (B : Finset V) (p_opt : Option V),
      B.Nonempty ∧
      (∀ w ∈ B, F.Adj a w ∧ ∀ z : V, F.Adj w z → z = a) ∧
      (∀ p, p_opt = some p → F.Adj a p ∧ p ∉ B) ∧
      (∀ w : V, F.Adj a w → w ∈ B ∨ p_opt = some w) := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ (u v : V) (p : F.Walk u v), p.IsPath ∧ p.length = k}
  have hS_ne : S.Nonempty := by
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    exact ⟨1, x, y, Walk.cons he .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [he.ne]), rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨u, v, p, hp, rfl⟩
    have hlen : p.support.length = p.length + 1 := p.length_support
    have hcard : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
    omega
  have hkmax_mem : sSup S ∈ S := Nat.sSup_mem hS_ne hS_bdd
  have hkmax_ge1 : 1 ≤ sSup S := by
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    exact le_csSup hS_bdd ⟨x, y, Walk.cons he .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [he.ne]), rfl⟩
  rcases hkmax_mem with ⟨u, b, q, hq_path, hq_len⟩
  -- Decompose `q.reverse : b ⇝ u` as `cons hba q₁` where `a` is the penultimate vertex!
  cases hrev : q.reverse with
  | nil =>
    have : q.length = 0 := by rw [← Walk.length_reverse, hrev]; rfl
    omega
  | @cons _ a _ hba q₁ =>
    have hqrev_path : (Walk.cons hba q₁).IsPath := hrev ▸ hq_path.reverse
    have hq₁_path : q₁.IsPath := hqrev_path.of_cons
    have hb_not_q1 : b ∉ q₁.support := by
      have hnd := hqrev_path.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hq₁_len : q₁.length + 1 = sSup S := by
      have h1 : (Walk.cons hba q₁).length = q.length := by rw [← hrev, Walk.length_reverse]
      simp only [Walk.length_cons] at h1; omega
    -- `b` is a leaf of `F`!
    have hb_leaf : ∀ z : V, F.Adj b z → z = a := by
      intro z hbz
      by_contra hza
      by_cases hz_in : z ∈ q₁.support
      · let r := q₁.takeUntil z hz_in
        have hr_path : r.IsPath := hq₁_path.takeUntil hz_in
        have hr_edges : s(b, z) ∉ (Walk.cons hba r).edges := by
          simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff, not_or]
          refine ⟨⟨fun ⟨_, h⟩ => hza h.symm, fun ⟨h, _⟩ => hba.ne h⟩, ?_⟩
          intro hm
          have hb_r : b ∈ r.support := Walk.fst_mem_support_of_mem_edges r hm
          exact hb_not_q1 (Walk.support_takeUntil_subset q₁ hz_in hb_r)
        have hcyc : (Walk.cons hbz.symm (Walk.cons hba r)).IsCycle := by
          rw [Walk.cons_isCycle_iff]
          exact ⟨Walk.IsPath.cons hr_path (fun hm => hb_not_q1 (Walk.support_takeUntil_subset q₁ hz_in hm)),
            by simpa [Sym2.eq_swap] using hr_edges⟩
        exact hacyc _ hcyc
      · have hzb : z ≠ b := hbz.ne.symm
        have hz_not_rev : z ∉ (Walk.cons hba q₁).support := by
          rw [Walk.support_cons, List.mem_cons]; push Not; exact ⟨hzb, hz_in⟩
        let p_ext := Walk.cons hbz.symm (Walk.cons hba q₁)
        have hp_ext : p_ext.IsPath := Walk.IsPath.cons hqrev_path hz_not_rev
        have hle := le_csSup hS_bdd ⟨z, u, p_ext, hp_ext, rfl⟩
        simp only [p_ext, Walk.length_cons] at hle; omega
    let B : Finset V := (F.neighborFinset a).filter (fun w => ∀ z : V, F.Adj w z → z = a)
    have hb_B : b ∈ B := Finset.mem_filter.mpr ⟨(mem_neighborFinset F a b).mpr hba.symm, hb_leaf⟩
    have hB_spec : ∀ w ∈ B, F.Adj a w ∧ ∀ z : V, F.Adj w z → z = a := fun w hw =>
      ⟨(mem_neighborFinset F a w).mp (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
    -- Inspect `q₁`: if `q₁ = nil` (`p_opt = none`), else `q₁ = cons hap q₂`!
    cases hq₁_eq : q₁ with
    | nil =>
      refine ⟨a, B, none, ⟨b, hb_B⟩, hB_spec, fun _ h => by cases h, ?_⟩
      intro w haw
      left
      refine Finset.mem_filter.mpr ⟨(mem_neighborFinset F a w).mpr haw, ?_⟩
      intro z hwz
      by_contra hza
      -- `sSup S = 1`, yet `a - w - z` is a path of length 2!
      have hne_z : z ≠ w := hwz.ne.symm
      have hp2 : (Walk.cons haw (Walk.cons hwz .nil)).IsPath := by
        refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hne_z.symm])) ?_
        simp [haw.ne, hza.symm]
      have hle := le_csSup hS_bdd ⟨a, z, Walk.cons haw (Walk.cons hwz .nil), hp2, rfl⟩
      simp only [Walk.length_cons, Walk.length_nil] at hle
      rw [hq₁_eq, Walk.length_nil] at hq₁_len
      omega
    | @cons _ p _ hap q₂ =>
      have hq₁_p' : (Walk.cons hap q₂).IsPath := hq₁_eq ▸ hq₁_path
      have ha_not_q2 : a ∉ q₂.support := by
        have hnd := hq₁_p'.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
      have hall_or_p : ∀ w : V, F.Adj a w → w ∈ B ∨ w = p := by
        intro w haw
        by_cases hwB : w ∈ B
        · exact Or.inl hwB
        · right
          by_contra hwp
          -- Since `w ∉ B` and `F.Adj a w`, `∃ z ≠ a, F.Adj w z`!
          have hex_z : ∃ z : V, F.Adj w z ∧ z ≠ a := by
            by_contra hno; push Not at hno
            exact hwB (Finset.mem_filter.mpr ⟨(mem_neighborFinset F a w).mpr haw, hno⟩)
          rcases hex_z with ⟨z, hwz, hza⟩
          by_cases hw_q1 : w ∈ (Walk.cons hap q₂).support
          · rw [Walk.support_cons, List.mem_cons] at hw_q1
            have hw_q2 : w ∈ q₂.support := hw_q1.resolve_left haw.ne.symm
            let r := q₂.takeUntil w hw_q2
            have hr_path : r.IsPath := hq₁_p'.of_cons.takeUntil hw_q2
            have ha_not_r : a ∉ r.support := fun hm => ha_not_q2 (Walk.support_takeUntil_subset q₂ hw_q2 hm)
            have hw_not_eq_p : w ≠ p := hwp
            have hnot_edge : s(w, a) ∉ (Walk.cons hap r).edges := by
              simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff, not_or]
              refine ⟨⟨fun ⟨h, _⟩ => haw.ne h.symm, fun ⟨h, _⟩ => hw_not_eq_p h⟩, ?_⟩
              intro hm
              have ha_r : a ∈ r.support := Walk.snd_mem_support_of_mem_edges r hm
              exact ha_not_r ha_r
            exact hacyc _ ((Walk.cons_isCycle_iff (Walk.cons hap r) haw.symm).mpr
              ⟨Walk.IsPath.cons hr_path ha_not_r, hnot_edge⟩)
          · -- `w ∉ q₁.support`: check `z ∈ q₁.support`!
            by_cases hz_q1 : z ∈ (Walk.cons hap q₂).support
            · let r := (Walk.cons hap q₂).takeUntil z hz_q1
              have hr_path : r.IsPath := hq₁_p'.takeUntil hz_q1
              have hw_not_r : w ∉ r.support := fun hm =>
                hw_q1 (Walk.support_takeUntil_subset (Walk.cons hap q₂) hz_q1 hm)
              have hnot_edge : s(z, w) ∉ (Walk.cons haw.symm r).edges := by
                simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff, not_or]
                refine ⟨⟨fun ⟨h, _⟩ => hwz.ne h.symm, fun ⟨h, _⟩ => hza h⟩, ?_⟩
                intro hm
                have hw_r : w ∈ r.support := Walk.snd_mem_support_of_mem_edges r hm
                exact hw_not_r hw_r
              exact hacyc _ ((Walk.cons_isCycle_iff (Walk.cons haw.symm r) hwz.symm).mpr
                ⟨Walk.IsPath.cons hr_path hw_not_r, hnot_edge⟩)
            · -- `z ∉ q₁.support` and `w ∉ q₁.support`: path `z - w - a - p - ... - u` has length `q₁.length + 2 = sSup S + 1`!
              let p_ext := Walk.cons hwz.symm (Walk.cons haw.symm (Walk.cons hap q₂))
              have hp_ext : p_ext.IsPath := by
                refine Walk.IsPath.cons (Walk.IsPath.cons hq₁_p' hw_q1) ?_
                rw [Walk.support_cons, List.mem_cons]; push Not; exact ⟨hwz.ne.symm, hz_q1⟩
              have hle := le_csSup hS_bdd ⟨z, u, p_ext, hp_ext, rfl⟩
              have hlen_ext : p_ext.length = q₁.length + 2 := by
                simp [p_ext, hq₁_eq]
              omega
      by_cases hpB : p ∈ B
      · refine ⟨a, B, none, ⟨b, hb_B⟩, hB_spec, fun _ h => by cases h, ?_⟩
        intro w haw
        left
        rcases hall_or_p w haw with hwB | rfl
        · exact hwB
        · exact hpB
      · refine ⟨a, B, some p, ⟨b, hb_B⟩, hB_spec, fun p' hp' => by
          rw [← Option.some.inj hp']; exact ⟨hap, hpB⟩, ?_⟩
        intro w haw
        rcases hall_or_p w haw with hwB | rfl
        · exact Or.inl hwB
        · exact Or.inr rfl

/-- **THEOREM (`hasCleanPair_of_evenForest` — Full Clean-Pair Pyber Across ALL `Δ`!):**
For EVERY finite simple graph `G : SimpleGraph V` (connected or disconnected, ARBITRARY maximum
degree `Δ` — covers BOTH `H1` and `H2`!) whose even-degree vertices induce a forest
(`IsEvenForest G`), `HasCleanPair G` holds unconditionally! -/
theorem hasCleanPair_of_evenForest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfor : IsEvenForest G) : HasCleanPair G := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → IsEvenForest G → HasCleanPair G from
    this G.edgeFinset.card G rfl hfor
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hfor
    by_cases hne : (evenSubgraph G).edgeSet.Nonempty
    swap
    · have hind : IsEvenIndepSet G := by
        intro u v huv hu_ev
        rw [← Nat.not_even_iff_odd]
        intro hv_ev
        exact hne ⟨s(u, v), ⟨huv, hu_ev, hv_ev⟩⟩
      exact hasCleanPair_of_evenIndepSet G hind
    obtain ⟨a, B, p_opt, hBne, hB_spec, hp_spec, hall_nbrs⟩ :=
      exists_leaf_star_of_isAcyclic_nonempty (evenSubgraph G) hfor hne
    rcases hBne with ⟨b₀, hb₀B⟩
    have ha_ev : Even (G.degree a) := (hB_spec b₀ hb₀B).1.2.1
    have hB_adj : ∀ w ∈ B, G.Adj a w := fun w hw => (hB_spec w hw).1.1
    have hB_ev : ∀ w ∈ B, Even (G.degree w) := fun w hw => (hB_spec w hw).1.2.2
    have hB_nb_odd : ∀ w ∈ B, ∀ u : V, u ≠ a → G.Adj w u → Odd (G.degree u) := by
      intro w hw u hua hwu
      rw [← Nat.not_even_iff_odd]
      intro hu_ev
      exact hua ((hB_spec w hw).2 u ⟨hwu, hB_ev w hw, hu_ev⟩)
    let S : Set (Sym2 V) := {e | ∃ w ∈ B, e = s(a, w)}
    let G' := delEdges G S
    have hG'_le : G' ≤ G := delEdges_le G S
    obtain ⟨hdeg_a, hdeg_B, hdeg_other⟩ := degree_delStar G a B hB_adj
    have hG'_lt : G'.edgeFinset.card < m := by
      rw [← hm]
      exact card_edgeFinset_delEdges_lt G S (e := s(a, b₀)) (hB_adj b₀ hb₀B) ⟨b₀, hb₀B, rfl⟩
    have hG'_odd_B : ∀ w ∈ B, Odd (G'.degree w) := by
      intro w hw
      have hpos := deg_pos_of_adj (hB_adj w hw).symm
      have hd := hdeg_B w hw
      rcases hB_ev w hw with ⟨r, hr⟩
      exact ⟨r - 1, by omega⟩
    have hsub_E : evenSubgraph G' ≤ evenSubgraph G := by
      intro u v ⟨huv', hu', hv'⟩
      have hu_notB : u ∉ B := fun hu => (Nat.not_even_iff_odd.mpr (hG'_odd_B u hu)) hu'
      have hv_notB : v ∉ B := fun hv => (Nat.not_even_iff_odd.mpr (hG'_odd_B v hv)) hv'
      have hu_G : Even (G.degree u) := by
        by_cases hua : u = a
        · exact hua ▸ ha_ev
        · rwa [← hdeg_other u hua hu_notB]
      have hv_G : Even (G.degree v) := by
        by_cases hva : v = a
        · exact hva ▸ ha_ev
        · rwa [← hdeg_other v hva hv_notB]
      exact ⟨huv'.1, hu_G, hv_G⟩
    have hG'_for : IsEvenForest G' := fun v c hc =>
      hfor (c.map (homLe hsub_E)) (hc.map (homLe_injective hsub_E))
    -- IH on `G'` gives clean pair `(L₁₀, L₂₀)`!
    obtain ⟨L₁₀, L₂₀, hcl₁₀, hcl₂₀, hdisj₀⟩ := ih G'.edgeFinset.card hG'_lt G' rfl hG'_for
    -- Ensure `p` (if `p_opt = some p`) has `endCount = 2` in `L₁'` while keeping `S₁' ∩ S₂' = ∅`!
    have hex_aligned : ∃ L₁' L₂' : List (PathPiece G'),
        IsCleanDecomp G' L₁' ∧ IsCleanDecomp G' L₂' ∧
        Disjoint (evenSupport G' L₁') (evenSupport G' L₂') ∧
        (∀ p, p_opt = some p → 1 ≤ endCount L₁' p) := by
      rcases Option.eq_none_or_eq_some p_opt with hp0 | ⟨p, hp⟩
      · exact ⟨L₁₀, L₂₀, hcl₁₀, hcl₂₀, hdisj₀, fun _ h => by rw [hp0] at h; cases h⟩
      · obtain ⟨hapE, hp_notB⟩ := hp_spec p hp
        have hp_ne_a : p ≠ a := hapE.1.ne.symm
        have hp_ev_G' : Even (G'.degree p) := by rw [hdeg_other p hp_ne_a hp_notB]; exact hapE.2.2
        have hp_adj_a : G'.Adj p a := ⟨hapE.1.symm, by
          rintro ⟨w, hwB, heq⟩
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨hpa, _⟩ | ⟨_, hpw⟩
          · exact hp_ne_a hpa
          · exact hp_notB (hpw ▸ hwB)⟩
        rcases hcl₁₀.2.2 p hp_ev_G' with he1_0 | he1_2
        · -- `p ∉ evenSupport G' L₁₀`! Check `L₂₀`:
          rcases hcl₂₀.2.2 p hp_ev_G' with he2_0 | he2_2
          · obtain ⟨L₂s, hdec₂s, hp₂s, ho₂s⟩ := exists_split_at_internal hcl₂₀.1 hp_adj_a he2_0
            have hcl₂s : IsCleanDecomp G' L₂s := by
              refine ⟨hdec₂s, ?_, ?_⟩
              · intro v hv_odd
                have hvp : v ≠ p := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hp_ev_G')
                rw [ho₂s v hvp]; exact hcl₂₀.2.1 v hv_odd
              · intro v hv_ev
                by_cases hvp : v = p
                · subst hvp; exact Or.inr hp₂s
                · rw [ho₂s v hvp]; exact hcl₂₀.2.2 v hv_ev
            refine ⟨L₂s, L₁₀, hcl₂s, hcl₁₀, ?_, fun p' hp' => by
              rw [← Option.some.inj (hp.symm.trans hp')]; omega⟩
            rw [Finset.disjoint_left]
            intro v hv2 hv1
            by_cases hvp : v = p
            · subst hvp
              have h1 := (mem_evenSupport.mp hv1).2; omega
            · have hv2' : v ∈ evenSupport G' L₂₀ := by
                rw [mem_evenSupport] at hv2 ⊢
                exact ⟨hv2.1, by rwa [ho₂s v hvp] at hv2.2⟩
              exact Finset.disjoint_left.mp hdisj₀ hv1 hv2'
          · exact ⟨L₂₀, L₁₀, hcl₂₀, hcl₁₀, hdisj₀.symm, fun p' hp' => by
              rw [← Option.some.inj (hp.symm.trans hp')]; omega⟩
        · exact ⟨L₁₀, L₂₀, hcl₁₀, hcl₂₀, hdisj₀, fun p' hp' => by
            rw [← Option.some.inj (hp.symm.trans hp')]; omega⟩
    obtain ⟨L₁', L₂', hcl₁', hcl₂', hdisj', hp_pos₁⟩ := hex_aligned
    -- Map `G' → G`
    have mapG' : ∀ (LG' : List (PathPiece G')), IsCleanDecomp G' LG' →
        let LM := LG'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
        PairwiseEdgeDisj LM ∧ edgeUnion LM = G'.edgeSet ∧
        (∀ v : V, endCount LM v = endCount LG' v) ∧
        (∀ w ∈ B, s(a, w) ∉ edgeUnion LM) ∧
        (∀ v : V, G.Adj a v → (∀ p, p_opt = some p → v ≠ p) → 1 ≤ endCount LM v) := by
      intro LG' hcl'
      refine ⟨hcl'.1.1.map _ _, ?_,
        fun v => endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) LG' v, ?_, ?_⟩
      · rw [edgeUnion_map, hcl'.1.2]
        ext e; simp only [Set.mem_image]
        constructor
        · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
        · intro he; induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, by simp [homLe]⟩
      · intro w hw hm
        rw [edgeUnion_map, hcl'.1.2] at hm
        rcases Set.mem_image.mp hm with ⟨e', he', heq⟩
        have he_eq : e' = s(a, w) := by
          induction e' using Sym2.ind with | _ x y => simpa [homLe] using heq
        rw [he_eq] at he'
        exact he'.2 ⟨w, hw, rfl⟩
      · intro v hav hvp_ne
        rw [endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) LG' v]
        by_cases hvB : v ∈ B
        · rw [hcl'.2.1 v (hG'_odd_B v hvB)]
        · have hv_odd_G : Odd (G.degree v) := by
            rw [← Nat.not_even_iff_odd]; intro hv_ev
            rcases hall_nbrs v ⟨hav, ha_ev, hv_ev⟩ with hvB' | hvp
            · exact hvB hvB'
            · exact hvp_ne v hvp rfl
          have hv_odd_G' : Odd (G'.degree v) := by rwa [hdeg_other v hav.ne.symm hvB]
          rw [hcl'.2.1 v hv_odd_G']
    let LM₁ := L₁'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
    let LM₂ := L₂'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
    obtain ⟨hLM1_disj, hLM1_union, hLM1_ec, hLM1_not, hLM1_nb_other⟩ := mapG' L₁' hcl₁'
    obtain ⟨hLM2_disj, hLM2_union, hLM2_ec, hLM2_not, hLM2_nb⟩ := mapG' L₂' hcl₂'
    have hLM1_nb : ∀ v : V, G.Adj a v → 1 ≤ endCount LM₁ v := by
      intro v hav
      by_cases hvp : p_opt = some v
      · rw [hLM1_ec v]; exact hp_pos₁ v hvp
      · exact hLM1_nb_other v hav (fun p hp heq => hvp (heq ▸ hp))
    have hp_notB : ∀ p, p_opt = some p → p ∉ B := fun p hp => (hp_spec p hp).2
    obtain ⟨Bg₁, sidx₁, _, hBg1_eq, _, hfib₁, hexec₁⟩ :=
      phase1_extract_sidx LM₁ hLM1_disj a B hB_adj hLM1_not none (fun _ h => by cases h)
        (fun v hav _ => hLM1_nb v hav)
    obtain ⟨Bg₂, sidx₂, hBg2_sub, hBg2_none, hBg2_some, hfib₂, hexec₂⟩ :=
      phase1_extract_sidx LM₂ hLM2_disj a B hB_adj hLM2_not p_opt hp_notB hLM2_nb
    have hBg1 : Bg₁ = B := hBg1_eq rfl
    subst hBg1
    -- Wrap `sidx₂` as `f₂ : V → Option ℕ` mapping `B \ Bg₂` (size ≤ 1!) to `none`!
    let f₂ : V → Option ℕ := fun b => if b ∈ Bg₂ then some (sidx₂ b) else none
    have hcard_bad : (B \ Bg₂).card ≤ 1 := by
      rcases Option.eq_none_or_eq_some p_opt with hp0 | ⟨p, hp⟩
      · rw [hBg2_none hp0]; simp
      · exact hBg2_some p hp
    have hf₂_fib : ∀ y : Option ℕ, (B.filter (fun b => f₂ b = y)).card ≤ 2 := by
      intro y
      cases y with
      | none =>
        have hsub : B.filter (fun b => f₂ b = none) ⊆ B \ Bg₂ := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbB, hfn⟩
          refine Finset.mem_sdiff.mpr ⟨hbB, ?_⟩
          intro hbBg; dsimp only [f₂] at hfn; rw [if_pos hbBg] at hfn; cases hfn
        exact le_trans (Finset.card_le_card hsub) (by omega)
      | some i =>
        have hsub : B.filter (fun b => f₂ b = some i) ⊆ Bg₂.filter (fun b => sidx₂ b = i) := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨_, hfs⟩
          dsimp only [f₂] at hfs
          split_ifs at hfs with hbBg
          · exact Finset.mem_filter.mpr ⟨hbBg, Option.some.inj hfs⟩
          · cases hfs
        exact le_trans (Finset.card_le_card hsub) (hfib₂ i)
    let b_bad_opt : Option V :=
      if h : (B \ Bg₂).Nonempty then some (Classical.choose h) else none
    have hb_bad_spec : ∀ b₀, b_bad_opt = some b₀ → b₀ ∈ B ∧ ∀ x ∈ B, f₂ x = f₂ b₀ → x = b₀ := by
      intro b₀ hb₀
      dsimp only [b_bad_opt] at hb₀
      split_ifs at hb₀ with hne_bad
      · have heq := Option.some.inj hb₀
        subst heq
        have hmem := Classical.choose_spec hne_bad
        have hbB := (Finset.mem_sdiff.mp hmem).1
        have hbnot := (Finset.mem_sdiff.mp hmem).2
        refine ⟨hbB, ?_⟩
        intro x hxB hfx
        have hfb0 : f₂ (Classical.choose hne_bad) = none := by simp [f₂, hbnot]
        rw [hfb0] at hfx
        have hxnot : x ∉ Bg₂ := by
          intro hxBg; simp [f₂, hxBg] at hfx
        have hx_bad : x ∈ B \ Bg₂ := Finset.mem_sdiff.mpr ⟨hxB, hxnot⟩
        exact Finset.card_le_one.mp hcard_bad hx_bad hmem
      · cases hb₀
    obtain ⟨C₁, C₂, hCdisj, hCunion, hCc1, hCc2, hC1f1, _, _, hC2f2, hC1_bad⟩ :=
      balanced_two_fiber_partition B sidx₁ hfib₁ f₂ hf₂_fib b_bad_opt hb_bad_spec
    have hC1_sub : C₁ ⊆ B := hCunion ▸ Finset.subset_union_left
    have hC2_sub : C₂ ⊆ B := hCunion ▸ Finset.subset_union_right
    have hC2_good : C₂ ⊆ Bg₂ := by
      intro x hxC2
      by_contra hxnot
      have hne_bad : (B \ Bg₂).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨hC2_sub hxC2, hxnot⟩⟩
      let b₀ := Classical.choose hne_bad
      have hb₀_mem : b₀ ∈ B \ Bg₂ := Classical.choose_spec hne_bad
      have hx_eq : x = b₀ := Finset.card_le_one.mp hcard_bad
        (Finset.mem_sdiff.mpr ⟨hC2_sub hxC2, hxnot⟩) hb₀_mem
      have hb₀_C1 : b₀ ∈ C₁ := hC1_bad b₀ (by simp [b_bad_opt, hne_bad, b₀])
      exact Finset.disjoint_left.mp hCdisj hb₀_C1 (hx_eq ▸ hxC2)
    have hC2_inj2 : Set.InjOn sidx₂ C₂ := by
      intro x hx y hy hxy
      exact hC2f2 hx hy (by simp [f₂, hC2_good hx, hC2_good hy, hxy])
    have hB_sdiff_C1 : B \ C₁ = C₂ := by
      rw [← hCunion, Finset.union_sdiff_cancel_left hCdisj]
    have hB_sdiff_C2 : B \ C₂ = C₁ := by
      rw [← hCunion, Finset.union_sdiff_cancel_right hCdisj]
    -- Lift helper for forest star `B` around `a` with target `endCount L_G a = c₀` (`c₀ ∈ {0, 2}`)!
    have lift_star : ∀ (LG' : List (PathPiece G')) (hcl' : IsCleanDecomp G' LG')
        (LM : List (PathPiece G)),
        LM = LG'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le)) →
        ∀ (A : Finset V) (c₀ : ℕ), A ⊆ B → (c₀ = 0 ∨ c₀ = 2) →
        (∃ L₁ : List (PathPiece G),
          L₁.length = LM.length ∧ PairwiseEdgeDisj L₁ ∧
          edgeUnion L₁ = edgeUnion LM ∪ {e | ∃ w ∈ A, e = s(a, w)} ∧
          endCount L₁ a = endCount LM a + A.card ∧
          (∀ w ∈ A, endCount L₁ w + 1 = endCount LM w) ∧
          (∀ v : V, v ≠ a → v ∉ A → endCount L₁ v = endCount LM v)) →
        endCount LM a + A.card = (B \ A).card + c₀ →
        ∃ L_G : List (PathPiece G),
          IsCleanDecomp G L_G ∧
          endCount L_G a = c₀ ∧
          (∀ v : V, v ≠ a → Even (G.degree v) → v ∈ evenSupport G L_G →
            (v ∈ B \ A) ∨ (v ∉ B ∧ v ∈ evenSupport G' LG')) := by
      intro LG' hcl' LM hLM_eq A c₀ hA_sub hc₀ hP1 hbal
      subst hLM_eq
      obtain ⟨_, hLM_union, hLM_ec, hLM_not, _⟩ := mapG' LG' hcl'
      obtain ⟨L₁, _, hL₁_disj, hL₁_union, hL₁_eca, hL₁_ecA, hL₁_ecO⟩ := hP1
      let D := B \ A
      have hD_not : ∀ w ∈ D, s(a, w) ∉ edgeUnion L₁ := by
        intro w hwD
        have hwB := (Finset.mem_sdiff.mp hwD).1
        have hwA := (Finset.mem_sdiff.mp hwD).2
        rw [hL₁_union]
        rintro (hm | ⟨x, hxA, heq⟩)
        · exact hLM_not w hwB hm
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, hwx⟩ | ⟨hax, _⟩
          · exact hwA (hwx ▸ hxA)
          · exact (hB_adj x (hA_sub hxA)).ne hax
      have hL₁_D : ∀ w ∈ D, endCount L₁ w = 1 := by
        intro w hwD
        have hwB := (Finset.mem_sdiff.mp hwD).1
        have hwA := (Finset.mem_sdiff.mp hwD).2
        rw [hL₁_ecO w (hB_adj w hwB).ne.symm hwA, hLM_ec w]
        exact hcl'.2.1 w (hG'_odd_B w hwB)
      have hL₁_odd : ∀ u : V, u ≠ a → Odd (G.degree u) → endCount L₁ u = 1 := by
        intro u hua hu_odd
        have huB : u ∉ B := fun hu => (Nat.not_even_iff_odd.mpr hu_odd) (hB_ev u hu)
        have huA : u ∉ A := fun hu => huB (hA_sub hu)
        rw [hL₁_ecO u hua huA, hLM_ec u]
        exact hcl'.2.1 u (by rwa [hdeg_other u hua huB])
      obtain ⟨L₂, _, hL₂_disj, hL₂_union, hL₂_eca, hL₂_ecD, hL₂_ecO⟩ :=
        phase2_absorb_deferred_gen G a D c₀
          (fun w hw => hB_adj w (Finset.mem_sdiff.mp hw).1)
          (fun w hw => hB_ev w (Finset.mem_sdiff.mp hw).1)
          (fun w hw => hB_nb_odd w (Finset.mem_sdiff.mp hw).1)
          L₁ hL₁_disj hD_not (by rw [hL₁_eca]; exact hbal) hL₁_D hL₁_odd
      have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
        rw [hL₂_union, hL₁_union, hLM_union]
        ext e; simp only [Set.mem_union, Set.mem_ofPred_eq, G', delEdges_edgeSet, Set.mem_sdiff, S]
        constructor
        · rintro ((⟨heG, _⟩ | ⟨x, hxA, rfl⟩) | ⟨w, hwD, rfl⟩)
          · exact heG
          · exact hB_adj x (hA_sub hxA)
          · exact hB_adj w (Finset.mem_sdiff.mp hwD).1
        · intro heG
          by_cases heS : ∃ w ∈ B, e = s(a, w)
          · rcases heS with ⟨w, hwB, rfl⟩
            by_cases hwA : w ∈ A
            · exact Or.inl (Or.inr ⟨w, hwA, rfl⟩)
            · exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwB, hwA⟩, rfl⟩
          · exact Or.inl (Or.inl ⟨heG, heS⟩)
      refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, hL₂_eca, ?_⟩
      · intro v hv_odd
        have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
        have hvB : v ∉ B := fun hv => (Nat.not_even_iff_odd.mpr hv_odd) (hB_ev v hv)
        have hvD : v ∉ D := fun hv => hvB (Finset.mem_sdiff.mp hv).1
        rw [hL₂_ecO v hva hvD]; exact hL₁_odd v hva hv_odd
      · intro v hv_ev
        by_cases hva : v = a
        · subst hva; rw [hL₂_eca]; exact hc₀
        · by_cases hvB : v ∈ B
          · by_cases hvA : v ∈ A
            · left
              have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
              rw [hL₂_ecO v hva hvD]
              have h1 := hL₁_ecA v hvA
              have h2 : endCount (LG'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))) v = 1 := by
                rw [hLM_ec v]; exact hcl'.2.1 v (hG'_odd_B v hvB)
              omega
            · right; exact hL₂_ecD v (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩)
          · have hvD : v ∉ D := fun hv => hvB (Finset.mem_sdiff.mp hv).1
            have hvA : v ∉ A := fun hv => hvB (hA_sub hv)
            rw [hL₂_ecO v hva hvD, hL₁_ecO v hva hvA, hLM_ec v]
            exact hcl'.2.2 v (by rwa [hdeg_other v hva hvB])
      · intro v hva hv_ev hv_supp
        have h2 := (mem_evenSupport.mp hv_supp).2
        by_cases hvB : v ∈ B
        · by_cases hvA : v ∈ A
          · exfalso
            have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
            rw [hL₂_ecO v hva hvD] at h2
            have h1 := hL₁_ecA v hvA
            have h3 : endCount (LG'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))) v = 1 := by
              rw [hLM_ec v]; exact hcl'.2.1 v (hG'_odd_B v hvB)
            omega
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩)
        · refine Or.inr ⟨hvB, mem_evenSupport.mpr ⟨by rwa [hdeg_other v hva hvB], ?_⟩⟩
          have hvD : v ∉ D := fun hv => hvB (Finset.mem_sdiff.mp hv).1
          have hvA : v ∉ A := fun hv => hvB (hA_sub hv)
          rwa [hL₂_ecO v hva hvD, hL₁_ecO v hva hvA, hLM_ec v] at h2
    -- Split by parity of `B.card`!
    by_cases hEv : Even B.card
    · have ha_ev_G' : Even (G'.degree a) := by
        rcases ha_ev with ⟨r, hr⟩; rcases hEv with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
      have he1a := hcl₁'.2.2 a ha_ev_G'
      have he2a := hcl₂'.2.2 a ha_ev_G'
      obtain ⟨LG₁, hclG₁, heG1a, hsup₁⟩ := lift_star L₁' hcl₁' LM₁ rfl C₁ (endCount L₁' a) hC1_sub he1a
        (hexec₁ C₁ hC1_sub hC1f1)
        (by rw [hB_sdiff_C1, hLM1_ec a, hCc1, hCc2]; rcases hEv with ⟨s, hs⟩; omega)
      obtain ⟨LG₂, hclG₂, heG2a, hsup₂⟩ := lift_star L₂' hcl₂' LM₂ rfl C₂ (endCount L₂' a) hC2_sub he2a
        (hexec₂ C₂ hC2_good hC2_inj2)
        (by rw [hB_sdiff_C2, hLM2_ec a, hCc1, hCc2]; rcases hEv with ⟨s, hs⟩; omega)
      refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      by_cases hva : v = a
      · subst hva
        have h1 := (mem_evenSupport.mp hv1).2
        have h2 := (mem_evenSupport.mp hv2).2
        rw [heG1a] at h1; rw [heG2a] at h2
        exact Finset.disjoint_left.mp hdisj'
          (mem_evenSupport.mpr ⟨ha_ev_G', h1⟩) (mem_evenSupport.mpr ⟨ha_ev_G', h2⟩)
      · have hv_ev := (mem_evenSupport.mp hv1).1
        rcases hsup₁ v hva hv_ev hv1 with hvC2 | ⟨hvnot, hvH1⟩ <;>
          rcases hsup₂ v hva hv_ev hv2 with hvC1 | ⟨hvnot2, hvH2⟩
        · rw [hB_sdiff_C1] at hvC2; rw [hB_sdiff_C2] at hvC1
          exact Finset.disjoint_left.mp hCdisj hvC1 hvC2
        · exact hvnot2 (Finset.sdiff_subset hvC2)
        · exact hvnot (Finset.sdiff_subset hvC1)
        · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2
    · have hOdd : Odd B.card := Nat.not_even_iff_odd.mp hEv
      have ha_odd_G' : Odd (G'.degree a) := by
        rcases ha_ev with ⟨r, hr⟩; rcases hOdd with ⟨s, hs⟩; exact ⟨r - s - 1, by omega⟩
      have he1a : endCount LM₁ a = 1 := by rw [hLM1_ec a, hcl₁'.2.1 a ha_odd_G']
      have he2a : endCount LM₂ a = 1 := by rw [hLM2_ec a, hcl₂'.2.1 a ha_odd_G']
      obtain ⟨LG₁, hclG₁, heG1a, hsup₁⟩ := lift_star L₁' hcl₁' LM₁ rfl C₁ 2 hC1_sub (Or.inr rfl)
        (hexec₁ C₁ hC1_sub hC1f1)
        (by rw [hB_sdiff_C1, he1a, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
      obtain ⟨LG₂, hclG₂, heG2a, hsup₂⟩ := lift_star L₂' hcl₂' LM₂ rfl C₂ 0 hC2_sub (Or.inl rfl)
        (hexec₂ C₂ hC2_good hC2_inj2)
        (by rw [hB_sdiff_C2, he2a, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
      refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      by_cases hva : v = a
      · subst hva
        have h2 := (mem_evenSupport.mp hv2).2; omega
      · have hv_ev := (mem_evenSupport.mp hv1).1
        rcases hsup₁ v hva hv_ev hv1 with hvC2 | ⟨hvnot, hvH1⟩ <;>
          rcases hsup₂ v hva hv_ev hv2 with hvC1 | ⟨hvnot2, hvH2⟩
        · rw [hB_sdiff_C1] at hvC2; rw [hB_sdiff_C2] at hvC1
          exact Finset.disjoint_left.mp hCdisj hvC1 hvC2
        · exact hvnot2 (Finset.sdiff_subset hvC2)
        · exact hvnot (Finset.sdiff_subset hvC1)
        · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2

/-- **Immediate Landmark Corollary (`pTree_of_evenForest` — Full `PTree` for EVERY Pyber Block!):**
Every 2-connected graph `B : SimpleGraph (Fin k)` (`k ≥ 3`, arbitrary `Δ` — both `H1` and `H2`!)
whose even-degree vertices induce a forest (`IsEvenForest B`) satisfies FULL `PTree B`! -/
theorem pTree_of_evenForest {k : ℕ} (hk : 3 ≤ k)
    (B : SimpleGraph (Fin k)) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hfor : IsEvenForest B) : PTree B :=
  hasCleanPair_implies_pTree_of_twoConnected B hk h2c (hasCleanPair_of_evenForest B hfor)

end Erdos583.C5ForestCleanPair
