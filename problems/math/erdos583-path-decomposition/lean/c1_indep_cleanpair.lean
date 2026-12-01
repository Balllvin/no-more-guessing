import C5PyberClean

/-!
# Union-of-Two-Matchings Bipartition & Unconditional `HasCleanPair` / `PTree` for All `IsEvenIndepSet` Graphs (`C1IndepCleanPair`)

Imports `C5PyberClean` (and transitively `C1LocalPivot`, `C5CleanPair`, `C6AllOdd`, `C5BlockReduction`).
Works for **ALL** finite simple graphs of **ARBITRARY maximum degree `Δ`** (both `H1` and `H2`)!

Main exported theorems:
1. `exists_balanced_bipartition_of_two_matchings`: Given ANY finite set `Ep` and ANY two matchings
   `M₁, M₂` on `Ep`, there exists a balanced bipartition `Ep = B₁ ⊔ B₂` (`|B₁| = ⌊t/2⌋`, `|B₂| = ⌈t/2⌉`)
   such that BOTH `B₁` and `B₂` are independent in BOTH `M₁` and `M₂`!
2. `exists_indep_cover_of_two_matchings`: For ANY target sizes `k₁, k₂` with
   `k₁ + k₂ ≥ t`, `k₁ ≤ t - t / 2`, `k₂ ≤ t - t / 2`, there exist `A₁, A₂ ⊆ Ep` with
   `|A₁| = k₁`, `|A₂| = k₂`, `IsIndep M₁ A₁`, `IsIndep M₂ A₂`, and **`A₁ ∪ A₂ = Ep`**!
3. `hasCleanPair_of_isEvenIndepSet`: **100% UNCONDITIONAL** proof that EVERY finite simple graph `G`
   with `IsEvenIndepSet G` (arbitrary `Δ`!) satisfies `HasCleanPair G`!
4. `pTreeStrong_of_isEvenIndepSet`, `pTree_of_isEvenIndepSet`, & `pTree_of_twoConnected_isEvenIndepSet`:
   Immediate corollaries via `C5CleanPair`, closing `PTree` & `PTreeStrong` for ALL `IsEvenIndepSet`
   blocks across ALL `Δ`!
-/

namespace Erdos583.C1IndepCleanPair

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C5CleanPair
open Erdos583.C6AllOdd
open Erdos583.C1LocalPivot
open Erdos583.C3FanDelta4
open Erdos583.C5PyberClean

/- ## 1. Union-of-Two-Matchings Balanced Bipartition & Independent Cover -/

/-- A binary relation `M` is a **matching** on a finite set `Ep` if it is symmetric, irreflexive,
supported on `Ep`, and every vertex has at most one `M`-neighbor. -/
structure IsMatchingOn {V : Type*} (Ep : Finset V) (M : V → V → Prop) : Prop where
  symm : ∀ x y : V, M x y → M y x
  irrefl : ∀ x : V, ¬M x x
  sub : ∀ x y : V, M x y → x ∈ Ep ∧ y ∈ Ep
  deg1 : ∀ x y₁ y₂ : V, M x y₁ → M x y₂ → y₁ = y₂

/-- `A` is an **independent set** for matching `M` if no two elements of `A` are `M`-related. -/
def IsIndep {V : Type*} (M : V → V → Prop) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ¬M x y

private lemma isMatchingOn_restrict {V : Type*} [DecidableEq V] {Ep C : Finset V} {M : V → V → Prop}
    (hM : IsMatchingOn Ep M) (_hclosed : ∀ x ∈ C, ∀ y : V, M x y → y ∈ C) :
    IsMatchingOn (Ep \ C) (fun x y => x ∉ C ∧ y ∉ C ∧ M x y) where
  symm _ _ h := ⟨h.2.1, h.1, hM.symm _ _ h.2.2⟩
  irrefl x h := hM.irrefl x h.2.2
  sub x y h := ⟨Finset.mem_sdiff.mpr ⟨(hM.sub x y h.2.2).1, h.1⟩,
                Finset.mem_sdiff.mpr ⟨(hM.sub x y h.2.2).2, h.2.1⟩⟩
  deg1 x y₁ y₂ h₁ h₂ := hM.deg1 x y₁ y₂ h₁.2.2 h₂.2.2

private lemma isIndep_union_closed {V : Type*} [DecidableEq V] {M : V → V → Prop} {C A B : Finset V}
    (hclosed : ∀ x ∈ C, ∀ y : V, M x y → y ∈ C) (hM_symm : ∀ x y, M x y → M y x)
    (hA_sub : A ⊆ C) (hB_disj : Disjoint B C)
    (hA : IsIndep M A) (hB : IsIndep (fun x y => x ∉ C ∧ y ∉ C ∧ M x y) B) :
    IsIndep M (A ∪ B) := by
  intro x hx y hy hxy
  rcases Finset.mem_union.mp hx with hxA | hxB <;> rcases Finset.mem_union.mp hy with hyA | hyB
  · exact hA x hxA y hyA hxy
  · exact Finset.disjoint_left.mp hB_disj hyB (hclosed x (hA_sub hxA) y hxy)
  · exact Finset.disjoint_left.mp hB_disj hxB (hclosed y (hA_sub hyA) x (hM_symm x y hxy))
  · exact hB x hxB y hyB ⟨Finset.disjoint_left.mp hB_disj hxB, Finset.disjoint_left.mp hB_disj hyB, hxy⟩

/-- **Theorem 1 (`exists_balanced_bipartition_of_two_matchings`):**
For ANY finite set `Ep` and ANY two matchings `M₁, M₂` on `Ep`, there is a balanced bipartition
`Ep = B₁ ⊔ B₂` (`B₁.card = Ep.card / 2`, `B₂.card = Ep.card - Ep.card / 2`) such that BOTH `B₁`
and `B₂` are independent in BOTH `M₁` and `M₂`! -/
theorem exists_balanced_bipartition_of_two_matchings {V : Type*} [DecidableEq V]
    (Ep : Finset V) (M₁ M₂ : V → V → Prop)
    (hM₁ : IsMatchingOn Ep M₁) (hM₂ : IsMatchingOn Ep M₂) :
    ∃ B₁ B₂ : Finset V,
      Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = Ep ∧
      B₁.card = Ep.card / 2 ∧ B₂.card = Ep.card - Ep.card / 2 ∧
      IsIndep M₁ B₁ ∧ IsIndep M₂ B₁ ∧ IsIndep M₁ B₂ ∧ IsIndep M₂ B₂ := by
  classical
  suffices ∀ (n : ℕ) (Ep : Finset V) (M₁ M₂ : V → V → Prop),
      Ep.card = n → IsMatchingOn Ep M₁ → IsMatchingOn Ep M₂ →
      ∃ B₁ B₂ : Finset V,
        Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = Ep ∧
        B₁.card = Ep.card / 2 ∧ B₂.card = Ep.card - Ep.card / 2 ∧
        IsIndep M₁ B₁ ∧ IsIndep M₂ B₁ ∧ IsIndep M₁ B₂ ∧ IsIndep M₂ B₂ from
    this Ep.card Ep M₁ M₂ rfl hM₁ hM₂
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Ep M₁ M₂ hn hM₁ hM₂
    -- Helper: given a nonempty closed component `C ⊆ Ep` with bipartition `C = C₁ ⊔ C₂`
    -- (`|C₁| ≤ |C₂| ≤ |C₁| + 1`, both indep in `M₁, M₂`), combine with IH on `Ep \ C`!
    have combine : ∀ (C C₁ C₂ : Finset V),
        C.Nonempty → C ⊆ Ep →
        (∀ x ∈ C, ∀ y : V, M₁ x y → y ∈ C) →
        (∀ x ∈ C, ∀ y : V, M₂ x y → y ∈ C) →
        Disjoint C₁ C₂ → C₁ ∪ C₂ = C →
        C₁.card ≤ C₂.card → C₂.card ≤ C₁.card + 1 →
        IsIndep M₁ C₁ → IsIndep M₂ C₁ → IsIndep M₁ C₂ → IsIndep M₂ C₂ →
        ∃ B₁ B₂ : Finset V,
          Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = Ep ∧
          B₁.card = Ep.card / 2 ∧ B₂.card = Ep.card - Ep.card / 2 ∧
          IsIndep M₁ B₁ ∧ IsIndep M₂ B₁ ∧ IsIndep M₁ B₂ ∧ IsIndep M₂ B₂ := by
      intro C C₁ C₂ hCne hCsub hcl1 hcl2 hCd hCu hCle1 hCle2 hi11 hi12 hi21 hi22
      let Ep' := Ep \ C
      let M₁' : V → V → Prop := fun x y => x ∉ C ∧ y ∉ C ∧ M₁ x y
      let M₂' : V → V → Prop := fun x y => x ∉ C ∧ y ∉ C ∧ M₂ x y
      have hcard_sum : Ep'.card + C.card = Ep.card := Finset.card_sdiff_add_card_eq_card hCsub
      have hlt : Ep'.card < n := by have := Finset.card_pos.mpr hCne; omega
      obtain ⟨B₁', B₂', hd', hu', hc1', hc2', hi11', hi12', hi21', hi22'⟩ :=
        ih Ep'.card hlt Ep' M₁' M₂' rfl
          (isMatchingOn_restrict hM₁ hcl1) (isMatchingOn_restrict hM₂ hcl2)
      have hC1_sub : C₁ ⊆ C := by rw [← hCu]; exact Finset.subset_union_left
      have hC2_sub : C₂ ⊆ C := by rw [← hCu]; exact Finset.subset_union_right
      have hB1'_disj : Disjoint B₁' C := by
        rw [Finset.disjoint_left]; intro x hx
        have : x ∈ Ep' := by rw [← hu']; exact Finset.mem_union_left _ hx
        exact (Finset.mem_sdiff.mp this).2
      have hB2'_disj : Disjoint B₂' C := by
        rw [Finset.disjoint_left]; intro x hx
        have : x ∈ Ep' := by rw [← hu']; exact Finset.mem_union_right _ hx
        exact (Finset.mem_sdiff.mp this).2
      have hC_card : C₁.card + C₂.card = C.card := by
        rw [← Finset.card_union_of_disjoint hCd, hCu]
      by_cases hbal : B₁'.card = B₂'.card
      · -- Put smaller `C₁` into `B₁`, larger `C₂` into `B₂`!
        refine ⟨C₁ ∪ B₁', C₂ ∪ B₂', ?_, ?_, ?_, ?_,
          isIndep_union_closed hcl1 hM₁.symm hC1_sub hB1'_disj hi11 hi11',
          isIndep_union_closed hcl2 hM₂.symm hC1_sub hB1'_disj hi12 hi12',
          isIndep_union_closed hcl1 hM₁.symm hC2_sub hB2'_disj hi21 hi21',
          isIndep_union_closed hcl2 hM₂.symm hC2_sub hB2'_disj hi22 hi22'⟩
        · rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨hCd, hB2'_disj.symm.mono_left hC1_sub⟩, ⟨hB1'_disj.mono_right hC2_sub, hd'⟩⟩
        · ext x; simp only [Finset.mem_union]
          constructor
          · rintro ((h | h) | (h | h))
            · exact hCsub (hC1_sub h)
            · exact (Finset.mem_sdiff.mp (hu' ▸ Finset.mem_union_left _ h)).1
            · exact hCsub (hC2_sub h)
            · exact (Finset.mem_sdiff.mp (hu' ▸ Finset.mem_union_right _ h)).1
          · intro hx
            by_cases hxC : x ∈ C
            · rw [← hCu, Finset.mem_union] at hxC
              rcases hxC with h | h
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inl h)
            · have hx' : x ∈ B₁' ∪ B₂' := by rw [hu']; exact Finset.mem_sdiff.mpr ⟨hx, hxC⟩
              rcases Finset.mem_union.mp hx' with h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inr h)
        · rw [Finset.card_union_of_disjoint (hB1'_disj.symm.mono_left hC1_sub)]; omega
        · rw [Finset.card_union_of_disjoint (hB2'_disj.symm.mono_left hC2_sub)]; omega
      · -- `B₂'.card = B₁'.card + 1`, so put larger `C₂` into `B₁`, smaller `C₁` into `B₂`!
        refine ⟨C₂ ∪ B₁', C₁ ∪ B₂', ?_, ?_, ?_, ?_,
          isIndep_union_closed hcl1 hM₁.symm hC2_sub hB1'_disj hi21 hi11',
          isIndep_union_closed hcl2 hM₂.symm hC2_sub hB1'_disj hi22 hi12',
          isIndep_union_closed hcl1 hM₁.symm hC1_sub hB2'_disj hi11 hi21',
          isIndep_union_closed hcl2 hM₂.symm hC1_sub hB2'_disj hi12 hi22'⟩
        · rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨hCd.symm, hB2'_disj.symm.mono_left hC2_sub⟩, ⟨hB1'_disj.mono_right hC1_sub, hd'⟩⟩
        · ext x; simp only [Finset.mem_union]
          constructor
          · rintro ((h | h) | (h | h))
            · exact hCsub (hC2_sub h)
            · exact (Finset.mem_sdiff.mp (hu' ▸ Finset.mem_union_left _ h)).1
            · exact hCsub (hC1_sub h)
            · exact (Finset.mem_sdiff.mp (hu' ▸ Finset.mem_union_right _ h)).1
          · intro hx
            by_cases hxC : x ∈ C
            · rw [← hCu, Finset.mem_union] at hxC
              rcases hxC with h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inl (Or.inl h)
            · have hx' : x ∈ B₁' ∪ B₂' := by rw [hu']; exact Finset.mem_sdiff.mpr ⟨hx, hxC⟩
              rcases Finset.mem_union.mp hx' with h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inr h)
        · rw [Finset.card_union_of_disjoint (hB1'_disj.symm.mono_left hC2_sub)]; omega
        · rw [Finset.card_union_of_disjoint (hB2'_disj.symm.mono_left hC1_sub)]; omega
    -- Base case: `Ep = ∅`
    by_cases hEmpty : Ep = ∅
    · subst hEmpty
      exact ⟨∅, ∅, Finset.disjoint_empty_left _, by simp, by simp, by simp,
        by simp [IsIndep], by simp [IsIndep], by simp [IsIndep], by simp [IsIndep]⟩
    -- Case 1: isolated vertex in `M₁ ∪ M₂`
    by_cases hiso : ∃ v ∈ Ep, (∀ y, ¬M₁ v y) ∧ (∀ y, ¬M₂ v y)
    · rcases hiso with ⟨v, hv, h1, h2⟩
      exact combine {v} ∅ {v} ⟨v, Finset.mem_singleton_self v⟩ (Finset.singleton_subset_iff.mpr hv)
        (fun x hx y hxy => absurd hxy (Finset.mem_singleton.mp hx ▸ h1 y))
        (fun x hx y hxy => absurd hxy (Finset.mem_singleton.mp hx ▸ h2 y))
        (Finset.disjoint_empty_left _) (by simp) (by simp) (by simp)
        (by simp [IsIndep]) (by simp [IsIndep])
        (fun x hx y hy hxy => h1 y (Finset.mem_singleton.mp hx ▸ hxy))
        (fun x hx y hy hxy => h2 y (Finset.mem_singleton.mp hx ▸ hxy))
    -- Case 2: parallel edge `M₁ u v ∧ M₂ u v` (2-vertex closed component `{u, v}`!)
    by_cases hpar : ∃ u v : V, M₁ u v ∧ M₂ u v
    · rcases hpar with ⟨u, v, h1uv, h2uv⟩
      have huv : u ≠ v := fun h => hM₁.irrefl u (h ▸ h1uv)
      have hCsub : ({u, v} : Finset V) ⊆ Ep := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (hM₁.sub _ _ h1uv).1
        · rw [Finset.mem_singleton.mp hx]; exact (hM₁.sub _ _ h1uv).2
      have hcl1 : ∀ x ∈ ({u, v} : Finset V), ∀ y : V, M₁ x y → y ∈ ({u, v} : Finset V) := by
        intro x hx y hxy
        rcases Finset.mem_insert.mp hx with hxu | hxv
        · rw [hxu] at hxy; rw [hM₁.deg1 u y v hxy h1uv]; simp
        · rw [Finset.mem_singleton.mp hxv] at hxy
          rw [hM₁.deg1 v y u hxy (hM₁.symm _ _ h1uv)]; simp
      have hcl2 : ∀ x ∈ ({u, v} : Finset V), ∀ y : V, M₂ x y → y ∈ ({u, v} : Finset V) := by
        intro x hx y hxy
        rcases Finset.mem_insert.mp hx with hxu | hxv
        · rw [hxu] at hxy; rw [hM₂.deg1 u y v hxy h2uv]; simp
        · rw [Finset.mem_singleton.mp hxv] at hxy
          rw [hM₂.deg1 v y u hxy (hM₂.symm _ _ h2uv)]; simp
      exact combine {u, v} {u} {v} ⟨u, by simp⟩ hCsub hcl1 hcl2
        (Finset.disjoint_singleton.mpr huv) (by ext x; simp) (by simp) (by simp)
        (fun x hx y hy h => by rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at h; exact hM₁.irrefl u h)
        (fun x hx y hy h => by rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at h; exact hM₂.irrefl u h)
        (fun x hx y hy h => by rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at h; exact hM₁.irrefl v h)
        (fun x hx y hy h => by rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at h; exact hM₂.irrefl v h)
    -- Helper: alternating-path component extractor when some `v₀ ∈ Ep` has an `R₁`-neighbor and NO `R₂`-neighbor!
    have extract_path : ∀ (R₁ R₂ : V → V → Prop),
        IsMatchingOn Ep R₁ → IsMatchingOn Ep R₂ →
        (∀ u v : V, ¬(R₁ u v ∧ R₂ u v)) →
        (∃ v₀ ∈ Ep, (∃ w, R₁ v₀ w) ∧ (∀ y, ¬R₂ v₀ y)) →
        ∃ (C C₁ C₂ : Finset V),
          C.Nonempty ∧ C ⊆ Ep ∧
          (∀ x ∈ C, ∀ y : V, R₁ x y → y ∈ C) ∧
          (∀ x ∈ C, ∀ y : V, R₂ x y → y ∈ C) ∧
          Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = C ∧
          C₁.card ≤ C₂.card ∧ C₂.card ≤ C₁.card + 1 ∧
          IsIndep R₁ C₁ ∧ IsIndep R₂ C₁ ∧ IsIndep R₁ C₂ ∧ IsIndep R₂ C₂ := by
      intro R₁ R₂ hR₁ hR₂ hnopar ⟨v₀, hv₀, hw0, hno2⟩
      -- Define alternating partial sequence `seq : ℕ → Option V` starting at `v₀`:
      -- even step `k -> k+1` takes `R₁`, odd step `k -> k+1` takes `R₂`!
      let step1 : V → Option V := fun x => if h : ∃ y, R₁ x y then some (Classical.choose h) else none
      let step2 : V → Option V := fun x => if h : ∃ y, R₂ x y then some (Classical.choose h) else none
      have hstep1_some : ∀ x y, step1 x = some y ↔ R₁ x y := by
        intro x y; dsimp only [step1]
        split_ifs with h
        · constructor
          · intro heq; rw [← Option.some.inj heq]; exact Classical.choose_spec h
          · intro hxy; exact congrArg some (hR₁.deg1 x _ y (Classical.choose_spec h) hxy)
        · exact ⟨by simp, fun hxy => absurd ⟨y, hxy⟩ h⟩
      have hstep2_some : ∀ x y, step2 x = some y ↔ R₂ x y := by
        intro x y; dsimp only [step2]
        split_ifs with h
        · constructor
          · intro heq; rw [← Option.some.inj heq]; exact Classical.choose_spec h
          · intro hxy; exact congrArg some (hR₂.deg1 x _ y (Classical.choose_spec h) hxy)
        · exact ⟨by simp, fun hxy => absurd ⟨y, hxy⟩ h⟩
      let seq : ℕ → Option V := Nat.rec (some v₀) (fun k acc =>
        acc.bind (if k % 2 = 0 then step1 else step2))
      have hseq_step : ∀ k x y, seq k = some x → seq (k + 1) = some y →
          (k % 2 = 0 → R₁ x y) ∧ (k % 2 = 1 → R₂ x y) := by
        intro k x y hx hy
        change (seq k).bind (if k % 2 = 0 then step1 else step2) = some y at hy
        rw [hx, Option.bind_some] at hy
        constructor
        · intro hev; rw [if_pos hev] at hy; exact (hstep1_some x y).mp hy
        · intro hodd; rw [if_neg (by omega)] at hy; exact (hstep2_some x y).mp hy
      have hseq_prev : ∀ k y, seq (k + 1) = some y → ∃ x, seq k = some x := by
        intro k y hy
        change (seq k).bind _ = some y at hy
        cases h : seq k with
        | none => rw [h] at hy; simp at hy
        | some x => exact ⟨x, rfl⟩
      have hseq_mono : ∀ k₁ k₂ y, k₁ ≤ k₂ → seq k₂ = some y → ∃ x, seq k₁ = some x := by
        intro k₁ k₂ y hle hy
        induction hle generalizing y with
        | refl => exact ⟨y, hy⟩
        | step _ ih =>
          obtain ⟨z, hz⟩ := hseq_prev _ _ hy
          exact ih z hz
      -- Injectivity of `seq` on all `some` values (12-line minimality argument!)
      have hseq_inj : ∀ j i x, i < j → seq i = some x → seq j = some x → False := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ihj =>
          intro i x hij hi hj
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          obtain ⟨pj, hpj⟩ := hseq_prev j' x hj
          by_cases hi0 : i = 0
          · subst hi0
            have hxv0 : x = v₀ := (Option.some.inj hi).symm
            rw [hxv0] at hj
            by_cases hj'par : j' % 2 = 0
            · have hR1 : R₁ pj v₀ := (hseq_step j' pj v₀ hpj hj).1 hj'par
              obtain ⟨w, hw⟩ := hw0
              have hseq1 : seq 1 = some w := by
                change (some v₀).bind (if 0 % 2 = 0 then step1 else step2) = some w
                simpa using (hstep1_some v₀ w).mpr hw
              have hpj_w : pj = w := hR₁.deg1 v₀ pj w (hR₁.symm _ _ hR1) hw
              rw [hpj_w] at hpj
              have hne1 : j' ≠ 1 := by omega
              have hne0 : j' ≠ 0 := by
                intro h0; subst h0
                have : w = v₀ := (Option.some.inj hpj).symm
                exact hR₁.irrefl v₀ (this ▸ hw)
              exact ihj j' (by omega) 1 w (by omega) hseq1 hpj
            · have hR2 : R₂ pj v₀ := (hseq_step j' pj v₀ hpj hj).2 (by omega)
              exact hno2 pj (hR₂.symm _ _ hR2)
          · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            obtain ⟨pi, hpi⟩ := hseq_prev i' x hi
            by_cases hpar : i' % 2 = j' % 2
            · have hpeq : pi = pj := by
                by_cases hev : i' % 2 = 0
                · have h1 := (hseq_step i' pi x hpi hi).1 hev
                  have h2 := (hseq_step j' pj x hpj hj).1 (by omega)
                  exact hR₁.deg1 x pi pj (hR₁.symm _ _ h1) (hR₁.symm _ _ h2)
                · have h1 := (hseq_step i' pi x hpi hi).2 (by omega)
                  have h2 := (hseq_step j' pj x hpj hj).2 (by omega)
                  exact hR₂.deg1 x pi pj (hR₂.symm _ _ h1) (hR₂.symm _ _ h2)
              rw [hpeq] at hpi
              exact ihj j' (by omega) i' pj (by omega) hpi hpj
            · -- Opposite parity: `seq (i'+2)` exists and equals `some pj`!
              have hle : i' + 2 ≤ j' + 1 := by omega
              obtain ⟨ni, hni⟩ := hseq_mono (i' + 2) (j' + 1) x hle hj
              have hnieq : ni = pj := by
                by_cases hev : i' % 2 = 0
                · have h1 : R₂ x ni := (hseq_step (i' + 1) x ni hi hni).2 (by omega)
                  have h2 : R₂ pj x := (hseq_step j' pj x hpj hj).2 (by omega)
                  exact hR₂.deg1 x ni pj h1 (hR₂.symm _ _ h2)
                · have h1 : R₁ x ni := (hseq_step (i' + 1) x ni hi hni).1 (by omega)
                  have h2 : R₁ pj x := (hseq_step j' pj x hpj hj).1 (by omega)
                  exact hR₁.deg1 x ni pj h1 (hR₁.symm _ _ h2)
              rw [hnieq] at hni
              by_cases hlt : i' + 2 < j'
              · exact ihj j' (by omega) (i' + 2) pj hlt hni hpj
              · by_cases heq : i' + 2 = j'
                · omega
                · have hj'eq : j' = i' + 1 := by omega
                  subst hj'eq
                  have hpx : pj = x := Option.some.inj (hpj.symm.trans hi)
                  rw [hpx] at hpj
                  by_cases hev : (i' + 1) % 2 = 0
                  · exact hR₁.irrefl x ((hseq_step (i' + 1) x x hpj hj).1 hev)
                  · exact hR₂.irrefl x ((hseq_step (i' + 1) x x hpj hj).2 (by omega))
      -- Every `some` value of `seq` lies in `Ep`, so `seq` must hit `none`!
      have hseq_mem : ∀ k x, seq k = some x → x ∈ Ep := by
        intro k
        induction k with
        | zero => intro x hx; rw [← Option.some.inj hx]; exact hv₀
        | succ k _ =>
          intro x hx
          obtain ⟨p, hp⟩ := hseq_prev k x hx
          by_cases hev : k % 2 = 0
          · exact (hR₁.sub p x ((hseq_step k p x hp hx).1 hev)).2
          · exact (hR₂.sub p x ((hseq_step k p x hp hx).2 (by omega))).2
      have hex_none : ∃ k, seq k = none := by
        refine Classical.byContradiction fun hall => ?_
        push Not at hall
        have hval : ∀ i : Fin (Ep.card + 1), ∃ x : {v // v ∈ Ep}, seq i.val = some x.val := by
          intro i
          rcases Option.ne_none_iff_exists'.mp (hall i.val) with ⟨x, hx⟩
          exact ⟨⟨x, hseq_mem i.val x hx⟩, hx⟩
        choose f hf using hval
        have hcard : Fintype.card {v // v ∈ Ep} < Fintype.card (Fin (Ep.card + 1)) := by
          simp [Fintype.card_coe]
        obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · exact hseq_inj b.val a.val (f a).val hlt (hf a) (heq ▸ hf b)
        · exact hseq_inj a.val b.val (f b).val hgt (hf b) (heq.symm ▸ hf a)
      let L := @Nat.find (fun k => seq k = none) (Classical.decPred _) hex_none
      have hL_none : seq L = none := @Nat.find_spec (fun k => seq k = none) (Classical.decPred _) hex_none
      have hL_pos : 0 < L := by
        by_contra h0; have : L = 0 := by omega
        rw [this] at hL_none; cases hL_none
      have hL_ge2 : 2 ≤ L := by
        by_contra hlt2
        have hL1 : L = 1 := by omega
        rw [hL1] at hL_none
        obtain ⟨w, hw⟩ := hw0
        have h1 : seq 1 = some w := by
          change (some v₀).bind (if 0 % 2 = 0 then step1 else step2) = some w
          simpa using (hstep1_some v₀ w).mpr hw
        rw [h1] at hL_none; cases hL_none
      have hval_lt : ∀ i : Fin L, ∃ x, seq i.val = some x := fun i =>
        Option.ne_none_iff_exists'.mp
          (@Nat.find_min (fun k => seq k = none) (Classical.decPred _) hex_none i.val i.isLt)
      choose g hg using hval_lt
      have hg_inj : Function.Injective g := by
        intro a b heq
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hseq_inj b.val a.val (g a) hlt (hg a) (heq ▸ hg b)
        · exact hseq_inj a.val b.val (g b) hgt (hg b) (heq.symm ▸ hg a)
      -- Component `C := image g Finset.univ`, split into `C_odd` (smaller) and `C_even` (larger)!
      let C : Finset V := Finset.univ.image g
      let I_even : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % 2 = 0)
      let I_odd : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % 2 = 1)
      let C_even : Finset V := I_even.image g
      let C_odd : Finset V := I_odd.image g
      -- Neighbor characterization on `C`!
      have hR1_char : ∀ (i : Fin L) (y : V), R₁ (g i) y →
          ∃ j : Fin L, g j = y ∧ j.val % 2 ≠ i.val % 2 := by
        intro i y hR
        by_cases hev : i.val % 2 = 0
        · have hnext : seq (i.val + 1) = some y := by
            change (seq i.val).bind (if i.val % 2 = 0 then step1 else step2) = some y
            rw [hg i, Option.bind_some, if_pos hev]; exact (hstep1_some _ _).mpr hR
          have hlt : i.val + 1 < L := by
            by_contra hge
            have heqL : i.val + 1 = L := by omega
            rw [heqL, hL_none] at hnext; cases hnext
          refine ⟨⟨i.val + 1, hlt⟩, Option.some.inj ((hg ⟨i.val + 1, hlt⟩).symm.trans hnext),
            by dsimp only; omega⟩
        · have hi_pos : 0 < i.val := by omega
          let j : Fin L := ⟨i.val - 1, by omega⟩
          have hj_eq : j.val + 1 = i.val := by dsimp only [j]; omega
          have hprev : R₁ (g j) (g i) := (hseq_step j.val (g j) (g i) (hg j) (hj_eq ▸ hg i)).1 (by dsimp only [j]; omega)
          have hy_eq : g j = y := hR₁.deg1 (g i) (g j) y (hR₁.symm _ _ hprev) hR
          exact ⟨j, hy_eq, by dsimp only [j]; omega⟩
      have hR2_char : ∀ (i : Fin L) (y : V), R₂ (g i) y →
          ∃ j : Fin L, g j = y ∧ j.val % 2 ≠ i.val % 2 := by
        intro i y hR
        by_cases hodd : i.val % 2 = 1
        · have hnext : seq (i.val + 1) = some y := by
            change (seq i.val).bind (if i.val % 2 = 0 then step1 else step2) = some y
            rw [hg i, Option.bind_some, if_neg (by omega)]; exact (hstep2_some _ _).mpr hR
          have hlt : i.val + 1 < L := by
            by_contra hge
            have heqL : i.val + 1 = L := by omega
            rw [heqL, hL_none] at hnext; cases hnext
          refine ⟨⟨i.val + 1, hlt⟩, Option.some.inj ((hg ⟨i.val + 1, hlt⟩).symm.trans hnext),
            by dsimp only; omega⟩
        · have hi_pos : 0 < i.val := by
            by_contra h0
            have hi0 : i.val = 0 := by omega
            have hg0 : g i = v₀ := Option.some.inj ((hg i).symm.trans (by rw [hi0]; rfl))
            exact hno2 y (hg0 ▸ hR)
          let j : Fin L := ⟨i.val - 1, by omega⟩
          have hj_eq : j.val + 1 = i.val := by dsimp only [j]; omega
          have hprev : R₂ (g j) (g i) := (hseq_step j.val (g j) (g i) (hg j) (hj_eq ▸ hg i)).2 (by dsimp only [j]; omega)
          have hy_eq : g j = y := hR₂.deg1 (g i) (g j) y (hR₂.symm _ _ hprev) hR
          exact ⟨j, hy_eq, by dsimp only [j]; omega⟩
      -- Cardinalities `I_odd.card ≤ I_even.card ≤ I_odd.card + 1` via shifting `2k+1 ↔ 2k`!
      have hcard_le1 : I_odd.card ≤ I_even.card := by
        let f : Fin L → Fin L := fun i => ⟨i.val - 1, by omega⟩
        have hmap : ∀ i ∈ I_odd, f i ∈ I_even := by
          intro i hi; simp only [I_odd, I_even, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          dsimp only [f]; omega
        have hinj : Set.InjOn f I_odd := by
          intro a ha b hb heq
          have ha' : a.val % 2 = 1 := (Finset.mem_filter.mp ha).2
          have hb' : b.val % 2 = 1 := (Finset.mem_filter.mp hb).2
          have := congrArg Fin.val heq; dsimp only [f] at this
          exact Fin.ext (by omega)
        calc I_odd.card = (I_odd.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ I_even.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmap)
      have hcard_le2 : I_even.card ≤ I_odd.card + 1 := by
        let I_even_pos := I_even.filter (fun i : Fin L => 0 < i.val)
        have hpos_ge : I_even.card ≤ I_even_pos.card + 1 := by
          have hsub : I_even ⊆ insert ⟨0, hL_pos⟩ I_even_pos := by
            intro i hi
            by_cases h0 : i.val = 0
            · have hi0 : i = ⟨0, hL_pos⟩ := Fin.ext h0
              rw [hi0]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi, by omega⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        let f : Fin L → Fin L := fun i => ⟨i.val - 1, by omega⟩
        have hmap : ∀ i ∈ I_even_pos, f i ∈ I_odd := by
          intro i hi
          simp only [I_even_pos, I_even, I_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          dsimp only [f]; omega
        have hinj : Set.InjOn f I_even_pos := by
          intro a ha b hb heq
          have ha' : 0 < a.val := (Finset.mem_filter.mp ha).2
          have hb' : 0 < b.val := (Finset.mem_filter.mp hb).2
          have := congrArg Fin.val heq; dsimp only [f] at this
          exact Fin.ext (by omega)
        have hle' : I_even_pos.card ≤ I_odd.card := by
          calc I_even_pos.card = (I_even_pos.image f).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ I_odd.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmap)
        omega
      refine ⟨C, C_odd, C_even, ⟨g ⟨0, hL_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hseq_mem i.val (g i) (hg i)
      · intro x hx y hR
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        obtain ⟨j, rfl, _⟩ := hR1_char i y hR
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      · intro x hx y hR
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        obtain ⟨j, rfl, _⟩ := hR2_char i y hR
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨j, hj, heq⟩
        have hij := hg_inj heq; subst hij
        simp only [I_odd, I_even, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; omega
      · ext x; simp only [C_odd, C_even, C, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, I_odd, I_even, Finset.mem_filter]
        constructor
        · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩; by_cases h : i.val % 2 = 1
          · exact Or.inl ⟨i, h, rfl⟩
          · exact Or.inr ⟨i, by omega, rfl⟩
      · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_image_of_injective _ hg_inj]; exact hcard_le1
      · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_image_of_injective _ hg_inj]; exact hcard_le2
      · intro x hx y hy hR
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
        obtain ⟨j', heq, hne⟩ := hR1_char i (g j) hR
        have := hg_inj heq; subst this
        simp only [I_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; omega
      · intro x hx y hy hR
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
        obtain ⟨j', heq, hne⟩ := hR2_char i (g j) hR
        have := hg_inj heq; subst this
        simp only [I_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; omega
      · intro x hx y hy hR
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
        obtain ⟨j', heq, hne⟩ := hR1_char i (g j) hR
        have := hg_inj heq; subst this
        simp only [I_even, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; omega
      · intro x hx y hy hR
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
        obtain ⟨j', heq, hne⟩ := hR2_char i (g j) hR
        have := hg_inj heq; subst this
        simp only [I_even, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; omega
    -- Case 3a: some vertex in `Ep` lacks an `M₂`-neighbor (so it has an `M₁`-neighbor since not isolated!)
    by_cases hno2 : ∃ v ∈ Ep, ∀ y, ¬M₂ v y
    · rcases hno2 with ⟨v₀, hv₀, hv₀_no2⟩
      have hv₀_has1 : ∃ w, M₁ v₀ w := by
        by_contra h1; push Not at h1
        exact hiso ⟨v₀, hv₀, h1, hv₀_no2⟩
      have hnopar : ∀ u v, ¬(M₁ u v ∧ M₂ u v) := fun u v h => hpar ⟨u, v, h⟩
      obtain ⟨C, C₁, C₂, hne, hsub, hcl1, hcl2, hd, hu, hc1, hc2, hi11, hi12, hi21, hi22⟩ :=
        extract_path M₁ M₂ hM₁ hM₂ hnopar ⟨v₀, hv₀, hv₀_has1, hv₀_no2⟩
      exact combine C C₁ C₂ hne hsub hcl1 hcl2 hd hu hc1 hc2 hi11 hi12 hi21 hi22
    -- Case 3b: some vertex in `Ep` lacks an `M₁`-neighbor (flip `M₁ ↔ M₂`!)
    by_cases hno1 : ∃ v ∈ Ep, ∀ y, ¬M₁ v y
    · rcases hno1 with ⟨v₀, hv₀, hv₀_no1⟩
      have hv₀_has2 : ∃ w, M₂ v₀ w := by
        by_contra h2; push Not at h2
        exact hiso ⟨v₀, hv₀, hv₀_no1, h2⟩
      have hnopar : ∀ u v, ¬(M₂ u v ∧ M₁ u v) := fun u v h => hpar ⟨u, v, h.2, h.1⟩
      obtain ⟨C, C₁, C₂, hne, hsub, hcl2, hcl1, hd, hu, hc1, hc2, hi12, hi11, hi22, hi21⟩ :=
        extract_path M₂ M₁ hM₂ hM₁ hnopar ⟨v₀, hv₀, hv₀_has2, hv₀_no1⟩
      exact combine C C₁ C₂ hne hsub hcl1 hcl2 hd hu hc1 hc2 hi11 hi12 hi21 hi22
    -- Case 4: EVERY vertex in `Ep` has BOTH an `M₁`-neighbor and an `M₂`-neighbor -> even cycle!
    push Not at hno1 hno2
    obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    let m1 : V → V := fun x => if h : ∃ y, M₁ x y then Classical.choose h else x
    let m2 : V → V := fun x => if h : ∃ y, M₂ x y then Classical.choose h else x
    have hm1 : ∀ x ∈ Ep, M₁ x (m1 x) := by
      intro x hx; dsimp only [m1]; rw [dif_pos (hno1 x hx)]; exact Classical.choose_spec (hno1 x hx)
    have hm2 : ∀ x ∈ Ep, M₂ x (m2 x) := by
      intro x hx; dsimp only [m2]; rw [dif_pos (hno2 x hx)]; exact Classical.choose_spec (hno2 x hx)
    let seq : ℕ → V := Nat.rec v₀ (fun k x => if k % 2 = 0 then m1 x else m2 x)
    have hseq_mem : ∀ k, seq k ∈ Ep := by
      intro k; induction k with
      | zero => exact hv₀
      | succ k ihk =>
        change (if k % 2 = 0 then m1 (seq k) else m2 (seq k)) ∈ Ep
        split_ifs
        · exact (hM₁.sub _ _ (hm1 _ ihk)).2
        · exact (hM₂.sub _ _ (hm2 _ ihk)).2
    have hseq_step : ∀ k, (k % 2 = 0 → M₁ (seq k) (seq (k + 1))) ∧
                          (k % 2 = 1 → M₂ (seq k) (seq (k + 1))) := by
      intro k
      constructor
      · intro hev; change M₁ (seq k) (if k % 2 = 0 then m1 (seq k) else m2 (seq k))
        rw [if_pos hev]; exact hm1 _ (hseq_mem k)
      · intro hodd; change M₂ (seq k) (if k % 2 = 0 then m1 (seq k) else m2 (seq k))
        rw [if_neg (by omega)]; exact hm2 _ (hseq_mem k)
    have hex_rep : ∃ L : ℕ, 0 < L ∧ ∃ i < L, seq i = seq L := by
      let f : Fin (Ep.card + 1) → {v // v ∈ Ep} := fun i => ⟨seq i.val, hseq_mem i.val⟩
      have hcard : Fintype.card {v // v ∈ Ep} < Fintype.card (Fin (Ep.card + 1)) := by
        simp [Fintype.card_coe]
      obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hseq_eq : seq a.val = seq b.val := congrArg Subtype.val heq
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact ⟨b.val, by omega, a.val, hlt, hseq_eq⟩
      · exact ⟨a.val, by omega, b.val, hgt, hseq_eq.symm⟩
    let L := @Nat.find (fun k => 0 < k ∧ ∃ i < k, seq i = seq k) (Classical.decPred _) hex_rep
    obtain ⟨hL_pos, i₀, hi₀_lt, hi₀_eq⟩ :=
      @Nat.find_spec (fun k => 0 < k ∧ ∃ i < k, seq i = seq k) (Classical.decPred _) hex_rep
    change 0 < L at hL_pos
    change i₀ < L at hi₀_lt
    change seq i₀ = seq L at hi₀_eq
    have hL_min : ∀ a b, a < b → b < L → seq a ≠ seq b := by
      intro a b hab hb heq
      exact @Nat.find_min (fun k => 0 < k ∧ ∃ i < k, seq i = seq k) (Classical.decPred _) hex_rep b hb ⟨by omega, a, hab, heq⟩
    -- Prove `i₀ = 0` and `L % 2 = 0`!
    have hi₀_zero : i₀ = 0 := by
      by_contra hne0
      obtain ⟨i', hi'⟩ : ∃ i', i₀ = i' + 1 := ⟨i₀ - 1, by omega⟩
      obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      by_cases hpar : i' % 2 = L' % 2
      · have hpeq : seq i' = seq L' := by
          by_cases hev : i' % 2 = 0
          · have h1 := (hseq_step i').1 hev
            have h2 := (hseq_step L').1 (by omega)
            rw [← hi', hi₀_eq] at h1; rw [← hL'] at h2
            exact hM₁.deg1 _ _ _ (hM₁.symm _ _ h1) (hM₁.symm _ _ h2)
          · have h1 := (hseq_step i').2 (by omega)
            have h2 := (hseq_step L').2 (by omega)
            rw [← hi', hi₀_eq] at h1; rw [← hL'] at h2
            exact hM₂.deg1 _ _ _ (hM₂.symm _ _ h1) (hM₂.symm _ _ h2)
        exact hL_min i' L' (by omega) (by omega) hpeq
      · have hneq : seq (i₀ + 1) = seq L' := by
          by_cases hev : i' % 2 = 0
          · have h1 : M₂ (seq i₀) (seq (i₀ + 1)) := (hseq_step i₀).2 (by omega)
            have h2 : M₂ (seq L') (seq L) := by rw [hL']; exact (hseq_step L').2 (by omega)
            rw [hi₀_eq] at h1
            exact hM₂.deg1 _ _ _ h1 (hM₂.symm _ _ h2)
          · have h1 : M₁ (seq i₀) (seq (i₀ + 1)) := (hseq_step i₀).1 (by omega)
            have h2 : M₁ (seq L') (seq L) := by rw [hL']; exact (hseq_step L').1 (by omega)
            rw [hi₀_eq] at h1
            exact hM₁.deg1 _ _ _ h1 (hM₁.symm _ _ h2)
        by_cases hlt : i₀ + 1 < L'
        · exact hL_min (i₀ + 1) L' hlt (by omega) hneq
        · by_cases heq' : i₀ + 1 = L'
          · omega
          · have hL'eq : L' = i₀ := by omega
            have hL1 : L = i₀ + 1 := by omega
            by_cases hev : i₀ % 2 = 0
            · have h1 := (hseq_step i₀).1 hev
              rw [← hL1, ← hi₀_eq] at h1
              exact hM₁.irrefl (seq i₀) h1
            · have h1 := (hseq_step i₀).2 (by omega)
              rw [← hL1, ← hi₀_eq] at h1
              exact hM₂.irrefl (seq i₀) h1
    subst hi₀_zero
    have hL_even : L % 2 = 0 := by
      by_contra hodd
      obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      have h1 : M₁ (seq 0) (seq 1) := (hseq_step 0).1 rfl
      have h2 : M₁ (seq L') (seq L) := by rw [hL']; exact (hseq_step L').1 (by omega)
      rw [hi₀_eq] at h1
      have h1L' : seq 1 = seq L' := hM₁.deg1 _ _ _ h1 (hM₁.symm _ _ h2)
      by_cases hL1 : L = 1
      · rw [hL1] at hi₀_eq
        exact hM₁.irrefl (seq 0) (hi₀_eq ▸ (hseq_step 0).1 rfl)
      · exact hL_min 1 L' (by omega) (by omega) h1L'
    -- Even cycle `C := {seq i | i < L}`, split by parity (`|C_even| = |C_odd| = L / 2`)!
    let g : Fin L → V := fun i => seq i.val
    have hg_inj : Function.Injective g := by
      intro a b heq; by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hL_min a.val b.val hlt b.isLt heq
      · exact hL_min b.val a.val hgt a.isLt heq.symm
    let C : Finset V := Finset.univ.image g
    let I_even : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % 2 = 0)
    let I_odd : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % 2 = 1)
    let C_even : Finset V := I_even.image g
    let C_odd : Finset V := I_odd.image g
    have hM1_char : ∀ (i : Fin L) (y : V), M₁ (g i) y →
        ∃ j : Fin L, g j = y ∧ j.val % 2 ≠ i.val % 2 := by
      intro i y hR
      by_cases hev : i.val % 2 = 0
      · have hlt : i.val + 1 < L := by omega
        let j : Fin L := ⟨i.val + 1, hlt⟩
        have hstep := (hseq_step i.val).1 hev
        exact ⟨j, hM₁.deg1 _ _ _ hstep hR, by dsimp only [j]; omega⟩
      · let j : Fin L := ⟨i.val - 1, by omega⟩
        have hj1 : j.val + 1 = i.val := by dsimp only [j]; omega
        have hstep : M₁ (g j) (g i) := by
          dsimp only [g]; rw [← hj1]; exact (hseq_step j.val).1 (by dsimp only [j]; omega)
        exact ⟨j, hM₁.deg1 _ _ _ (hM₁.symm _ _ hstep) hR, by dsimp only [j]; omega⟩
    have hM2_char : ∀ (i : Fin L) (y : V), M₂ (g i) y →
        ∃ j : Fin L, g j = y ∧ j.val % 2 ≠ i.val % 2 := by
      intro i y hR
      by_cases hodd : i.val % 2 = 1
      · by_cases hlast : i.val + 1 = L
        · have hstep : M₂ (g i) (seq 0) := by
            rw [hi₀_eq, ← hlast]; exact (hseq_step i.val).2 hodd
          exact ⟨⟨0, hL_pos⟩, hM₂.deg1 _ _ _ hstep hR, by dsimp only; omega⟩
        · let j : Fin L := ⟨i.val + 1, by omega⟩
          have hstep := (hseq_step i.val).2 hodd
          exact ⟨j, hM₂.deg1 _ _ _ hstep hR, by dsimp only [j]; omega⟩
      · by_cases hi0 : i.val = 0
        · let j : Fin L := ⟨L - 1, by omega⟩
          have hj1 : j.val + 1 = L := by dsimp only [j]; omega
          have hstep : M₂ (g j) (g i) := by
            have hstep' : M₂ (seq j.val) (seq (j.val + 1)) := (hseq_step j.val).2 (by dsimp only [j]; omega)
            rw [hj1, ← hi₀_eq, ← hi0] at hstep'
            exact hstep'
          exact ⟨j, hM₂.deg1 _ _ _ (hM₂.symm _ _ hstep) hR, by dsimp only [j]; omega⟩
        · let j : Fin L := ⟨i.val - 1, by omega⟩
          have hj1 : j.val + 1 = i.val := by dsimp only [j]; omega
          have hstep : M₂ (g j) (g i) := by
            dsimp only [g]; rw [← hj1]; exact (hseq_step j.val).2 (by dsimp only [j]; omega)
          exact ⟨j, hM₂.deg1 _ _ _ (hM₂.symm _ _ hstep) hR, by dsimp only [j]; omega⟩
    have hcard_eq : I_odd.card = I_even.card := by
      apply le_antisymm
      · let f : Fin L → Fin L := fun i => ⟨i.val - 1, by omega⟩
        have hmap : ∀ i ∈ I_odd, f i ∈ I_even := by
          intro i hi; simp only [I_odd, I_even, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          dsimp only [f]; omega
        have hinj : Set.InjOn f I_odd := by
          intro a ha b hb heq
          have ha' : a.val % 2 = 1 := (Finset.mem_filter.mp ha).2
          have hb' : b.val % 2 = 1 := (Finset.mem_filter.mp hb).2
          have := congrArg Fin.val heq; dsimp only [f] at this; exact Fin.ext (by omega)
        calc I_odd.card = (I_odd.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ I_even.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmap)
      · let f : Fin L → Fin L := fun i => if h : i.val + 1 < L then ⟨i.val + 1, h⟩ else i
        have hf_even : ∀ i ∈ I_even, (f i).val = i.val + 1 := by
          intro i hi
          have hev : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
          have hlt : i.val + 1 < L := by omega
          dsimp only [f]; rw [dif_pos hlt]
        have hmap : ∀ i ∈ I_even, f i ∈ I_odd := by
          intro i hi
          have hev : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
          have hfv := hf_even i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hinj : Set.InjOn f I_even := by
          intro a ha b hb heq
          have ha' := hf_even a ha
          have hb' := hf_even b hb
          have := congrArg Fin.val heq
          exact Fin.ext (by omega)
        calc I_even.card = (I_even.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ I_odd.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmap)
    have hC_ne : C.Nonempty := ⟨g ⟨0, hL_pos⟩, Finset.mem_image_of_mem g (Finset.mem_univ (⟨0, hL_pos⟩ : Fin L))⟩
    refine combine C C_odd C_even hC_ne
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hseq_mem i.val
    · intro x hx y hR
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      obtain ⟨j, rfl, _⟩ := hM1_char i y hR
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    · intro x hx y hR
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      obtain ⟨j, rfl, _⟩ := hM2_char i y hR
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, hj, heq⟩
      have := hg_inj heq; subst this
      simp only [I_odd, I_even, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; omega
    · ext x; simp only [C_odd, C_even, C, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, I_odd, I_even, Finset.mem_filter]
      constructor
      · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; by_cases h : i.val % 2 = 1
        · exact Or.inl ⟨i, h, rfl⟩
        · exact Or.inr ⟨i, by omega, rfl⟩
    · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_image_of_injective _ hg_inj]; omega
    · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_image_of_injective _ hg_inj]; omega
    · intro x hx y hy hR
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      obtain ⟨j', heq, hne⟩ := hM1_char i (g j) hR
      have := hg_inj heq; subst this
      simp only [I_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; omega
    · intro x hx y hy hR
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      obtain ⟨j', heq, hne⟩ := hM2_char i (g j) hR
      have := hg_inj heq; subst this
      simp only [I_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; omega
    · intro x hx y hy hR
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      obtain ⟨j', heq, hne⟩ := hM1_char i (g j) hR
      have := hg_inj heq; subst this
      simp only [I_even, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; omega
    · intro x hx y hy hR
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      obtain ⟨j', heq, hne⟩ := hM2_char i (g j) hR
      have := hg_inj heq; subst this
      simp only [I_even, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; omega

/-- Pigeonhole helper: if `Ep = B₁ ⊔ B₂` with `B₁.card < B₂.card` and `B₂` is `M`-independent for a
matching `M` on `Ep`, then `B₂` contains an `M`-unmatched vertex! -/
private lemma exists_unmatched_in_larger_side {V : Type*} [DecidableEq V]
    {Ep B₁ B₂ : Finset V} {M : V → V → Prop}
    (hM : IsMatchingOn Ep M) (hu : B₁ ∪ B₂ = Ep)
    (hlt : B₁.card < B₂.card) (hB2_ind : IsIndep M B₂) :
    ∃ x ∈ B₂, ∀ y : V, ¬M x y := by
  classical
  by_contra hall
  push Not at hall
  let f : {x // x ∈ B₂} → {y // y ∈ B₁} := fun x =>
    let y := Classical.choose (hall x.val x.property)
    have hxy : M x.val y := Classical.choose_spec (hall x.val x.property)
    have hyEp : y ∈ Ep := (hM.sub x.val y hxy).2
    have hyB1 : y ∈ B₁ := by
      rw [← hu, Finset.mem_union] at hyEp
      exact hyEp.resolve_right (fun hyB2 => hB2_ind x.val x.property y hyB2 hxy)
    ⟨y, hyB1⟩
  have hf_inj : Function.Injective f := by
    intro a b heq
    have ha : M a.val (f a).val := Classical.choose_spec (hall a.val a.property)
    have hb : M b.val (f b).val := Classical.choose_spec (hall b.val b.property)
    rw [heq] at ha
    exact Subtype.ext (hM.deg1 (f b).val a.val b.val (hM.symm _ _ ha) (hM.symm _ _ hb))
  have hle := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_coe] at hle
  omega

/-- **Corollary (`exists_indep_cover_of_two_matchings`):**
Given two matchings `M₁, M₂` on `Ep` (`t = Ep.card`) and ANY target sizes `k₁, k₂` with
`Ep.card ≤ k₁ + k₂`, `k₁ ≤ Ep.card - Ep.card / 2`, `k₂ ≤ Ep.card - Ep.card / 2`, there exist
`A₁, A₂ ⊆ Ep` with `A₁.card = k₁`, `A₂.card = k₂`, `IsIndep M₁ A₁`, `IsIndep M₂ A₂`, and
**`A₁ ∪ A₂ = Ep`**! -/
theorem exists_indep_cover_of_two_matchings {V : Type*} [DecidableEq V]
    (Ep : Finset V) (M₁ M₂ : V → V → Prop)
    (hM₁ : IsMatchingOn Ep M₁) (hM₂ : IsMatchingOn Ep M₂)
    (k₁ k₂ : ℕ) (hsum : Ep.card ≤ k₁ + k₂)
    (hk₁ : k₁ ≤ Ep.card - Ep.card / 2) (hk₂ : k₂ ≤ Ep.card - Ep.card / 2) :
    ∃ A₁ A₂ : Finset V,
      A₁ ⊆ Ep ∧ A₂ ⊆ Ep ∧ A₁.card = k₁ ∧ A₂.card = k₂ ∧
      IsIndep M₁ A₁ ∧ IsIndep M₂ A₂ ∧ A₁ ∪ A₂ = Ep := by
  obtain ⟨B₁, B₂, hdisj, hu, hc1, hc2, h11, h12, h21, h22⟩ :=
    exists_balanced_bipartition_of_two_matchings Ep M₁ M₂ hM₁ hM₂
  have hB1_sub : B₁ ⊆ Ep := by rw [← hu]; exact Finset.subset_union_left
  have hB2_sub : B₂ ⊆ Ep := by rw [← hu]; exact Finset.subset_union_right
  by_cases hcase1 : k₁ = Ep.card / 2 ∧ k₂ = Ep.card - Ep.card / 2
  · exact ⟨B₁, B₂, hB1_sub, hB2_sub, hc1.trans hcase1.1.symm, hc2.trans hcase1.2.symm, h11, h22, hu⟩
  · by_cases hcase2 : k₁ = Ep.card - Ep.card / 2 ∧ k₂ = Ep.card / 2
    · exact ⟨B₂, B₁, hB2_sub, hB1_sub, hc2.trans hcase2.1.symm, hc1.trans hcase2.2.symm,
        h21, h12, (Finset.union_comm B₂ B₁).trans hu⟩
    · -- Remaining case: `Ep.card` is odd (`B₁.card < B₂.card`) and `k₁ = k₂ = B₂.card`!
      have hlt : B₁.card < B₂.card := by omega
      have hk1_eq : k₁ = B₂.card := by omega
      have hk2_eq : k₂ = B₁.card + 1 := by omega
      obtain ⟨x, hxB2, hx_unm⟩ := exists_unmatched_in_larger_side hM₂ hu hlt h22
      have hx_notB1 : x ∉ B₁ := Finset.disjoint_right.mp hdisj hxB2
      refine ⟨B₂, insert x B₁, hB2_sub, Finset.insert_subset (hB2_sub hxB2) hB1_sub,
        hk1_eq.symm, (Finset.card_insert_of_notMem hx_notB1).trans hk2_eq.symm, h21, ?_, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha1 <;> rcases Finset.mem_insert.mp hb with rfl | hb1
        · exact hM₂.irrefl _ hab
        · exact hx_unm b hab
        · exact hx_unm a (hM₂.symm _ _ hab)
        · exact h12 a ha1 b hb1 hab
      · ext z; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h)
          · exact hB2_sub h
          · exact hB2_sub hxB2
          · exact hB1_sub h
        · intro hz; rw [← hu, Finset.mem_union] at hz
          rcases hz with h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl h

/- ## 2. Phase-1 Sink-Matching & Arbitrary Independent-Subset Execution -/

private lemma deg_pos_of_adj' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 0 < G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr h⟩

private lemma adj_of_edgeUnion' {V : Type*} {G : SimpleGraph V}
    {L : List (PathPiece G)} {u v : V} (h : s(u, v) ∈ edgeUnion L) : G.Adj u v := by
  rcases Set.mem_iUnion₂.mp h with ⟨P, _, hP⟩
  exact Walk.adj_of_mem_edges P.walk ((Walk.mem_edges_toSubgraph _).mp hP)

private lemma absorb_chain_tracking_ec_zero' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L) (p : V)
    (w : Fin 1 → V) (idx : Fin 1 → Fin L.length)
    (hne_p : ∀ i : Fin 1, w i ≠ p)
    (hadj : G.Adj p (w 0))
    (hnot : s(p, w 0) ∉ edgeUnion L)
    (hends : ∀ i : Fin 1, w i = (L[(idx i).val]).fst ∨ w i = (L[(idx i).val]).snd)
    (hp_not : p ∉ (L[(idx (Fin.last 0)).val]).walk.support) :
    ∃ L' : List (PathPiece G),
      ∃ hlen : L'.length = L.length,
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(p, w 0) (edgeUnion L) ∧
      endCount L' p = endCount L p + 1 ∧
      endCount L' (w 0) + 1 = endCount L (w 0) ∧
      (∀ v : V, v ≠ p → v ≠ w 0 → endCount L' v = endCount L v) ∧
      (∀ j : Fin L.length, (∀ i : Fin 1, idx i ≠ j) →
        L'[j.val]'(hlen.symm ▸ j.isLt) = L[j.val]) ∧
      (∀ (j : Fin L.length) (z u : V),
        j ≠ idx (Fin.last 0) →
        (∀ i : Fin 1, z ≠ w i) →
        (z = (L[j.val]).fst ∨ z = (L[j.val]).snd) →
        IsFirstStepFrom (L[j.val]) p z u →
        (z = (L'[j.val]'(hlen.symm ▸ j.isLt)).fst ∨
         z = (L'[j.val]'(hlen.symm ▸ j.isLt)).snd) ∧
        IsFirstStepFrom (L'[j.val]'(hlen.symm ▸ j.isLt)) p z u) := by
  let i0 : Fin L.length := idx 0
  let Q := L[i0.val]
  have hp_not' : p ∉ Q.walk.support := hp_not
  have h0_end : w 0 = Q.fst ∨ w 0 = Q.snd := hends 0
  have hQ_ext : ∃ Q' : PathPiece G,
      ((Q'.fst = p ∧ Q'.snd = Q.snd ∧ w 0 = Q.fst) ∨
       (Q'.fst = p ∧ Q'.snd = Q.fst ∧ w 0 = Q.snd)) ∧
      Q'.walk.toSubgraph.edgeSet = insert s(p, w 0) Q.walk.toSubgraph.edgeSet := by
    rcases h0_end with hwf | hws
    · have hadj' : G.Adj p Q.fst := hwf ▸ hadj
      have hpath : (Walk.cons hadj' Q.walk).IsPath := Walk.IsPath.cons Q.isPath hp_not'
      have hne : p ≠ Q.snd := fun h => hp_not' (h ▸ Walk.end_mem_support Q.walk)
      refine ⟨⟨p, Q.snd, Walk.cons hadj' Q.walk, hpath, hne⟩, Or.inl ⟨rfl, rfl, hwf⟩, ?_⟩
      ext e; simp [hwf]
    · have hadj' : G.Adj p Q.snd := hws ▸ hadj
      have hp_rev : p ∉ Q.walk.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
      have hpath : (Walk.cons hadj' Q.walk.reverse).IsPath := Walk.IsPath.cons Q.isPath.reverse hp_rev
      have hne : p ≠ Q.fst := fun h => hp_not' (h ▸ Walk.start_mem_support Q.walk)
      refine ⟨⟨p, Q.fst, Walk.cons hadj' Q.walk.reverse, hpath, hne⟩, Or.inr ⟨rfl, rfl, hws⟩, ?_⟩
      ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Walk.edges_reverse,
        List.mem_reverse, Set.mem_insert_iff, hws]
  obtain ⟨Q', hQ'_ends, hQ'_edge⟩ := hQ_ext
  let L' := L.set i0.val Q'
  have hlen : L'.length = L.length := List.length_set
  have hpd' : PairwiseEdgeDisj L' :=
    pairwiseEdgeDisj_set hL i0 Q' (fun j hj => by
      rw [hQ'_edge, Set.disjoint_insert_left]
      refine ⟨fun hm => hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩), ?_⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hL j.val i0.val j.isLt i0.isLt hlt).symm
      · exact List.pairwise_iff_getElem.mp hL i0.val j.val i0.isLt j.isLt hgt)
  have hu' : edgeUnion L' = insert s(p, w 0) (edgeUnion L) := by
    have hmem0 : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
      fun e he => Set.mem_iUnion₂.mpr ⟨Q, List.getElem_mem i0.isLt, he⟩
    ext e
    rw [edgeUnion_set L i0 Q' hL, hQ'_edge]
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro ((rfl | he0) | ⟨heL, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (hmem0 he0)
      · exact Or.inr heL
    · rintro (rfl | heL)
      · exact Or.inl (Or.inl rfl)
      · by_cases he0 : e ∈ Q.walk.toSubgraph.edgeSet
        · exact Or.inl (Or.inr he0)
        · exact Or.inr ⟨heL, he0⟩
  have hp_not_Q : ¬(p = Q.fst ∨ p = Q.snd) := by
    rintro (h | h)
    · exact hp_not' (h ▸ Walk.start_mem_support Q.walk)
    · exact hp_not' (h ▸ Walk.end_mem_support Q.walk)
  have hp_in_Q' : p = Q'.fst ∨ p = Q'.snd := by
    rcases hQ'_ends with ⟨hf, _, _⟩ | ⟨hf, _, _⟩ <;> exact Or.inl hf.symm
  have hw0_not_Q' : ¬(w 0 = Q'.fst ∨ w 0 = Q'.snd) := by
    rcases hQ'_ends with ⟨hf, hs, hwf⟩ | ⟨hf, hs, hws⟩
    · rw [hf, hs]; rintro (h | h)
      · exact hne_p 0 h
      · exact Q.ne_ends (hwf.symm.trans h)
    · rw [hf, hs]; rintro (h | h)
      · exact hne_p 0 h
      · exact Q.ne_ends (h.symm.trans hws)
  have hec_p : endCount L' p = endCount L p + 1 := by
    have hc := endCount_set L i0 Q' p
    rw [if_neg hp_not_Q, if_pos hp_in_Q'] at hc; exact hc
  have hec_w0 : endCount L' (w 0) + 1 = endCount L (w 0) := by
    have hc := endCount_set L i0 Q' (w 0)
    rw [if_pos h0_end, if_neg hw0_not_Q'] at hc; exact hc
  have hec_other : ∀ v : V, v ≠ p → v ≠ w 0 → endCount L' v = endCount L v := by
    intro v hvp hvw
    have hc := endCount_set L i0 Q' v
    have hiff : (v = Q.fst ∨ v = Q.snd) ↔ (v = Q'.fst ∨ v = Q'.snd) := by
      rcases hQ'_ends with ⟨hf, hs, hwf⟩ | ⟨hf, hs, hws⟩
      · rw [hf, hs, ← hwf]; simp [hvp, hvw]
      · rw [hf, hs, ← hws]; simp [hvp, hvw]
    by_cases hv : v = Q.fst ∨ v = Q.snd
    · rw [if_pos hv, if_pos (hiff.mp hv)] at hc; exact Nat.add_right_cancel hc
    · rw [if_neg hv, if_neg (fun h => hv (hiff.mpr h))] at hc; exact Nat.add_right_cancel hc
  refine ⟨L', hlen, hpd', hu', hec_p, hec_w0, hec_other, ?_, ?_⟩
  · intro j hj; exact List.getElem_set_ne (fun h => hj 0 (Fin.ext h)) _
  · intro j z u hj _ hze hfs
    have hget : L'[j.val]'(hlen.symm ▸ j.isLt) = L[j.val] :=
      List.getElem_set_ne (Fin.val_ne_of_ne hj).symm _
    rw [hget]; exact ⟨hze, hfs⟩

private lemma flip_step_endCounts' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (i0 : Fin L.length) (Q' : PathPiece G) {z₀ a b : V}
    (hQ_ends : ((L[i0.val]).fst = z₀ ∧ (L[i0.val]).snd = a) ∨
               ((L[i0.val]).fst = a ∧ (L[i0.val]).snd = z₀))
    (hQ'_fst : Q'.fst = z₀) (hQ'_snd : Q'.snd = b) (hab : a ≠ b) :
    endCount (L.set i0.val Q') a + 1 = endCount L a ∧
    endCount (L.set i0.val Q') b = endCount L b + 1 ∧
    (∀ v : V, v ≠ a → v ≠ b → endCount (L.set i0.val Q') v = endCount L v) := by
  have hne_za : z₀ ≠ a := by
    rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact (L[i0.val]).ne_ends
    · rw [← h1, ← h2]; exact (L[i0.val]).ne_ends.symm
  have hne_zb : z₀ ≠ b := by rw [← hQ'_fst, ← hQ'_snd]; exact Q'.ne_ends
  have hQ0_iff : ∀ v : V, (v = (L[i0.val]).fst ∨ v = (L[i0.val]).snd) ↔ (v = z₀ ∨ v = a) := by
    intro v; rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact or_comm
  have hQ'_iff : ∀ v : V, (v = Q'.fst ∨ v = Q'.snd) ↔ (v = z₀ ∨ v = b) := by
    intro v; rw [hQ'_fst, hQ'_snd]
  refine ⟨?_, ?_, ?_⟩
  · have hc := endCount_set L i0 Q' a
    have h1 : a = (L[i0.val]).fst ∨ a = (L[i0.val]).snd := (hQ0_iff _).mpr (Or.inr rfl)
    have h2 : ¬(a = Q'.fst ∨ a = Q'.snd) := by rw [hQ'_iff]; push Not; exact ⟨hne_za.symm, hab⟩
    rw [if_pos h1, if_neg h2] at hc; exact hc
  · have hc := endCount_set L i0 Q' b
    have h1 : ¬(b = (L[i0.val]).fst ∨ b = (L[i0.val]).snd) := by
      rw [hQ0_iff]; push Not; exact ⟨hne_zb.symm, hab.symm⟩
    have h2 : b = Q'.fst ∨ b = Q'.snd := (hQ'_iff _).mpr (Or.inr rfl)
    rw [if_neg h1, if_pos h2] at hc; exact hc
  · intro v hva hvb
    have hc := endCount_set L i0 Q' v
    have hiff : (v = (L[i0.val]).fst ∨ v = (L[i0.val]).snd) ↔ (v = Q'.fst ∨ v = Q'.snd) := by
      rw [hQ0_iff, hQ'_iff]; simp [hva, hvb]
    by_cases hv : v = (L[i0.val]).fst ∨ v = (L[i0.val]).snd
    · rw [if_pos hv, if_pos (hiff.mp hv)] at hc; exact Nat.add_right_cancel hc
    · rw [if_neg hv, if_neg (fun h => hv (hiff.mpr h))] at hc; exact Nat.add_right_cancel hc

private theorem absorb_chain_tracking_ec' {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ (m : ℕ) (L : List (PathPiece G)) (_hL : PairwiseEdgeDisj L) (p : V)
      (w : Fin (m + 1) → V) (idx : Fin (m + 1) → Fin L.length),
      Function.Injective w →
      (∀ i : Fin (m + 1), w i ≠ p) →
      G.Adj p (w 0) →
      s(p, w 0) ∉ edgeUnion L →
      (∀ i : Fin (m + 1), w i = (L[(idx i).val]).fst ∨ w i = (L[(idx i).val]).snd) →
      (∀ i : Fin m, IsFirstStepFrom (L[(idx i.castSucc).val]) p (w i.castSucc) (w i.succ)) →
      p ∉ (L[(idx (Fin.last m)).val]).walk.support →
      ∃ L' : List (PathPiece G),
        ∃ hlen : L'.length = L.length,
        PairwiseEdgeDisj L' ∧
        edgeUnion L' = insert s(p, w 0) (edgeUnion L) ∧
        endCount L' p = endCount L p + 1 ∧
        endCount L' (w 0) + 1 = endCount L (w 0) ∧
        (∀ v : V, v ≠ p → v ≠ w 0 → endCount L' v = endCount L v) ∧
        (∀ j : Fin L.length, (∀ i : Fin (m + 1), idx i ≠ j) →
          L'[j.val]'(hlen.symm ▸ j.isLt) = L[j.val]) ∧
        (∀ (j : Fin L.length) (z u : V),
          j ≠ idx (Fin.last m) →
          (∀ i : Fin (m + 1), z ≠ w i) →
          (z = (L[j.val]).fst ∨ z = (L[j.val]).snd) →
          IsFirstStepFrom (L[j.val]) p z u →
          (z = (L'[j.val]'(hlen.symm ▸ j.isLt)).fst ∨
           z = (L'[j.val]'(hlen.symm ▸ j.isLt)).snd) ∧
          IsFirstStepFrom (L'[j.val]'(hlen.symm ▸ j.isLt)) p z u) := by
  intro m
  induction m with
  | zero =>
    intro L hL p w idx _ hne_p hadj hnot hends _ hp_not
    exact absorb_chain_tracking_ec_zero' L hL p w idx hne_p hadj hnot hends hp_not
  | succ m ih =>
    intro L hL p w idx hwinj hne_p hadj hnot hends hsteps hp_not
    let i0 : Fin L.length := idx 0
    have hstep0 : IsFirstStepFrom (L[i0.val]) p (w 0) (w 1) := hsteps 0
    have hnot_i0 : s(p, w 0) ∉ (L[i0.val]).walk.toSubgraph.edgeSet :=
      fun hm => hnot (Set.mem_iUnion₂.mpr ⟨L[i0.val], List.getElem_mem i0.isLt, hm⟩)
    obtain ⟨z₀, Q', hQ_ends, hQ'_fst, hQ'_snd, hQ'_supp, hQ'_edge, hQ'_keep⟩ :=
      flip_half_path (L[i0.val]) hstep0 hadj hnot_i0
    let L₁ := L.set i0.val Q'
    have hlen1 : L₁.length = L.length := List.length_set
    have hpw1_orig : s(p, w 1) ∈ (L[i0.val]).walk.toSubgraph.edgeSet :=
      isFirstStepFrom_edge_mem hstep0
    have hL₁_disj : PairwiseEdgeDisj L₁ :=
      pairwiseEdgeDisj_set hL i0 Q' (fun j hj => by
        rw [hQ'_edge, Set.disjoint_insert_left]
        refine ⟨fun hm => hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩), ?_⟩
        have hd : Disjoint (L[i0.val]).walk.toSubgraph.edgeSet (L[j.val]).walk.toSubgraph.edgeSet := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
          · exact (List.pairwise_iff_getElem.mp hL j.val i0.val j.isLt i0.isLt hlt).symm
          · exact List.pairwise_iff_getElem.mp hL i0.val j.val i0.isLt j.isLt hgt
        exact hd.mono_left Set.sdiff_subset)
    have hpw1_not_L₁ : s(p, w 1) ∉ edgeUnion L₁ := by
      rw [edgeUnion_set L i0 Q' hL, hQ'_edge]
      rintro ((heq | ⟨_, hne⟩) | ⟨_, hnot0⟩)
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h10⟩ | ⟨h1p, _⟩
        · exact absurd (congrArg Fin.val (hwinj h10)) (by simp)
        · exact hne_p 0 h1p.symm
      · exact hne rfl
      · exact hnot0 hpw1_orig
    have hL₁_union : insert s(p, w 1) (edgeUnion L₁) = insert s(p, w 0) (edgeUnion L) := by
      have hmem0 : (L[i0.val]).walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
        fun e he => Set.mem_iUnion₂.mpr ⟨L[i0.val], List.getElem_mem i0.isLt, he⟩
      ext e
      rw [edgeUnion_set L i0 Q' hL, hQ'_edge]
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | (rfl | ⟨he0, _⟩) | ⟨heL, _⟩)
        · exact Or.inr (hmem0 hpw1_orig)
        · exact Or.inl rfl
        · exact Or.inr (hmem0 he0)
        · exact Or.inr heL
      · rintro (rfl | heL)
        · exact Or.inr (Or.inl (Or.inl rfl))
        · by_cases he1 : e = s(p, w 1)
          · exact Or.inl he1
          · by_cases he0 : e ∈ (L[i0.val]).walk.toSubgraph.edgeSet
            · exact Or.inr (Or.inl (Or.inr ⟨he0, he1⟩))
            · exact Or.inr (Or.inr ⟨heL, he0⟩)
    have hne_01 : w 0 ≠ w 1 := fun h => absurd (congrArg Fin.val (hwinj h)) (by simp)
    obtain ⟨hend1_w0, hend1_w1, hend1_other⟩ :=
      flip_step_endCounts' L i0 Q' hQ_ends hQ'_fst hQ'_snd hne_01
    have hL₁_pres : ∀ (j : Fin L.length) (z : V), z ≠ w 0 →
        (z = (L[j.val]).fst ∨ z = (L[j.val]).snd) →
        (z = (L₁[j.val]'(hlen1.symm ▸ j.isLt)).fst ∨ z = (L₁[j.val]'(hlen1.symm ▸ j.isLt)).snd) ∧
        (∀ u, IsFirstStepFrom (L[j.val]) p z u →
          IsFirstStepFrom (L₁[j.val]'(hlen1.symm ▸ j.isLt)) p z u) := by
      intro j z hzw0 hze
      by_cases hj : j = i0
      · subst hj
        have hget : L₁[i0.val]'(hlen1.symm ▸ i0.isLt) = Q' := List.getElem_set_self _
        rw [hget]
        have hzz₀ : z = z₀ := by
          rcases hQ_ends with ⟨hf, hs⟩ | ⟨hf, hs⟩ <;> rcases hze with h | h
          · rw [hf] at h; exact h
          · rw [hs] at h; exact absurd h hzw0
          · rw [hf] at h; exact absurd h hzw0
          · rw [hs] at h; exact h
        subst hzz₀
        exact ⟨Or.inl hQ'_fst.symm, fun u hfs => hQ'_keep u hfs⟩
      · have hget : L₁[j.val]'(hlen1.symm ▸ j.isLt) = L[j.val] :=
          List.getElem_set_ne (Fin.val_ne_of_ne hj).symm _
        rw [hget]; exact ⟨hze, fun _ hfs => hfs⟩
    let w' : Fin (m + 1) → V := fun i => w i.succ
    let idx' : Fin (m + 1) → Fin L₁.length :=
      fun i => ⟨(idx i.succ).val, hlen1.symm ▸ (idx i.succ).isLt⟩
    have hp_not_last : p ∉ (L₁[(idx' (Fin.last m)).val]).walk.support := by
      have hfl : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      have hidx'_eq : (idx' (Fin.last m)).val = (idx (Fin.last (m + 1))).val := by
        dsimp only [idx']; rw [hfl]
      have hget_eq : L₁[(idx' (Fin.last m)).val] =
          L₁[(idx (Fin.last (m + 1))).val]'(hlen1.symm ▸ (idx (Fin.last (m + 1))).isLt) := by
        congr 1
      rw [hget_eq]
      by_cases hlast : idx (Fin.last (m + 1)) = i0
      · have hget : L₁[(idx (Fin.last (m + 1))).val]'(hlen1.symm ▸ (idx (Fin.last (m + 1))).isLt) = Q' := by
          have h1 : L₁[(idx (Fin.last (m + 1))).val]'(hlen1.symm ▸ (idx (Fin.last (m + 1))).isLt) =
              L₁[i0.val]'(hlen1.symm ▸ i0.isLt) := by
            have := congrArg Fin.val hlast; congr 1
          exact h1.trans (List.getElem_set_self _)
        rw [hget, hQ'_supp]
        have hL_eq : L[i0.val] = L[(idx (Fin.last (m + 1))).val] :=
          congrArg (fun k : Fin L.length => L[k.val]) hlast.symm
        rw [hL_eq]; exact hp_not
      · have hget : L₁[(idx (Fin.last (m + 1))).val]'(hlen1.symm ▸ (idx (Fin.last (m + 1))).isLt) =
            L[(idx (Fin.last (m + 1))).val] :=
          List.getElem_set_ne (Fin.val_ne_of_ne hlast).symm _
        rw [hget]; exact hp_not
    have hadj1 : G.Adj p (w' 0) :=
      Walk.adj_of_mem_edges _ ((Walk.mem_edges_toSubgraph _).mp hpw1_orig)
    obtain ⟨L', hlen2, hL'_disj, hL'_union, hL'_ec_p, hL'_ec_w1, hL'_ec_other, hL'_unch, hL'_pres⟩ :=
      ih L₁ hL₁_disj p w' idx'
        (fun a b h => Fin.succ_injective _ (hwinj h))
        (fun i => hne_p i.succ)
        hadj1
        hpw1_not_L₁
        (fun i => (hL₁_pres (idx i.succ) (w i.succ) (fun h => absurd (hwinj h) (Fin.succ_ne_zero i))
          (hends i.succ)).1)
        (fun i => (hL₁_pres (idx i.castSucc.succ) (w i.castSucc.succ)
          (fun h => absurd (hwinj h) (Fin.succ_ne_zero _)) (hends _)).2 (w i.succ.succ)
          (hsteps i.succ))
        hp_not_last
    have hL'_p : endCount L' p = endCount L p + 1 := by
      rw [hL'_ec_p, hend1_other p (hne_p 0).symm (hne_p 1).symm]
    have hL'_w0 : endCount L' (w 0) + 1 = endCount L (w 0) := by
      rw [hL'_ec_other (w 0) (hne_p 0) hne_01, hend1_w0]
    have hL'_other : ∀ v : V, v ≠ p → v ≠ w 0 → endCount L' v = endCount L v := by
      intro v hvp hvw0
      by_cases hvw1 : v = w 1
      · subst hvw1
        have h1 : endCount L' (w 1) + 1 = endCount L₁ (w 1) := hL'_ec_w1
        have h2 : endCount L₁ (w 1) = endCount L (w 1) + 1 := hend1_w1
        omega
      · rw [hL'_ec_other v hvp hvw1, hend1_other v hvw0 hvw1]
    refine ⟨L', hlen2.trans hlen1, hL'_disj, hL'_union.trans hL₁_union,
      hL'_p, hL'_w0, hL'_other, ?_, ?_⟩
    · intro j hj
      have h1 : L'[j.val]'((hlen2.trans hlen1).symm ▸ j.isLt) = L₁[j.val]'(hlen1.symm ▸ j.isLt) :=
        hL'_unch ⟨j.val, hlen1.symm ▸ j.isLt⟩ (fun i h =>
          hj i.succ (Fin.ext (by simpa [idx'] using congrArg Fin.val h)))
      have h2 : L₁[j.val]'(hlen1.symm ▸ j.isLt) = L[j.val] :=
        List.getElem_set_ne (fun h => hj 0 (Fin.ext h)) _
      exact h1.trans h2
    · intro j z u hj hz hze hfs
      have h1 := hL₁_pres j z (hz 0) hze
      have hj' : (⟨j.val, hlen1.symm ▸ j.isLt⟩ : Fin L₁.length) ≠ idx' (Fin.last m) :=
        fun h => hj (Fin.ext (by simpa [idx'] using congrArg Fin.val h))
      exact hL'_pres ⟨j.val, hlen1.symm ▸ j.isLt⟩ z u hj' (fun i => hz i.succ) h1.1 (h1.2 u hfs)

/-- **Phase-1 Conflict-Matching & Arbitrary Independent-Subset Execution:**
Extracts a matching `M` on `B` (formed by pairs of vertices in `B` whose pivot chains share the same
sink path in `L`) such that **ANY** `M`-independent subset `A ⊆ B` can be simultaneously absorbed
around pivot `p` with `endCount L₁ p = endCount L p + A.card`, `endCount L₁ a + 1 = endCount L a`
for `a ∈ A`, and all other `endCount`s unchanged! -/
theorem phase1_matching_exec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p : V) (B : Finset V) (hadj : ∀ b ∈ B, G.Adj p b)
    (hnot : ∀ b ∈ B, s(p, b) ∉ edgeUnion L)
    (hend_pos : ∀ v : V, G.Adj p v → 1 ≤ endCount L v) :
    ∃ M : V → V → Prop,
      IsMatchingOn B M ∧
      ∀ A : Finset V, A ⊆ B → IsIndep M A →
        ∃ L₁ : List (PathPiece G),
          L₁.length = L.length ∧
          PairwiseEdgeDisj L₁ ∧
          edgeUnion L₁ = edgeUnion L ∪ {e | ∃ a ∈ A, e = s(p, a)} ∧
          endCount L₁ p = endCount L p + A.card ∧
          (∀ a ∈ A, endCount L₁ a + 1 = endCount L a) ∧
          (∀ v : V, v ≠ p → v ∉ A → endCount L₁ v = endCount L v) := by
  classical
  by_cases hBe : B = ∅
  · subst hBe
    refine ⟨fun _ _ => False, ⟨fun _ _ h => h, fun _ h => h, fun _ _ h => h.elim, fun _ _ _ h => h.elim⟩, ?_⟩
    intro A hA _
    have hAe : A = ∅ := Finset.subset_empty.mp hA
    subst hAe
    exact ⟨L, rfl, hL, by ext e; simp, by simp, by simp, fun _ _ _ => rfl⟩
  obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hBe
  let U := {u : V // G.Adj p u}
  let u₀ : U := ⟨b₀, hadj b₀ hb₀⟩
  have hU_ne : ∀ v : U, v.val ≠ p := fun v => v.property.ne.symm
  have hex_idx : ∀ v : U, ∃ i : Fin L.length, v.val = (L[i.val]).fst ∨ v.val = (L[i.val]).snd := by
    intro v
    have hpos : 0 < L.countP (fun P => decide (v.val = P.fst ∨ v.val = P.snd)) := by
      have := hend_pos v.val v.property; unfold endCount at this; omega
    obtain ⟨P, hPL, hPv⟩ := List.countP_pos_iff.mp hpos
    rw [List.mem_iff_getElem] at hPL
    rcases hPL with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, of_decide_eq_true hPv⟩
  choose idx hidx using hex_idx
  have hex_step : ∀ v : U, ∃ o : Option U,
      (o = none ∧ p ∉ (L[idx v]).walk.support) ∨
      (∃ w : U, o = some w ∧ IsFirstStepFrom (L[idx v]) p v.val w.val) := by
    intro v
    by_cases hp : p ∈ (L[idx v]).walk.support
    · obtain ⟨w, hw⟩ := exists_isFirstStepFrom (L[idx v]) (hidx v) hp (hU_ne v).symm
      have hpw_adj : G.Adj p w :=
        Walk.adj_of_mem_edges _ ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hw))
      exact ⟨some ⟨w, hpw_adj⟩, Or.inr ⟨⟨w, hpw_adj⟩, rfl, hw⟩⟩
    · exact ⟨none, Or.inl ⟨rfl, hp⟩⟩
  choose step hstep using hex_step
  have hB_not_range : ∀ (b : V) (hbB : b ∈ B) (v : U), step v ≠ some ⟨b, hadj b hbB⟩ := by
    intro b hbB v h
    rcases hstep v with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
    · rw [hnone] at h; cases h
    · rw [hsome] at h
      have hwb : w = ⟨b, hadj b hbB⟩ := Option.some.inj h
      rw [hwb] at hfs
      exact hnot b hbB
        (Set.mem_iUnion₂.mpr ⟨L[idx v], List.getElem_mem (idx v).isLt, isFirstStepFrom_edge_mem hfs⟩)
  have hstep_inj : ∀ v₁ v₂ w : U, step v₁ = some w → step v₂ = some w → v₁ = v₂ := by
    intro v₁ v₂ w h1 h2
    rcases hstep v₁ with ⟨hnone, _⟩ | ⟨w₁, hs1, hfs1⟩
    · rw [hnone] at h1; cases h1
    · rcases hstep v₂ with ⟨hnone, _⟩ | ⟨w₂, hs2, hfs2⟩
      · rw [hnone] at h2; cases h2
      · rw [hs1] at h1; rw [hs2] at h2
        have hw1 : w₁ = w := Option.some.inj h1
        have hw2 : w₂ = w := Option.some.inj h2
        subst hw1; subst hw2
        by_cases hidx_eq : idx v₁ = idx v₂
        · have hget : L[idx v₁] = L[idx v₂] := by
            have : ∀ {a b : Fin L.length}, a = b → L[a.val] = L[b.val] := by
              intro a b hab; cases hab; rfl
            exact this hidx_eq
          rw [hget] at hfs1
          exact Subtype.ext (isFirstStepFrom_same_path_eq hfs1 hfs2)
        · exfalso
          have hd : Disjoint (L[idx v₁]).walk.toSubgraph.edgeSet (L[idx v₂]).walk.toSubgraph.edgeSet := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hidx_eq) with hlt | hgt
            · exact List.pairwise_iff_getElem.mp hL (idx v₁).val (idx v₂).val (idx v₁).isLt (idx v₂).isLt hlt
            · exact (List.pairwise_iff_getElem.mp hL (idx v₂).val (idx v₁).val (idx v₂).isLt (idx v₁).isLt hgt).symm
          exact Set.disjoint_left.mp hd (isFirstStepFrom_edge_mem hfs1) (isFirstStepFrom_edge_mem hfs2)
  let iter : U → ℕ → Option U := fun y n => Nat.rec (some y) (fun _ acc => acc.bind step) n
  have hiter_disj_or_eq : ∀ {b₁ b₂ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (i j : ℕ) (u : U),
      iter ⟨b₁, hadj b₁ hb₁⟩ i = some u →
      iter ⟨b₂, hadj b₂ hb₂⟩ j = some u →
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
        obtain ⟨a, c, hac, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val (by simp [N])
        exact hac (Fin.ext (hiter_disj_or_eq hbB hbB a.val c.val (val a) (hval a) (heq ▸ hval c)).2)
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
  let sidx : V → Fin L.length := fun b => idx (sink b)
  have hsink_inj : Set.InjOn sink B := by
    intro b₁ hb₁ b₂ hb₂ heq
    have h1 := (hch b₁ hb₁).1 (Fin.last (mlen b₁))
    have h2 := (hch b₂ hb₂).1 (Fin.last (mlen b₂))
    dsimp only [sink] at heq
    rw [← heq] at h2
    exact (hiter_disj_or_eq hb₁ hb₂ _ _ (sink b₁) h1 h2).1
  have hfib : ∀ i : Fin L.length, (B.filter (fun b => sidx b = i)).card ≤ 2 := by
    intro i
    have hsub : (B.filter (fun b => sidx b = i)).image (fun b => (sink b).val) ⊆
        {(L[i.val]).fst, (L[i.val]).snd} := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      rcases Finset.mem_filter.mp hb with ⟨_, hbi⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hend := hidx (sink b)
      have hget : L[(sidx b).val] = L[i.val] := by
        have hval : (sidx b).val = i.val := congrArg Fin.val hbi
        simp only [hval]
      change (sink b).val = (L[(sidx b).val]).fst ∨ (sink b).val = (L[(sidx b).val]).snd at hend
      rwa [hget] at hend
    have hval_inj : Set.InjOn (fun b => (sink b).val) (B.filter (fun b => sidx b = i)) := by
      intro b₁ hb₁ b₂ hb₂ heq
      exact hsink_inj (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1 (Subtype.ext heq)
    calc (B.filter (fun b => sidx b = i)).card
        = ((B.filter (fun b => sidx b = i)).image (fun b => (sink b).val)).card :=
          (Finset.card_image_of_injOn hval_inj).symm
      _ ≤ ({(L[i.val]).fst, (L[i.val]).snd} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have hp_not_sink : ∀ b ∈ B, p ∉ (L[sidx b]).walk.support := by
    intro b hbB
    have hnone := (hch b hbB).2
    rcases hstep (sink b) with ⟨_, hnot_p⟩ | ⟨_, hsome, _⟩
    · exact hnot_p
    · rw [hsome] at hnone; cases hnone
  -- Define the conflict matching `M x y := x ∈ B ∧ y ∈ B ∧ x ≠ y ∧ sidx x = sidx y`!
  let M : V → V → Prop := fun x y => x ∈ B ∧ y ∈ B ∧ x ≠ y ∧ sidx x = sidx y
  have hM : IsMatchingOn B M := by
    refine ⟨fun x y h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩,
            fun x h => h.2.2.1 rfl,
            fun x y h => ⟨h.1, h.2.1⟩, ?_⟩
    intro x y₁ y₂ h1 h2
    by_contra hne
    have h3 : ({x, y₁, y₂} : Finset V) ⊆ B.filter (fun b => sidx b = sidx x) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h1.1, rfl⟩
      · exact Finset.mem_filter.mpr ⟨h1.2.1, h1.2.2.2.symm⟩
      · exact Finset.mem_filter.mpr ⟨h2.2.1, h2.2.2.2.symm⟩
    have hcard3 : ({x, y₁, y₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [h1.2.2.1, h2.2.2.1]
    have hle2 := hfib (sidx x)
    have hle := Finset.card_le_card h3
    omega
  refine ⟨M, hM, ?_⟩
  intro A hA_sub hA_ind
  have hA_inj : Set.InjOn sidx A := by
    intro a ha b hb hab
    by_contra hne
    exact hA_ind a ha b hb ⟨hA_sub ha, hA_sub hb, hne, hab⟩
  have hexec_sub : ∀ (T : List V), T.Nodup → (∀ a ∈ T, a ∈ A) →
      ∃ L₁ : List (PathPiece G),
        ∃ hlen : L₁.length = L.length,
        PairwiseEdgeDisj L₁ ∧
        edgeUnion L₁ = edgeUnion L ∪ {e | ∃ a ∈ T, e = s(p, a)} ∧
        endCount L₁ p = endCount L p + T.length ∧
        (∀ a ∈ T, endCount L₁ a + 1 = endCount L a) ∧
        (∀ v : V, v ≠ p → v ∉ T → endCount L₁ v = endCount L v) ∧
        (∀ a ∈ A, a ∉ T →
          (∀ i : Fin (mlen a + 1), (ch a i).val = (L₁[(idx (ch a i)).val]'(hlen.symm ▸ (idx (ch a i)).isLt)).fst ∨
                                   (ch a i).val = (L₁[(idx (ch a i)).val]'(hlen.symm ▸ (idx (ch a i)).isLt)).snd) ∧
          (∀ i : Fin (mlen a), IsFirstStepFrom (L₁[(idx (ch a i.castSucc)).val]'(hlen.symm ▸ (idx (ch a i.castSucc)).isLt))
                                 p (ch a i.castSucc).val (ch a i.succ).val) ∧
          p ∉ (L₁[(sidx a).val]'(hlen.symm ▸ (sidx a).isLt)).walk.support) := by
    intro T
    induction T with
    | nil =>
      intro _ _
      refine ⟨L, rfl, hL, by ext e; simp, by simp, by simp, fun _ _ _ => rfl, ?_⟩
      intro a haA _
      have haB : a ∈ B := hA_sub haA
      refine ⟨fun i => hidx (ch a i), ?_, hp_not_sink a haB⟩
      intro i
      have hi1 := (hch a haB).1 i.castSucc
      have hi2 := (hch a haB).1 i.succ
      simp only [Fin.val_castSucc] at hi1
      change (iter ⟨a, hadj a haB⟩ i.val).bind step = some (ch a i.succ) at hi2
      rw [hi1, Option.bind_some] at hi2
      rcases hstep (ch a i.castSucc) with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
      · rw [hnone] at hi2; cases hi2
      · rw [hsome] at hi2
        have hw : w = ch a i.succ := Option.some.inj hi2
        rwa [← hw]
    | cons a₀ T ih =>
      intro hnd hTA
      rw [List.nodup_cons] at hnd
      have ha₀A : a₀ ∈ A := hTA a₀ List.mem_cons_self
      have ha₀B : a₀ ∈ B := hA_sub ha₀A
      obtain ⟨L₀, hlen₀, hL₀_disj, hL₀_union, hL₀_ecp, hL₀_ecT, hL₀_ecO, hL₀_rem⟩ :=
        ih hnd.2 (fun a ha => hTA a (List.mem_cons_of_mem _ ha))
      obtain ⟨ha₀_ends, ha₀_steps, ha₀_sink_not⟩ := hL₀_rem a₀ ha₀A hnd.1
      have hch0_eq : (ch a₀ 0).val = a₀ := by
        have h0 := (hch a₀ ha₀B).1 0
        exact congrArg Subtype.val (Option.some.inj h0).symm
      have ha₀_not_L₀ : s(p, (ch a₀ 0).val) ∉ edgeUnion L₀ := by
        rw [hch0_eq, hL₀_union]
        rintro (hm | ⟨a, haT, heq⟩)
        · exact hnot a₀ ha₀B hm
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · subst h; exact hnd.1 haT
          · exact (hadj a (hA_sub (hTA a (List.mem_cons_of_mem _ haT)))).ne h
      let w₀ : Fin (mlen a₀ + 1) → V := fun i => (ch a₀ i).val
      let idx₀ : Fin (mlen a₀ + 1) → Fin L₀.length :=
        fun i => ⟨(idx (ch a₀ i)).val, hlen₀.symm ▸ (idx (ch a₀ i)).isLt⟩
      have hw₀_inj : Function.Injective w₀ := fun i j hij =>
        Fin.ext (hiter_disj_or_eq ha₀B ha₀B i.val j.val (ch a₀ i)
          ((hch a₀ ha₀B).1 i) (Subtype.ext hij ▸ (hch a₀ ha₀B).1 j)).2
      have hadj0 : G.Adj p (w₀ 0) := by dsimp only [w₀]; rw [hch0_eq]; exact hadj a₀ ha₀B
      obtain ⟨L₁, hlen₁, hL₁_disj, hL₁_union, hL₁_ecp, hL₁_eca0, hL₁_ecO, hL₁_unch, hL₁_pres⟩ :=
        absorb_chain_tracking_ec' (mlen a₀) L₀ hL₀_disj p w₀ idx₀
          hw₀_inj (fun i => hU_ne (ch a₀ i)) hadj0
          ha₀_not_L₀ ha₀_ends ha₀_steps ha₀_sink_not
      have hw0_eq : w₀ 0 = a₀ := hch0_eq
      rw [hw0_eq] at hL₁_union hL₁_eca0 hL₁_ecO
      refine ⟨L₁, hlen₁.trans hlen₀, hL₁_disj, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hL₁_union, hL₀_union]
        ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons]
        constructor
        · rintro (rfl | heL | ⟨a, haT, rfl⟩)
          · exact Or.inr ⟨a₀, Or.inl rfl, rfl⟩
          · exact Or.inl heL
          · exact Or.inr ⟨a, Or.inr haT, rfl⟩
        · rintro (heL | ⟨a, rfl | haT, rfl⟩)
          · exact Or.inr (Or.inl heL)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨a, haT, rfl⟩)
      · rw [hL₁_ecp, hL₀_ecp, List.length_cons]; omega
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | haT
        · rw [hL₁_eca0, hL₀_ecO a (hadj a ha₀B).ne.symm hnd.1]
        · have ha_ne : a ≠ a₀ := fun h => hnd.1 (h ▸ haT)
          have ha_nep : a ≠ p := (hadj a (hA_sub (hTA a (List.mem_cons_of_mem _ haT)))).ne.symm
          rw [hL₁_ecO a ha_nep ha_ne, hL₀_ecT a haT]
      · intro v hvp hvnot
        rw [List.mem_cons, not_or] at hvnot
        rw [hL₁_ecO v hvp hvnot.1, hL₀_ecO v hvp hvnot.2]
      · intro a haA ha_not_cons
        rw [List.mem_cons, not_or] at ha_not_cons
        have ha_ne_a₀ : a ≠ a₀ := ha_not_cons.1
        have haB : a ∈ B := hA_sub haA
        obtain ⟨ha_ends, ha_steps, ha_sink_not⟩ := hL₀_rem a haA ha_not_cons.2
        have hdisj_ch : ∀ (i : Fin (mlen a + 1)) (k' : Fin (mlen a₀ + 1)), (ch a i).val ≠ w₀ k' := by
          intro i k' heq
          have := (hiter_disj_or_eq haB ha₀B i.val k'.val (ch a i)
            ((hch a haB).1 i) (Subtype.ext heq ▸ (hch a₀ ha₀B).1 k')).1
          exact ha_ne_a₀ this
        have hsidx_not_in_idx₀ : ∀ k' : Fin (mlen a₀ + 1),
            idx₀ k' ≠ ⟨(sidx a).val, hlen₀.symm ▸ (sidx a).isLt⟩ := by
          intro k' heq
          have heq' : idx (ch a₀ k') = sidx a := Fin.ext (by simpa [idx₀] using congrArg Fin.val heq)
          by_cases hlast : k' = Fin.last (mlen a₀)
          · subst hlast
            exact ha_ne_a₀ (hA_inj haA ha₀A heq'.symm)
          · have hk_lt : k'.val < mlen a₀ :=
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k'.isLt) (fun h => hlast (Fin.ext h))
            have hk1 := (hch a₀ ha₀B).1 k'
            have hk2 := (hch a₀ ha₀B).1 ⟨k'.val + 1, by omega⟩
            change (iter _ k'.val).bind step = some _ at hk2
            rw [hk1, Option.bind_some] at hk2
            rcases hstep (ch a₀ k') with ⟨hnone, _⟩ | ⟨_, _, hfs⟩
            · rw [hnone] at hk2; cases hk2
            · have hp_in : p ∈ (L[(idx (ch a₀ k')).val]).walk.support :=
                Walk.fst_mem_support_of_mem_edges _
                  ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs))
              have hget : L[(idx (ch a₀ k')).val] = L[(sidx a).val] := by
                have hval : (idx (ch a₀ k')).val = (sidx a).val := congrArg Fin.val heq'
                simp only [hval]
              rw [hget] at hp_in
              exact hp_not_sink a haB hp_in
        have hsidx_unch : L₁[(sidx a).val]'((hlen₁.trans hlen₀).symm ▸ (sidx a).isLt) =
            L₀[(sidx a).val]'(hlen₀.symm ▸ (sidx a).isLt) :=
          hL₁_unch ⟨(sidx a).val, hlen₀.symm ▸ (sidx a).isLt⟩ hsidx_not_in_idx₀
        have hstep_ne_sink₀ : ∀ (i : Fin (mlen a)),
            (⟨(idx (ch a i.castSucc)).val, hlen₀.symm ▸ (idx (ch a i.castSucc)).isLt⟩ : Fin L₀.length) ≠
              idx₀ (Fin.last (mlen a₀)) := by
          intro i heq
          have heq' : idx (ch a i.castSucc) = sidx a₀ :=
            Fin.ext (by simpa [idx₀, sidx, sink] using congrArg Fin.val heq)
          have hk1 := (hch a haB).1 i.castSucc
          have hk2 := (hch a haB).1 i.succ
          simp only [Fin.val_castSucc] at hk1
          change (iter _ i.val).bind step = some _ at hk2
          rw [hk1, Option.bind_some] at hk2
          rcases hstep (ch a i.castSucc) with ⟨hnone, _⟩ | ⟨_, _, hfs0⟩
          · rw [hnone] at hk2; cases hk2
          · have hp_in : p ∈ (L[(idx (ch a i.castSucc)).val]).walk.support :=
              Walk.fst_mem_support_of_mem_edges _
                ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs0))
            have hget : L[(idx (ch a i.castSucc)).val] = L[(sidx a₀).val] := by
              have hval : (idx (ch a i.castSucc)).val = (sidx a₀).val := congrArg Fin.val heq'
              simp only [hval]
            rw [hget] at hp_in
            exact hp_not_sink a₀ ha₀B hp_in
        refine ⟨?_, ?_, ?_⟩
        · intro i
          by_cases hlast : i = Fin.last (mlen a)
          · subst hlast
            have h1 := ha_ends (Fin.last (mlen a))
            change (sink a).val = (L₀[(sidx a).val]'(hlen₀.symm ▸ (sidx a).isLt)).fst ∨
                   (sink a).val = (L₀[(sidx a).val]'(hlen₀.symm ▸ (sidx a).isLt)).snd at h1
            change (sink a).val = (L₁[(sidx a).val]'((hlen₁.trans hlen₀).symm ▸ (sidx a).isLt)).fst ∨
                   (sink a).val = (L₁[(sidx a).val]'((hlen₁.trans hlen₀).symm ▸ (sidx a).isLt)).snd
            rw [hsidx_unch]; exact h1
          · have hi_lt : i.val < mlen a :=
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hlast (Fin.ext h))
            let i' : Fin (mlen a) := ⟨i.val, hi_lt⟩
            have hi_eq : i = i'.castSucc := Fin.ext rfl
            rw [hi_eq]
            exact (hL₁_pres ⟨(idx (ch a i'.castSucc)).val, hlen₀.symm ▸ (idx (ch a i'.castSucc)).isLt⟩
              (ch a i'.castSucc).val (ch a i'.succ).val (hstep_ne_sink₀ i') (hdisj_ch i'.castSucc)
              (ha_ends i'.castSucc) (ha_steps i')).1
        · intro i
          exact (hL₁_pres ⟨(idx (ch a i.castSucc)).val, hlen₀.symm ▸ (idx (ch a i.castSucc)).isLt⟩
            (ch a i.castSucc).val (ch a i.succ).val (hstep_ne_sink₀ i) (hdisj_ch i.castSucc)
            (ha_ends i.castSucc) (ha_steps i)).2
        · rw [hsidx_unch]; exact ha_sink_not
  obtain ⟨L₁, hlen₁, hL₁_disj, hL₁_union, hL₁_ecp, hL₁_ecA, hL₁_ecO, _⟩ :=
    hexec_sub A.toList (Finset.nodup_toList A) (fun a ha => (Finset.mem_toList).mp ha)
  refine ⟨L₁, hlen₁, hL₁_disj, ?_, ?_, ?_, ?_⟩
  · rw [hL₁_union]; ext e; simp [Finset.mem_toList]
  · rw [hL₁_ecp, Finset.length_toList]
  · intro a ha; exact hL₁_ecA a (Finset.mem_toList.mpr ha)
  · intro v hvp hvA; exact hL₁_ecO v hvp (by simpa [Finset.mem_toList] using hvA)

/- ## 3. Star-Deletion Degrees, Phase-2 Absorption, & Main `HasCleanPair` / `PTree` Theorems -/

private lemma degree_delStar' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V) (B : Finset V) (hadj : ∀ w ∈ B, G.Adj p w)
    [DecidableRel (delEdges G {e | ∃ w ∈ B, e = s(p, w)}).Adj] :
    (delEdges G {e | ∃ w ∈ B, e = s(p, w)}).degree p + B.card = G.degree p ∧
    (∀ w ∈ B, (delEdges G {e | ∃ w ∈ B, e = s(p, w)}).degree w + 1 = G.degree w) ∧
    (∀ v : V, v ≠ p → v ∉ B → (delEdges G {e | ∃ w ∈ B, e = s(p, w)}).degree v = G.degree v) := by
  let S : Set (Sym2 V) := {e | ∃ w ∈ B, e = s(p, w)}
  let H := delEdges G S
  have hB_sub : B ⊆ G.neighborFinset p := fun w hw => (mem_neighborFinset G p w).mpr (hadj w hw)
  have hHp : H.neighborFinset p = G.neighborFinset p \ B := by
    ext z
    rw [mem_neighborFinset, Finset.mem_sdiff, mem_neighborFinset]
    change (G.Adj p z ∧ s(p, z) ∉ S) ↔ G.Adj p z ∧ z ∉ B
    constructor
    · rintro ⟨hpz, hnot⟩; exact ⟨hpz, fun hzB => hnot ⟨z, hzB, rfl⟩⟩
    · rintro ⟨hpz, hzB⟩; refine ⟨hpz, ?_⟩
      rintro ⟨w, hwB, heq⟩
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hzB hwB
      · exact (hadj w hwB).ne h1
  refine ⟨?_, ?_, ?_⟩
  · change H.degree p + B.card = G.degree p
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hHp,
      Finset.card_sdiff_add_card_eq_card hB_sub]
  · intro w hwB
    change H.degree w + 1 = G.degree w
    have hHw : H.neighborFinset w = (G.neighborFinset w).erase p := by
      ext z
      rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
      change (G.Adj w z ∧ s(w, z) ∉ S) ↔ z ≠ p ∧ G.Adj w z
      constructor
      · rintro ⟨hwz, hnot⟩
        refine ⟨?_, hwz⟩; rintro rfl; exact hnot ⟨w, hwB, Sym2.eq_swap⟩
      · rintro ⟨hzp, hwz⟩
        refine ⟨hwz, ?_⟩
        rintro ⟨w', hw'B, heq⟩
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨hwp, _⟩ | ⟨_, hzp'⟩
        · exact (hadj w hwB).ne hwp.symm
        · exact hzp hzp'
    have hp_in : p ∈ G.neighborFinset w := (mem_neighborFinset G w p).mpr (hadj w hwB).symm
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hHw,
      Finset.card_erase_of_mem hp_in]
    have hpos : 0 < (G.neighborFinset w).card := Finset.card_pos.mpr ⟨p, hp_in⟩
    omega
  · intro v hvp hvB
    change H.degree v = G.degree v
    have hHv : H.neighborFinset v = G.neighborFinset v := by
      ext z
      rw [mem_neighborFinset, mem_neighborFinset]
      change (G.Adj v z ∧ s(v, z) ∉ S) ↔ G.Adj v z
      constructor
      · exact fun h => h.1
      · intro hvz
        refine ⟨hvz, ?_⟩
        rintro ⟨w, hwB, heq⟩
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hvp h1
        · exact hvB (h1 ▸ hwB)
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hHv]

private lemma phase2_absorb_deferred' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hind : IsEvenIndepSet G)
    (p : V) (D : Finset V)
    (hD_adj : ∀ w ∈ D, G.Adj p w)
    (hD_ev : ∀ w ∈ D, Even (G.degree w))
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (hD_not : ∀ w ∈ D, s(p, w) ∉ edgeUnion L)
    (hL_p : endCount L p = D.card + 1)
    (hL_D : ∀ w ∈ D, endCount L w = 1)
    (hL_odd : ∀ u : V, u ≠ p → Odd (G.degree u) → endCount L u = 1) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = edgeUnion L ∪ {e | ∃ w ∈ D, e = s(p, w)} ∧
      endCount L' p = 1 ∧
      (∀ w ∈ D, endCount L' w = 2) ∧
      (∀ v : V, v ≠ p → v ∉ D → endCount L' v = endCount L v) := by
  induction D using Finset.induction_on generalizing L with
  | empty =>
    refine ⟨L, rfl, hL, by ext e; simp, by simpa using hL_p, by simp, fun _ _ _ => rfl⟩
  | insert w₀ s hw₀s ih =>
    have hw₀_adj : G.Adj p w₀ := hD_adj w₀ (Finset.mem_insert_self w₀ s)
    have hw₀_ev : Even (G.degree w₀) := hD_ev w₀ (Finset.mem_insert_self w₀ s)
    have hw₀_not : s(w₀, p) ∉ edgeUnion L := by
      rw [Sym2.eq_swap]; exact hD_not w₀ (Finset.mem_insert_self w₀ s)
    have hp_pos : 1 ≤ endCount L p := by rw [hL_p]; omega
    have hnb_pos : ∀ u : V, s(w₀, u) ∈ edgeUnion L → 1 ≤ endCount L u := by
      intro u hu
      have hw₀u : G.Adj w₀ u := adj_of_edgeUnion' hu
      by_cases hup : u = p
      · rwa [hup]
      · have hu_odd : Odd (G.degree u) := hind w₀ u hw₀u hw₀_ev
        rw [hL_odd u hup hu_odd]
    obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_union, hL₁_w0, hL₁_p, hL₁_other⟩ :=
      local_absorb_uncovered_edge L hL w₀ p hw₀_adj.symm hw₀_not hp_pos hnb_pos
    have hcard_ins : (insert w₀ s).card = s.card + 1 := Finset.card_insert_of_notMem hw₀s
    have hL₁_p_eq : endCount L₁ p = s.card + 1 := by omega
    have hL₁_w0_eq : endCount L₁ w₀ = 2 := by
      have := hL_D w₀ (Finset.mem_insert_self w₀ s); omega
    have hs_not : ∀ w ∈ s, s(p, w) ∉ edgeUnion L₁ := by
      intro w hws
      rw [hL₁_union]
      rintro (heq | hm)
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨hpw0, _⟩ | ⟨_, hww0⟩
        · exact hw₀_adj.ne hpw0
        · exact hw₀s (hww0 ▸ hws)
      · exact hD_not w (Finset.mem_insert_of_mem hws) hm
    have hs_ec : ∀ w ∈ s, endCount L₁ w = 1 := by
      intro w hws
      have hww0 : w ≠ w₀ := fun h => hw₀s (h ▸ hws)
      have hwp : w ≠ p := (hD_adj w (Finset.mem_insert_of_mem hws)).ne.symm
      rw [hL₁_other w hww0 hwp]; exact hL_D w (Finset.mem_insert_of_mem hws)
    have hL₁_odd : ∀ u : V, u ≠ p → Odd (G.degree u) → endCount L₁ u = 1 := by
      intro u hup hu_odd
      have huw0 : u ≠ w₀ := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ hw₀_ev)
      rw [hL₁_other u huw0 hup]; exact hL_odd u hup hu_odd
    obtain ⟨L', hL'_len, hL'_disj, hL'_union, hL'_p, hL'_s, hL'_other⟩ :=
      ih (fun w hw => hD_adj w (Finset.mem_insert_of_mem hw))
         (fun w hw => hD_ev w (Finset.mem_insert_of_mem hw))
         L₁ hL₁_disj hs_not hL₁_p_eq hs_ec hL₁_odd
    refine ⟨L', hL'_len.trans hL₁_len, hL'_disj, ?_, hL'_p, ?_, ?_⟩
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
    · intro v hvp hvnot
      have hvw0 : v ≠ w₀ := fun h => hvnot (h ▸ Finset.mem_insert_self w₀ s)
      have hvs : v ∉ s := fun h => hvnot (Finset.mem_insert_of_mem h)
      rw [hL'_other v hvp hvs, hL₁_other v hvw0 hvp]

private lemma endCount_zero_of_deg_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : List (PathPiece G)} {v : V}
    (hv : G.degree v = 0) : endCount L v = 0 := by
  unfold endCount
  rw [List.countP_eq_zero]
  intro P _
  simp only [decide_eq_true_eq, not_or]
  rcases P with ⟨a, b, w, _, hne⟩
  dsimp only
  constructor
  · rintro rfl
    cases w with
    | nil => exact hne rfl
    | cons hadj _ => have := deg_pos_of_adj' hadj; omega
  · rintro rfl
    cases hw : w.reverse with
    | nil =>
      have hlen := congrArg Walk.length hw
      rw [Walk.length_reverse] at hlen
      cases w with
      | nil => exact hne rfl
      | cons _ _ => simp at hlen
    | cons hadj _ => have := deg_pos_of_adj' hadj; omega

/-- Helper: map `L_H` from `H = delEdges G (star p Ep)` into `G`, execute Phase 1 on `A` and
Phase 2 on `Ep \ A`, and track `evenSupport` EXACTLY:
`evenSupport G L_G = (evenSupport H L_H \ {p}) ∪ (Ep \ A)`! -/
private lemma lift_one_clean_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hind : IsEvenIndepSet G) (p : V) (hp_odd : Odd (G.degree p))
    (Ep : Finset V) (hEp_def : Ep = Finset.univ.filter (fun w : V => G.Adj p w ∧ Even (G.degree w)))
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH_def : H = delEdges G {e | ∃ w ∈ Ep, e = s(p, w)})
    (hdeg_Ep : ∀ w ∈ Ep, H.degree w + 1 = G.degree w)
    (hdeg_other : ∀ v : V, v ≠ p → v ∉ Ep → H.degree v = G.degree v)
    (L_H : List (PathPiece H)) (hclean_H : IsCleanDecomp H L_H)
    (A : Finset V) (hA_sub : A ⊆ Ep)
    (hL_p_bal : endCount L_H p + A.card = (Ep \ A).card + 1)
    (L₁ : List (PathPiece G))
    (hL₁_disj : PairwiseEdgeDisj L₁)
    (hL₁_union : edgeUnion L₁ =
      edgeUnion (L_H.map (PathPiece.map (homLe (hH_def ▸ delEdges_le G _))
        (homLe_injective (hH_def ▸ delEdges_le G _)))) ∪ {e | ∃ a ∈ A, e = s(p, a)})
    (hL₁_ecp : endCount L₁ p = endCount L_H p + A.card)
    (hL₁_ecA : ∀ a ∈ A, endCount L₁ a + 1 = endCount L_H a)
    (hL₁_ecO : ∀ v : V, v ≠ p → v ∉ A → endCount L₁ v = endCount L_H v) :
    ∃ L_G : List (PathPiece G),
      IsCleanDecomp G L_G ∧
      ∀ v : V, v ∈ evenSupport G L_G ↔
        (v ∈ Ep ∧ v ∉ A) ∨ (v ∉ Ep ∧ v ≠ p ∧ v ∈ evenSupport H L_H) := by
  have hEp_adj : ∀ w ∈ Ep, G.Adj p w := fun w hw => by rw [hEp_def] at hw; exact (Finset.mem_filter.mp hw).2.1
  have hEp_ev : ∀ w ∈ Ep, Even (G.degree w) := fun w hw => by rw [hEp_def] at hw; exact (Finset.mem_filter.mp hw).2.2
  have hH_le : H ≤ G := hH_def ▸ delEdges_le G _
  have hH_odd_Ep : ∀ w ∈ Ep, Odd (H.degree w) := by
    intro w hw
    have hdw := hdeg_Ep w hw
    rcases hEp_ev w hw with ⟨r, hr⟩
    have hpos : 1 ≤ G.degree w := deg_pos_of_adj' (hEp_adj w hw).symm
    exact ⟨r - 1, by omega⟩
  let L := L_H.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
  have hL_union : edgeUnion L = H.edgeSet := by
    rw [edgeUnion_map, hclean_H.1.2]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with | _ a b => exact he'
    · intro he
      induction e using Sym2.ind with
      | _ a b => exact ⟨s(a, b), he, by simp [homLe]⟩
  have hEp_not_L : ∀ w ∈ Ep, s(p, w) ∉ edgeUnion L := by
    intro w hw hm
    rw [hL_union, hH_def] at hm
    exact hm.2 ⟨w, hw, rfl⟩
  let D := Ep \ A
  have hL₁_p_exact : endCount L₁ p = D.card + 1 := by rw [hL₁_ecp]; exact hL_p_bal
  have hD_not_L₁ : ∀ w ∈ D, s(p, w) ∉ edgeUnion L₁ := by
    intro w hwD
    have hwEp : w ∈ Ep := (Finset.mem_sdiff.mp hwD).1
    have hwA : w ∉ A := (Finset.mem_sdiff.mp hwD).2
    rw [hL₁_union]
    rintro (hm | ⟨a, haA, heq⟩)
    · exact hEp_not_L w hwEp hm
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, hwa⟩ | ⟨hpa, _⟩
      · exact hwA (hwa ▸ haA)
      · exact (hEp_adj a (hA_sub haA)).ne hpa
  have hL₁_D : ∀ w ∈ D, endCount L₁ w = 1 := by
    intro w hwD
    have hwEp : w ∈ Ep := (Finset.mem_sdiff.mp hwD).1
    have hwA : w ∉ A := (Finset.mem_sdiff.mp hwD).2
    rw [hL₁_ecO w (hEp_adj w hwEp).ne.symm hwA]
    exact hclean_H.2.1 w (hH_odd_Ep w hwEp)
  have hL₁_odd : ∀ u : V, u ≠ p → Odd (G.degree u) → endCount L₁ u = 1 := by
    intro u hup hu_odd
    have huEp : u ∉ Ep := fun hu => (Nat.not_even_iff_odd.mpr hu_odd) (hEp_ev u hu)
    have huA : u ∉ A := fun hu => huEp (hA_sub hu)
    rw [hL₁_ecO u hup huA]
    exact hclean_H.2.1 u (by rwa [hdeg_other u hup huEp])
  obtain ⟨L₂, _, hL₂_disj, hL₂_union, hL₂_ecp, hL₂_ecD, hL₂_ecO⟩ :=
    phase2_absorb_deferred' G hind p D
      (fun w hw => hEp_adj w (Finset.mem_sdiff.mp hw).1)
      (fun w hw => hEp_ev w (Finset.mem_sdiff.mp hw).1)
      L₁ hL₁_disj hD_not_L₁ hL₁_p_exact hL₁_D hL₁_odd
  have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
    rw [hL₂_union, hL₁_union, hL_union, hH_def]
    ext e
    simp only [Set.mem_union, Set.mem_ofPred_eq, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro ((⟨heG, _⟩ | ⟨a, haA, rfl⟩) | ⟨w, hwD, rfl⟩)
      · exact heG
      · exact hEp_adj a (hA_sub haA)
      · exact hEp_adj w (Finset.mem_sdiff.mp hwD).1
    · intro heG
      by_cases heS : ∃ w ∈ Ep, e = s(p, w)
      · rcases heS with ⟨w, hwEp, rfl⟩
        by_cases hwA : w ∈ A
        · exact Or.inl (Or.inr ⟨w, hwA, rfl⟩)
        · exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwEp, hwA⟩, rfl⟩
      · exact Or.inl (Or.inl ⟨heG, heS⟩)
  have hclean_G : IsCleanDecomp G L₂ := by
    refine ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩
    · intro v hv_odd
      by_cases hvp : v = p
      · subst hvp; exact hL₂_ecp
      · have hvEp : v ∉ Ep := fun hv => (Nat.not_even_iff_odd.mpr hv_odd) (hEp_ev v hv)
        have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
        rw [hL₂_ecO v hvp hvD]
        exact hL₁_odd v hvp hv_odd
    · intro v hv_ev
      have hvp : v ≠ p := fun h => (Nat.not_even_iff_odd.mpr hp_odd) (h ▸ hv_ev)
      by_cases hvEp : v ∈ Ep
      · by_cases hvA : v ∈ A
        · left
          have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
          rw [hL₂_ecO v hvp hvD]
          have h1 := hL₁_ecA v hvA
          have h2 : endCount L_H v = 1 := hclean_H.2.1 v (hH_odd_Ep v hvEp)
          omega
        · right
          exact hL₂_ecD v (Finset.mem_sdiff.mpr ⟨hvEp, hvA⟩)
      · have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
        have hvA : v ∉ A := fun hv => hvEp (hA_sub hv)
        rw [hL₂_ecO v hvp hvD, hL₁_ecO v hvp hvA]
        exact hclean_H.2.2 v (by rwa [hdeg_other v hvp hvEp])
  refine ⟨L₂, hclean_G, ?_⟩
  intro v
  rw [mem_evenSupport, mem_evenSupport]
  constructor
  · rintro ⟨hv_ev, hvec2⟩
    have hvp : v ≠ p := fun h => (Nat.not_even_iff_odd.mpr hp_odd) (h ▸ hv_ev)
    by_cases hvEp : v ∈ Ep
    · left
      refine ⟨hvEp, fun hvA => ?_⟩
      have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
      rw [hL₂_ecO v hvp hvD] at hvec2
      have h1 := hL₁_ecA v hvA
      have h2 : endCount L_H v = 1 := hclean_H.2.1 v (hH_odd_Ep v hvEp)
      omega
    · right
      have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
      have hvA : v ∉ A := fun hv => hvEp (hA_sub hv)
      rw [hL₂_ecO v hvp hvD, hL₁_ecO v hvp hvA] at hvec2
      exact ⟨hvEp, hvp, by rwa [hdeg_other v hvp hvEp], hvec2⟩
  · rintro (⟨hvEp, hvA⟩ | ⟨hvEp, hvp, hv_evH, hvecH⟩)
    · exact ⟨hEp_ev v hvEp, hL₂_ecD v (Finset.mem_sdiff.mpr ⟨hvEp, hvA⟩)⟩
    · have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
      have hvA : v ∉ A := fun hv => hvEp (hA_sub hv)
      refine ⟨by rwa [← hdeg_other v hvp hvEp], ?_⟩
      rw [hL₂_ecO v hvp hvD, hL₁_ecO v hvp hvA]
      exact hvecH

/-- **Theorem 2 (`hasCleanPair_of_isEvenIndepSet`):**
EVERY finite simple graph `G : SimpleGraph V` (connected or disconnected, ARBITRARY maximum
degree `Δ`!) whose even-degree vertices form an independent set (`IsEvenIndepSet G`) satisfies
**`HasCleanPair G`**! -/
theorem hasCleanPair_of_isEvenIndepSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hind : IsEvenIndepSet G) :
    HasCleanPair G := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → IsEvenIndepSet G → HasCleanPair G from
    this G.edgeFinset.card G rfl hind
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hind
    by_cases hcase0 : ∀ v : V, Even (G.degree v) → G.degree v = 0
    · obtain ⟨L, hclean, _⟩ := pyber_1996_clean_indep G hind
      have hemp : evenSupport G L = ∅ := by
        ext v; simp only [mem_evenSupport, Finset.notMem_empty, iff_false, not_and]
        intro hev h2
        have h0 := endCount_zero_of_deg_zero (L := L) (hcase0 v hev)
        omega
      exact ⟨L, L, hclean, hclean, by simp [hemp]⟩
    push Not at hcase0
    obtain ⟨w₀, hw₀_ev, hw₀_ne0⟩ := hcase0
    have hw₀_pos : 0 < (G.neighborFinset w₀).card := by
      rw [G.card_neighborFinset_eq_degree]; omega
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hw₀_pos
    have hpw₀ : G.Adj p w₀ := ((mem_neighborFinset G w₀ p).mp hp_mem).symm
    have hp_odd : Odd (G.degree p) := hind w₀ p hpw₀.symm hw₀_ev
    let Ep : Finset V := Finset.univ.filter (fun w : V => G.Adj p w ∧ Even (G.degree w))
    have hw₀_Ep : w₀ ∈ Ep := Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hpw₀, hw₀_ev⟩
    have hEp_adj : ∀ w ∈ Ep, G.Adj p w := fun w hw => (Finset.mem_filter.mp hw).2.1
    have hEp_ev : ∀ w ∈ Ep, Even (G.degree w) := fun w hw => (Finset.mem_filter.mp hw).2.2
    let t := Ep.card
    let S : Set (Sym2 V) := {e | ∃ w ∈ Ep, e = s(p, w)}
    let H := delEdges G S
    have hH_le : H ≤ G := delEdges_le G S
    have hH_lt : H.edgeFinset.card < m := by
      rw [← hm]
      exact Finset.card_lt_card (by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨s(p, w₀), (SimpleGraph.mem_edgeFinset).mpr hpw₀, ?_⟩
          rw [SimpleGraph.mem_edgeFinset]; intro h; exact h.2 ⟨w₀, hw₀_Ep, rfl⟩
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          induction e using Sym2.ind with | _ a b => exact hH_le he)
    obtain ⟨hdeg_p, hdeg_Ep, hdeg_other⟩ := degree_delStar' G p Ep hEp_adj
    change H.degree p + t = G.degree p at hdeg_p
    change ∀ w ∈ Ep, H.degree w + 1 = G.degree w at hdeg_Ep
    change ∀ v : V, v ≠ p → v ∉ Ep → H.degree v = G.degree v at hdeg_other
    have hH_odd_Ep : ∀ w ∈ Ep, Odd (H.degree w) := by
      intro w hw
      have hdw := hdeg_Ep w hw
      rcases hEp_ev w hw with ⟨r, hr⟩
      have hpos : 1 ≤ G.degree w := deg_pos_of_adj' (hEp_adj w hw).symm
      exact ⟨r - 1, by omega⟩
    have hH_ind : IsEvenIndepSet H := by
      intro u v huv hev_u
      have huv_G : G.Adj u v := hH_le huv
      have huv_notS : s(u, v) ∉ S := huv.2
      have hu_notEp : u ∉ Ep := fun huEp => (Nat.not_even_iff_odd.mpr (hH_odd_Ep u huEp)) hev_u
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
        · subst hvp; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv_G.symm, hu_ev_G⟩) hu_notEp
        · rwa [hdeg_other v hvp hv_notEp]
    -- Apply IH to `H`: obtain TWO clean decompositions `(L_H₁, L_H₂)` with disjoint even supports!
    obtain ⟨L_H₁, L_H₂, hclean_H₁, hclean_H₂, hdisj_H⟩ := ih H.edgeFinset.card hH_lt H rfl hH_ind
    -- Map both into `G` and extract their two Phase-1 conflict matchings `M₁, M₂` on `Ep`!
    let mapH : List (PathPiece H) → List (PathPiece G) :=
      List.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
    have hmap_props : ∀ (L_H : List (PathPiece H)), IsCleanDecomp H L_H →
        PairwiseEdgeDisj (mapH L_H) ∧
        (∀ w ∈ Ep, s(p, w) ∉ edgeUnion (mapH L_H)) ∧
        (∀ v : V, G.Adj p v → 1 ≤ endCount (mapH L_H) v) ∧
        (∀ v : V, endCount (mapH L_H) v = endCount L_H v) := by
      intro L_H hclean_H
      have hec : ∀ v : V, endCount (mapH L_H) v = endCount L_H v := fun v =>
        endCount_map_apply (homLe hH_le) (homLe_injective hH_le) L_H v
      have hunion : edgeUnion (mapH L_H) = H.edgeSet := by
        rw [edgeUnion_map, hclean_H.1.2]
        ext e; simp only [Set.mem_image]
        constructor
        · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact he'
        · intro he; induction e using Sym2.ind with | _ a b => exact ⟨s(a, b), he, by simp [homLe]⟩
      refine ⟨hclean_H.1.1.map _ _, ?_, ?_, hec⟩
      · intro w hw hm; rw [hunion] at hm; exact hm.2 ⟨w, hw, rfl⟩
      · intro v hpv
        rw [hec v]
        by_cases hvEp : v ∈ Ep
        · rw [hclean_H.2.1 v (hH_odd_Ep v hvEp)]
        · have hv_odd_G : Odd (G.degree v) := by
            rw [← Nat.not_even_iff_odd]; intro hev
            exact hvEp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpv, hev⟩)
          have hv_odd_H : Odd (H.degree v) := by rwa [hdeg_other v hpv.ne.symm hvEp]
          rw [hclean_H.2.1 v hv_odd_H]
    obtain ⟨hdisj1, hnot1, hpos1, hec1⟩ := hmap_props L_H₁ hclean_H₁
    obtain ⟨hdisj2, hnot2, hpos2, hec2⟩ := hmap_props L_H₂ hclean_H₂
    obtain ⟨M₁, hM₁, hexec1⟩ := phase1_matching_exec (mapH L_H₁) hdisj1 p Ep hEp_adj hnot1 hpos1
    obtain ⟨M₂, hM₂, hexec2⟩ := phase1_matching_exec (mapH L_H₂) hdisj2 p Ep hEp_adj hnot2 hpos2
    -- Target Phase-1 sizes `k₁, k₂` for `L_H₁` and `L_H₂`!
    let k₁ : ℕ := if Even t then t / 2 else if endCount L_H₁ p = 0 then t / 2 + 1 else t / 2
    let k₂ : ℕ := if Even t then t / 2 else if endCount L_H₂ p = 0 then t / 2 + 1 else t / 2
    have hec_p_cases : ∀ (L_H : List (PathPiece H)), IsCleanDecomp H L_H →
        (Even t ∧ endCount L_H p = 1) ∨
        (Odd t ∧ (endCount L_H p = 0 ∨ endCount L_H p = 2)) := by
      intro L_H hclean_H
      by_cases hevt : Even t
      · left
        have hp_odd_H : Odd (H.degree p) := by
          rcases hp_odd with ⟨r, hr⟩; rcases hevt with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
        exact ⟨hevt, hclean_H.2.1 p hp_odd_H⟩
      · right
        have hoddt : Odd t := Nat.not_even_iff_odd.mp hevt
        have hp_ev_H : Even (H.degree p) := by
          rcases hp_odd with ⟨r, hr⟩; rcases hoddt with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
        exact ⟨hoddt, hclean_H.2.2 p hp_ev_H⟩
    -- KEY DISJOINTNESS CHECK: when `t` is odd, `p` CANNOT have `endCount = 2` in BOTH `L_H₁` and `L_H₂`!
    have hnot_both_two : Odd t → ¬(endCount L_H₁ p = 2 ∧ endCount L_H₂ p = 2) := by
      intro hoddt ⟨h1, h2⟩
      have hp_ev_H : Even (H.degree p) := by
        rcases hp_odd with ⟨r, hr⟩; rcases hoddt with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
      exact Finset.disjoint_left.mp hdisj_H
        (mem_evenSupport.mpr ⟨hp_ev_H, h1⟩) (mem_evenSupport.mpr ⟨hp_ev_H, h2⟩)
    have hsum_k : Ep.card ≤ k₁ + k₂ := by
      dsimp only [k₁, k₂, t]
      rcases hec_p_cases L_H₁ hclean_H₁ with ⟨hevt, _⟩ | ⟨hoddt, h1 | h1⟩
      · rw [if_pos hevt, if_pos hevt]; rcases hevt with ⟨s, hs⟩; omega
      · have hnevt : ¬Even Ep.card := Nat.not_even_iff_odd.mpr hoddt
        rw [if_neg hnevt, if_neg hnevt, if_pos h1]
        split_ifs <;> (rcases hoddt with ⟨s, hs⟩; omega)
      · have hnevt : ¬Even Ep.card := Nat.not_even_iff_odd.mpr hoddt
        rcases hec_p_cases L_H₂ hclean_H₂ with ⟨hevt, _⟩ | ⟨_, h2 | h2⟩
        · exact absurd hevt hnevt
        · rw [if_neg hnevt, if_neg hnevt, if_neg (by omega), if_pos h2]
          rcases hoddt with ⟨s, hs⟩; omega
        · exact absurd ⟨h1, h2⟩ (hnot_both_two hoddt)
    have hk₁_le : k₁ ≤ Ep.card - Ep.card / 2 := by
      dsimp only [k₁, t]; split_ifs with hevt _
      · rcases hevt with ⟨s, hs⟩; omega
      · rcases Nat.not_even_iff_odd.mp hevt with ⟨s, hs⟩; omega
      · omega
    have hk₂_le : k₂ ≤ Ep.card - Ep.card / 2 := by
      dsimp only [k₂, t]; split_ifs with hevt _
      · rcases hevt with ⟨s, hs⟩; omega
      · rcases Nat.not_even_iff_odd.mp hevt with ⟨s, hs⟩; omega
      · omega
    -- Apply our Union-of-Two-Matchings Independent Cover Theorem!
    obtain ⟨A₁, A₂, hA1_sub, hA2_sub, hA1_card, hA2_card, hA1_ind, hA2_ind, hA_cover⟩ :=
      exists_indep_cover_of_two_matchings Ep M₁ M₂ hM₁ hM₂ k₁ k₂ hsum_k hk₁_le hk₂_le
    -- Execute Phase 1 + Phase 2 for BOTH `L_H₁` (on `A₁`) and `L_H₂` (on `A₂`)!
    obtain ⟨L₁_p1, _, hL1p1_disj, hL1p1_union, hL1p1_ecp, hL1p1_ecA, hL1p1_ecO⟩ :=
      hexec1 A₁ hA1_sub hA1_ind
    obtain ⟨L₂_p1, _, hL2p1_disj, hL2p1_union, hL2p1_ecp, hL2p1_ecA, hL2p1_ecO⟩ :=
      hexec2 A₂ hA2_sub hA2_ind
    have hbal1 : endCount L_H₁ p + A₁.card = (Ep \ A₁).card + 1 := by
      have hcard := Finset.card_sdiff_add_card_eq_card hA1_sub
      rw [hA1_card] at hcard ⊢; dsimp only [k₁, t] at hcard ⊢
      rcases hec_p_cases L_H₁ hclean_H₁ with ⟨hevt, hp1⟩ | ⟨hoddt, hp0 | hp2⟩
      · rw [if_pos hevt] at hcard ⊢; rcases hevt with ⟨s, hs⟩; omega
      · have hnevt : ¬Even Ep.card := Nat.not_even_iff_odd.mpr hoddt
        rw [if_neg hnevt, if_pos hp0] at hcard ⊢; rcases hoddt with ⟨s, hs⟩; omega
      · have hnevt : ¬Even Ep.card := Nat.not_even_iff_odd.mpr hoddt
        rw [if_neg hnevt, if_neg (by omega)] at hcard ⊢; rcases hoddt with ⟨s, hs⟩; omega
    have hbal2 : endCount L_H₂ p + A₂.card = (Ep \ A₂).card + 1 := by
      have hcard := Finset.card_sdiff_add_card_eq_card hA2_sub
      rw [hA2_card] at hcard ⊢; dsimp only [k₂, t] at hcard ⊢
      rcases hec_p_cases L_H₂ hclean_H₂ with ⟨hevt, hp1⟩ | ⟨hoddt, hp0 | hp2⟩
      · rw [if_pos hevt] at hcard ⊢; rcases hevt with ⟨s, hs⟩; omega
      · have hnevt : ¬Even Ep.card := Nat.not_even_iff_odd.mpr hoddt
        rw [if_neg hnevt, if_pos hp0] at hcard ⊢; rcases hoddt with ⟨s, hs⟩; omega
      · have hnevt : ¬Even Ep.card := Nat.not_even_iff_odd.mpr hoddt
        rw [if_neg hnevt, if_neg (by omega)] at hcard ⊢; rcases hoddt with ⟨s, hs⟩; omega
    obtain ⟨L_G₁, hclean_G₁, hsupp₁⟩ := lift_one_clean_of_subset G hind p hp_odd Ep rfl H rfl
      hdeg_Ep hdeg_other L_H₁ hclean_H₁ A₁ hA1_sub hbal1 L₁_p1 hL1p1_disj hL1p1_union
      (by rw [hL1p1_ecp, hec1 p]) (fun a ha => by rw [hL1p1_ecA a ha, hec1 a])
      (fun v hvp hvA => by rw [hL1p1_ecO v hvp hvA, hec1 v])
    obtain ⟨L_G₂, hclean_G₂, hsupp₂⟩ := lift_one_clean_of_subset G hind p hp_odd Ep rfl H rfl
      hdeg_Ep hdeg_other L_H₂ hclean_H₂ A₂ hA2_sub hbal2 L₂_p1 hL2p1_disj hL2p1_union
      (by rw [hL2p1_ecp, hec2 p]) (fun a ha => by rw [hL2p1_ecA a ha, hec2 a])
      (fun v hvp hvA => by rw [hL2p1_ecO v hvp hvA, hec2 v])
    refine ⟨L_G₁, L_G₂, hclean_G₁, hclean_G₂, ?_⟩
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [hsupp₁] at hv1
    rw [hsupp₂] at hv2
    rcases hv1 with ⟨hvEp, hvnotA1⟩ | ⟨hvnotEp, _, hvH1⟩
    · rcases hv2 with ⟨_, hvnotA2⟩ | ⟨hvnotEp, _, _⟩
      · have hvU : v ∈ A₁ ∪ A₂ := by rw [hA_cover]; exact hvEp
        rcases Finset.mem_union.mp hvU with h1 | h2
        · exact hvnotA1 h1
        · exact hvnotA2 h2
      · exact hvnotEp hvEp
    · rcases hv2 with ⟨hvEp, _⟩ | ⟨_, _, hvH2⟩
      · exact hvnotEp hvEp
      · exact Finset.disjoint_left.mp hdisj_H hvH1 hvH2

/-- **Theorem 3 (`pTreeStrong_of_isEvenIndepSet`):**
Every graph `B` (arbitrary `Δ`!) with `IsEvenIndepSet B` and no isolated even vertices satisfies
**`PTreeStrong B`** (`Φ ≤ n - 1 ∧ Ψ ≤ n`)! -/
theorem pTreeStrong_of_isEvenIndepSet {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u)
    (hind : IsEvenIndepSet B) :
    PTreeStrong B :=
  hasCleanPair_implies_pTreeStrong hpos_ev (hasCleanPair_of_isEvenIndepSet B hind)

/-- **Theorem 4 (`pTree_of_isEvenIndepSet`):**
Every graph `B` (arbitrary `Δ`!) with `IsEvenIndepSet B` and no isolated even vertices satisfies
**`PTree B`**! -/
theorem pTree_of_isEvenIndepSet {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u)
    (hind : IsEvenIndepSet B) :
    PTree B :=
  hasCleanPair_implies_pTree hpos_ev (hasCleanPair_of_isEvenIndepSet B hind)

/-- **Theorem 5 (`pTree_of_twoConnected_isEvenIndepSet`):**
Every 2-connected graph `B` (arbitrary `Δ`!) with `IsEvenIndepSet B` satisfies **`PTree B`**! -/
theorem pTree_of_twoConnected_isEvenIndepSet {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hind : IsEvenIndepSet B) :
    PTree B :=
  hasCleanPair_implies_pTree_of_twoConnected h2c (hasCleanPair_of_isEvenIndepSet B hind)

end Erdos583.C1IndepCleanPair
