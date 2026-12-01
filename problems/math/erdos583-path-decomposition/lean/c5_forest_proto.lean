import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace Erdos583.C5ForestProto

/-- Pigeonhole helper: if `C₁ ⊔ C₂ = B` with `C₁.card = C₂.card + 1` and `f` is injective on `C₁`
and `C₂`, then some `x₀ ∈ C₁` has `f x₀ ∉ f '' C₂`, so `f` is injective on `insert x₀ C₂`. -/
lemma exists_insert_injOn_of_card_gt {α β : Type*} [DecidableEq α] [DecidableEq β]
    {C₁ C₂ : Finset α} {f : α → β}
    (hcard : C₂.card < C₁.card)
    (hinj₁ : Set.InjOn f C₁) (hinj₂ : Set.InjOn f C₂) :
    ∃ x₀ ∈ C₁, x₀ ∉ C₂ ∧ Set.InjOn f (insert x₀ C₂ : Finset α) := by
  have hlt : (C₂.image f).card < (C₁.image f).card := by
    rw [Finset.card_image_of_injOn hinj₁, Finset.card_image_of_injOn hinj₂]
    exact hcard
  obtain ⟨y, hy1, hy2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rcases Finset.mem_image.mp hy1 with ⟨x₀, hx₀, rfl⟩
  have hx₀_not : x₀ ∉ C₂ := fun hm => hy2 (Finset.mem_image_of_mem f hm)
  refine ⟨x₀, hx₀, hx₀_not, ?_⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
  rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
  · rfl
  · exfalso; exact hy2 (Finset.mem_image.mpr ⟨b, hb', hab.symm⟩)
  · exfalso; exact hy2 (Finset.mem_image.mpr ⟨a, ha', hab⟩)
  · exact hinj₂ ha' hb' hab

/-- Helper: extract a single closed alternating component `K ⊆ B` (`K.Nonempty`) with a balanced
2-coloring `K = K₁ ⊔ K₂` (`K₁.card = (K.card + 1)/2`, `K₂.card = K.card/2`) closed under both
`f₁`-fibers and `f₂`-fibers, putting any specified `b₀ ∈ B` with unique `f₂`-fiber into `K₁`! -/
private lemma extract_two_fiber_component {α β₁ β₂ : Type*}
    [DecidableEq α] [DecidableEq β₁] [DecidableEq β₂]
    (B : Finset α) (hB : B.Nonempty)
    (f₁ : α → β₁) (hf₁ : ∀ y : β₁, (B.filter (fun x => f₁ x = y)).card ≤ 2)
    (f₂ : α → β₂) (hf₂ : ∀ y : β₂, (B.filter (fun x => f₂ x = y)).card ≤ 2)
    (b_opt : Option α)
    (hb_opt : ∀ b₀, b_opt = some b₀ → b₀ ∈ B ∧ ∀ x ∈ B, f₂ x = f₂ b₀ → x = b₀) :
    ∃ K₁ K₂ : Finset α,
      (K₁ ∪ K₂).Nonempty ∧
      K₁ ∪ K₂ ⊆ B ∧
      Disjoint K₁ K₂ ∧
      K₁.card = ((K₁ ∪ K₂).card + 1) / 2 ∧
      K₂.card = (K₁ ∪ K₂).card / 2 ∧
      Set.InjOn f₁ K₁ ∧ Set.InjOn f₁ K₂ ∧
      Set.InjOn f₂ K₁ ∧ Set.InjOn f₂ K₂ ∧
      (∀ x ∈ K₁ ∪ K₂, ∀ y ∈ B, f₁ y = f₁ x → y ∈ K₁ ∪ K₂) ∧
      (∀ x ∈ K₁ ∪ K₂, ∀ y ∈ B, f₂ y = f₂ x → y ∈ K₁ ∪ K₂) ∧
      (∀ b₀, b_opt = some b₀ → b₀ ∈ K₁) := by
  classical
  -- Uniqueness of mates from fiber size ≤ 2
  have huniq₁ : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, y ≠ x → z ≠ x → f₁ y = f₁ x → f₁ z = f₁ x → y = z := by
    intro x hx y hy z hz hyx hzx hfy hfz
    by_contra hyz
    have hsub : ({x, y, z} : Finset α) ⊆ B.filter (fun u => f₁ u = f₁ x) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_filter]
      rcases hu with rfl | rfl | rfl
      · exact ⟨hx, rfl⟩
      · exact ⟨hy, hfy⟩
      · exact ⟨hz, hfz⟩
    have hcard3 : ({x, y, z} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hzx.symm]),
          Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    have h2 := hf₁ (f₁ x)
    omega
  have huniq₂ : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, y ≠ x → z ≠ x → f₂ y = f₂ x → f₂ z = f₂ x → y = z := by
    intro x hx y hy z hz hyx hzx hfy hfz
    by_contra hyz
    have hsub : ({x, y, z} : Finset α) ⊆ B.filter (fun u => f₂ u = f₂ x) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_filter]
      rcases hu with rfl | rfl | rfl
      · exact ⟨hx, rfl⟩
      · exact ⟨hy, hfy⟩
      · exact ⟨hz, hfz⟩
    have hcard3 : ({x, y, z} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hzx.symm]),
          Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    have h2 := hf₂ (f₂ x)
    omega
  let mate₁ : α → Option α := fun x =>
    if hx : x ∈ B ∧ ∃ y ∈ B, y ≠ x ∧ f₁ y = f₁ x then
      some (Classical.choose hx.2)
    else none
  let mate₂ : α → Option α := fun x =>
    if hx : x ∈ B ∧ ∃ y ∈ B, y ≠ x ∧ f₂ y = f₂ x then
      some (Classical.choose hx.2)
    else none
  have hmate₁_iff : ∀ x y : α, mate₁ x = some y ↔ x ∈ B ∧ y ∈ B ∧ y ≠ x ∧ f₁ y = f₁ x := by
    intro x y
    dsimp only [mate₁]
    split_ifs with h
    · constructor
      · intro heq
        have hy := Option.some.inj heq
        subst hy
        have hspec := Classical.choose_spec h.2
        exact ⟨h.1, hspec.1, hspec.2.1, hspec.2.2⟩
      · rintro ⟨hx, hy, hyx, hfy⟩
        congr 1
        have hspec := Classical.choose_spec h.2
        exact huniq₁ x hx _ hspec.1 y hy hspec.2.1 hyx hspec.2.2 hfy
    · constructor
      · intro hc; cases hc
      · rintro ⟨hx, hy, hyx, hfy⟩; exact absurd ⟨hx, y, hy, hyx, hfy⟩ h
  have hmate₂_iff : ∀ x y : α, mate₂ x = some y ↔ x ∈ B ∧ y ∈ B ∧ y ≠ x ∧ f₂ y = f₂ x := by
    intro x y
    dsimp only [mate₂]
    split_ifs with h
    · constructor
      · intro heq
        have hy := Option.some.inj heq
        subst hy
        have hspec := Classical.choose_spec h.2
        exact ⟨h.1, hspec.1, hspec.2.1, hspec.2.2⟩
      · rintro ⟨hx, hy, hyx, hfy⟩
        congr 1
        have hspec := Classical.choose_spec h.2
        exact huniq₂ x hx _ hspec.1 y hy hspec.2.1 hyx hspec.2.2 hfy
    · constructor
      · intro hc; cases hc
      · rintro ⟨hx, hy, hyx, hfy⟩; exact absurd ⟨hx, y, hy, hyx, hfy⟩ h
  have hmate₁_symm : ∀ x y : α, mate₁ x = some y → mate₁ y = some x := fun x y h => by
    obtain ⟨hx, hy, hyx, hfy⟩ := (hmate₁_iff x y).mp h
    exact (hmate₁_iff y x).mpr ⟨hy, hx, hyx.symm, hfy.symm⟩
  have hmate₂_symm : ∀ x y : α, mate₂ x = some y → mate₂ y = some x := fun x y h => by
    obtain ⟨hx, hy, hyx, hfy⟩ := (hmate₂_iff x y).mp h
    exact (hmate₂_iff y x).mpr ⟨hy, hx, hyx.symm, hfy.symm⟩
  have hmate₁_none : ∀ x ∈ B, mate₁ x = none → ∀ y ∈ B, f₁ y = f₁ x → y = x := by
    intro x hx hn y hy hfy
    by_contra hyx
    have := (hmate₁_iff x y).mpr ⟨hx, hy, hyx, hfy⟩
    rw [hn] at this; cases this
  have hmate₂_none : ∀ x ∈ B, mate₂ x = none → ∀ y ∈ B, f₂ y = f₂ x → y = x := by
    intro x hx hn y hy hfy
    by_contra hyx
    have := (hmate₂_iff x y).mpr ⟨hx, hy, hyx, hfy⟩
    rw [hn] at this; cases this
  -- General path-component extractor starting from ANY `x₀ ∈ B` with `mateB x₀ = none`!
  -- Here `stepA`/`stepB` alternate (`stepA` at even indices, `stepB` at odd indices).
  have mk_path : ∀ (stepA stepB : α → Option α)
      (hA_mem : ∀ x y, stepA x = some y → x ∈ B ∧ y ∈ B ∧ y ≠ x)
      (hB_mem : ∀ x y, stepB x = some y → x ∈ B ∧ y ∈ B ∧ y ≠ x)
      (hA_symm : ∀ x y, stepA x = some y → stepA y = some x)
      (hB_symm : ∀ x y, stepB x = some y → stepB y = some x)
      (x₀ : α) (hx₀ : x₀ ∈ B) (hB0 : stepB x₀ = none),
      ∃ (K₁ K₂ : Finset α),
        x₀ ∈ K₁ ∧
        K₁ ∪ K₂ ⊆ B ∧
        Disjoint K₁ K₂ ∧
        K₁.card = ((K₁ ∪ K₂).card + 1) / 2 ∧
        K₂.card = (K₁ ∪ K₂).card / 2 ∧
        (∀ x ∈ K₁, ∀ y, stepA x = some y → y ∈ K₂) ∧
        (∀ x ∈ K₂, ∀ y, stepA x = some y → y ∈ K₁) ∧
        (∀ x ∈ K₁, ∀ y, stepB x = some y → y ∈ K₂) ∧
        (∀ x ∈ K₂, ∀ y, stepB x = some y → y ∈ K₁) := by
    intro stepA stepB hA_mem hB_mem hA_symm hB_symm x₀ hx₀ hB0
    let stepAt : ℕ → α → Option α := fun n => if n % 2 = 0 then stepA else stepB
    have hstepAt_mem : ∀ n x y, stepAt n x = some y → x ∈ B ∧ y ∈ B ∧ y ≠ x := by
      intro n x y h; dsimp only [stepAt] at h; split_ifs at h
      · exact hA_mem x y h
      · exact hB_mem x y h
    have hstepAt_symm : ∀ n x y, stepAt n x = some y → stepAt n y = some x := by
      intro n x y h; dsimp only [stepAt] at h ⊢; split_ifs at h ⊢
      · exact hA_symm x y h
      · exact hB_symm x y h
    let w : ℕ → Option α := Nat.rec (some x₀) (fun n acc => acc.bind (stepAt n))
    have hw_succ : ∀ n, w (n + 1) = (w n).bind (stepAt n) := fun _ => rfl
    have hw_some_prev : ∀ n y, w (n + 1) = some y → ∃ x, w n = some x ∧ stepAt n x = some y := by
      intro n y h
      rw [hw_succ] at h
      cases hprev : w n with
      | none => rw [hprev] at h; simp at h
      | some x => rw [hprev] at h; exact ⟨x, rfl, h⟩
    have hw_mem : ∀ n x, w n = some x → x ∈ B := by
      intro n; induction n with
      | zero => intro x h; exact (Option.some.inj h) ▸ hx₀
      | succ n _ =>
        intro y hy
        obtain ⟨x, _, hstep⟩ := hw_some_prev n y hy
        exact (hstepAt_mem n x y hstep).2.1
    -- Prove `w` is injective on all `some` values by strong induction on `j`!
    have hw_inj : ∀ j i x, i < j → w i = some x → w j = some x → False := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro i x hij hi hj
        have hj1 : ∃ u, w (j - 1) = some u ∧ stepAt (j - 1) u = some x := by
          have : j = (j - 1) + 1 := by omega
          rw [this] at hj
          exact hw_some_prev (j - 1) x hj
        rcases hj1 with ⟨u, hwu, hstep_u⟩
        by_cases hi0 : i = 0
        · subst hi0
          have hx0 : x = x₀ := (Option.some.inj hi).symm
          rw [hx0] at hstep_u
          by_cases hpar : (j - 1) % 2 = 0
          · have hA_ux : stepA u = some x₀ := by simpa [stepAt, hpar] using hstep_u
            have hA_x0u : stepA x₀ = some u := hA_symm u x₀ hA_ux
            have hw1 : w 1 = some u := by
              change (some x₀).bind (stepAt 0) = some u
              simpa [stepAt] using hA_x0u
            have hjm1_ne0 : j - 1 ≠ 0 := by
              intro h0; rw [h0] at hwu
              have : u = x₀ := (Option.some.inj hwu).symm
              exact (hA_mem u x₀ hA_ux).2.2 this.symm
            have hjm1_gt1 : 1 < j - 1 := by omega
            exact ih (j - 1) (by omega) 1 u hjm1_gt1 hw1 hwu
          · have hB_ux : stepB u = some x₀ := by simpa [stepAt, hpar] using hstep_u
            have hB_x0u : stepB x₀ = some u := hB_symm u x₀ hB_ux
            rw [hB0] at hB_x0u; cases hB_x0u
        · have hi1 : ∃ v, w (i - 1) = some v ∧ stepAt (i - 1) v = some x := by
            have : i = (i - 1) + 1 := by omega
            rw [this] at hi
            exact hw_some_prev (i - 1) x hi
          rcases hi1 with ⟨v, hwv, hstep_v⟩
          by_cases hpar : (i - 1) % 2 = (j - 1) % 2
          · have hstep_eq : stepAt (i - 1) = stepAt (j - 1) := by
              dsimp only [stepAt]; rw [hpar]
            have h1 : stepAt (j - 1) x = some v := hstepAt_symm (j - 1) v x (hstep_eq ▸ hstep_v)
            have h2 : stepAt (j - 1) x = some u := hstepAt_symm (j - 1) u x hstep_u
            have hvu : v = u := Option.some.inj (h1.symm.trans h2)
            subst hvu
            exact ih (j - 1) (by omega) (i - 1) v (by omega) hwv hwu
          · -- `(i - 1) % 2 ≠ (j - 1) % 2`, so `i % 2 = (j - 1) % 2`!
            have hpar' : i % 2 = (j - 1) % 2 := by omega
            have hstep_eq : stepAt i = stepAt (j - 1) := by dsimp only [stepAt]; rw [hpar']
            have hxu : stepAt i x = some u := hstep_eq.symm ▸ hstepAt_symm (j - 1) u x hstep_u
            have hwi1 : w (i + 1) = some u := by
              rw [hw_succ, hi, Option.bind_some]; exact hxu
            by_cases hlt : i + 1 < j - 1
            · exact ih (j - 1) (by omega) (i + 1) u hlt hwi1 hwu
            · by_cases heq : i + 1 = j - 1
              · -- `j = i + 2`: `stepAt (i - 1) v = some x` and `stepAt i x = some u` and `stepAt (i + 1) u = some x`
                -- Since `(i - 1) % 2 = (i + 1) % 2`, `stepAt (i - 1) u = some x`, so `v = u`!
                have hpar2 : (i - 1) % 2 = (j - 1) % 2 := by
                  -- wait: `j = i + 2` has `(j - 1) = i + 1`, so `(i - 1) % 2 = (i + 1) % 2`!
                  omega
                exact hpar hpar2
              · -- `i + 1 = j`, so `i = j - 1`, contradicting `hstep_u : stepAt (j - 1) u = some x` with `u = x`!
                have hij1 : i = j - 1 := by omega
                rw [hij1] at hi
                have hux : u = x := Option.some.inj (hwu.symm.trans hi)
                exact (hstepAt_mem (j - 1) u x hstep_u).2.2 hux.symm
    -- Find first `L` with `w L = none`
    have hex_none : ∃ n, w n = none := by
      refine Classical.byContradiction fun hall => ?_
      push Not at hall
      let g : Fin (B.card + 1) → B := fun k =>
        let hne := Option.ne_none_iff_exists'.mp (hall k.val)
        ⟨Classical.choose hne, hw_mem k.val _ (Classical.choose_spec hne)⟩
      obtain ⟨k₁, k₂, hne_k, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
      have h1 := Classical.choose_spec (Option.ne_none_iff_exists'.mp (hall k₁.val))
      have h2 := Classical.choose_spec (Option.ne_none_iff_exists'.mp (hall k₂.val))
      have hval : Classical.choose (Option.ne_none_iff_exists'.mp (hall k₁.val)) =
          Classical.choose (Option.ne_none_iff_exists'.mp (hall k₂.val)) := congrArg Subtype.val heq
      rw [hval] at h1
      rcases lt_or_gt_of_ne (fun h => hne_k (Fin.ext h)) with hlt | hgt
      · exact hw_inj k₂.val k₁.val _ hlt h1 h2
      · exact hw_inj k₁.val k₂.val _ hgt h2 h1
    let L := @Nat.find (fun n => w n = none) (Classical.decPred _) hex_none
    have hL_none : w L = none := @Nat.find_spec (fun n => w n = none) (Classical.decPred _) hex_none
    have hL_pos : 0 < L := by
      by_contra h0; have hL0 : L = 0 := by omega
      rw [hL0] at hL_none; cases hL_none
    have hL_some : ∀ i : Fin L, ∃ x, w i.val = some x := fun i =>
      Option.ne_none_iff_exists'.mp
        (@Nat.find_min (fun n => w n = none) (Classical.decPred _) hex_none i.val i.isLt)
    choose val hval using hL_some
    have hval_inj : Function.Injective val := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact hw_inj j.val i.val (val j) hlt (hij ▸ hval i) (hval j)
      · exact hw_inj i.val j.val (val i) hgt (hij.symm ▸ hval j) (hval i)
    let I₁ : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % 2 = 0)
    let I₂ : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % 2 = 1)
    let K₁ : Finset α := I₁.image val
    let K₂ : Finset α := I₂.image val
    have hI_disj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [I₁, I₂, Finset.mem_filter] at h1 h2; omega
    have hI_union : I₁ ∪ I₂ = Finset.univ := by
      ext i; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact Nat.mod_two_eq_zero_or_one i.val
    have hK_disj : Disjoint K₁ K₂ := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, hj, hji⟩
      exact Finset.disjoint_left.mp hI_disj hi (hval_inj hji ▸ hj)
    have hK_union : K₁ ∪ K₂ = Finset.univ.image val := by
      rw [← Finset.image_union, hI_union]
    have hK_card : (K₁ ∪ K₂).card = L := by
      rw [hK_union, Finset.card_image_of_injective _ hval_inj, Finset.card_univ, Fintype.card_fin]
    -- Compute `I₁.card = (L + 1) / 2` and `I₂.card = L / 2`
    have hI1_card : I₁.card = (L + 1) / 2 := by
      have hbij : I₁ = (Finset.range ((L + 1) / 2)).attach.image
          (fun k => (⟨2 * k.val, by have := Finset.mem_range.mp k.2; omega⟩ : Fin L)) := by
        ext i; simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi
          have hilt := i.isLt
          exact ⟨i.val / 2, by omega, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨k, _, rfl⟩; simp
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
    have hI2_card : I₂.card = L / 2 := by
      have hsum : I₁.card + I₂.card = L := by
        rw [← Finset.card_union_of_disjoint hI_disj, hI_union, Finset.card_univ, Fintype.card_fin]
      omega
    have hK1_card : K₁.card = (L + 1) / 2 := by
      rw [Finset.card_image_of_injective _ hval_inj, hI1_card]
    have hK2_card : K₂.card = L / 2 := by
      rw [Finset.card_image_of_injective _ hval_inj, hI2_card]
    have hx0_K1 : x₀ ∈ K₁ := by
      refine Finset.mem_image.mpr ⟨⟨0, hL_pos⟩, by simp [I₁], ?_⟩
      exact (Option.some.inj (hval ⟨0, hL_pos⟩)).symm
    have hK_sub : K₁ ∪ K₂ ⊆ B := by
      rw [hK_union]; intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hw_mem i.val _ (hval i)
    -- Step closure on `val i`!
    have hstep_val : ∀ (i : Fin L) (y : α), stepAt i.val (val i) = some y →
        ∃ (j : Fin L), j.val = i.val + 1 ∧ val j = y := by
      intro i y hst
      have hw1 : w (i.val + 1) = some y := by rw [hw_succ, hval i, Option.bind_some]; exact hst
      have hlt : i.val + 1 < L := by
        by_contra hge
        have heq : i.val + 1 = L := by omega
        rw [heq, hL_none] at hw1; cases hw1
      exact ⟨⟨i.val + 1, hlt⟩, rfl, Option.some.inj ((hval ⟨i.val + 1, hlt⟩).symm.trans hw1)⟩
    have hprev_val : ∀ (i : Fin L) (y : α), 0 < i.val → stepAt (i.val - 1) (val i) = some y →
        ∃ (j : Fin L), j.val = i.val - 1 ∧ val j = y := by
      intro i y hi0 hst
      have hi_eq : i.val = (i.val - 1) + 1 := by omega
      have hvi := hval i
      rw [hi_eq] at hvi
      obtain ⟨z, hwz, hstepz⟩ := hw_some_prev (i.val - 1) (val i) hvi
      have h1 := hstepAt_symm (i.val - 1) z (val i) hstepz
      have hyz : y = z := Option.some.inj (hst.symm.trans h1)
      subst hyz
      refine ⟨⟨i.val - 1, by omega⟩, rfl, Option.some.inj ((hval ⟨i.val - 1, by omega⟩).symm.trans hwz)⟩
    refine ⟨K₁, K₂, hx0_K1, hK_sub, hK_disj, by rw [hK_card, hK1_card], by rw [hK_card, hK2_card],
      ?_, ?_, ?_, ?_⟩
    · -- `x ∈ K₁, stepA x = some y → y ∈ K₂`
      intro x hx y hst
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hi_ev : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
      have hst' : stepAt i.val (val i) = some y := by simpa [stepAt, hi_ev] using hst
      obtain ⟨j, hj, rfl⟩ := hstep_val i y hst'
      exact Finset.mem_image.mpr ⟨j, by simp [I₂, hj]; omega, rfl⟩
    · -- `x ∈ K₂, stepA x = some y → y ∈ K₁`
      intro x hx y hst
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hi_odd : i.val % 2 = 1 := (Finset.mem_filter.mp hi).2
      have hst' : stepAt (i.val - 1) (val i) = some y := by
        have hpar : (i.val - 1) % 2 = 0 := by omega
        simpa [stepAt, hpar] using hst
      obtain ⟨j, hj, rfl⟩ := hprev_val i y (by omega) hst'
      exact Finset.mem_image.mpr ⟨j, by simp [I₁, hj]; omega, rfl⟩
    · -- `x ∈ K₁, stepB x = some y → y ∈ K₂`
      intro x hx y hst
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hi_ev : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
      by_cases hi0 : i.val = 0
      · have hval0 : val i = x₀ := by
          have := hval i; rw [hi0] at this; exact (Option.some.inj this).symm
        rw [hval0, hB0] at hst; cases hst
      · have hst' : stepAt (i.val - 1) (val i) = some y := by
          have hpar : (i.val - 1) % 2 = 1 := by omega
          simpa [stepAt, hpar] using hst
        obtain ⟨j, hj, rfl⟩ := hprev_val i y (by omega) hst'
        exact Finset.mem_image.mpr ⟨j, by simp [I₂, hj]; omega, rfl⟩
    · -- `x ∈ K₂, stepB x = some y → y ∈ K₁`
      intro x hx y hst
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hi_odd : i.val % 2 = 1 := (Finset.mem_filter.mp hi).2
      have hst' : stepAt i.val (val i) = some y := by simpa [stepAt, hi_odd] using hst
      obtain ⟨j, hj, rfl⟩ := hstep_val i y hst'
      exact Finset.mem_image.mpr ⟨j, by simp [I₁, hj]; omega, rfl⟩
  -- Helper converting `(K₁, K₂)` closure under `mate₁`/`mate₂` into the full goal!
  have finish : ∀ (K₁ K₂ : Finset α),
      (K₁ ∪ K₂).Nonempty → K₁ ∪ K₂ ⊆ B → Disjoint K₁ K₂ →
      K₁.card = ((K₁ ∪ K₂).card + 1) / 2 → K₂.card = (K₁ ∪ K₂).card / 2 →
      (∀ x ∈ K₁, ∀ y, mate₁ x = some y → y ∈ K₂) →
      (∀ x ∈ K₂, ∀ y, mate₁ x = some y → y ∈ K₁) →
      (∀ x ∈ K₁, ∀ y, mate₂ x = some y → y ∈ K₂) →
      (∀ x ∈ K₂, ∀ y, mate₂ x = some y → y ∈ K₁) →
      (∀ b₀, b_opt = some b₀ → b₀ ∈ K₁) →
      ∃ K₁ K₂ : Finset α,
        (K₁ ∪ K₂).Nonempty ∧ K₁ ∪ K₂ ⊆ B ∧ Disjoint K₁ K₂ ∧
        K₁.card = ((K₁ ∪ K₂).card + 1) / 2 ∧ K₂.card = (K₁ ∪ K₂).card / 2 ∧
        Set.InjOn f₁ K₁ ∧ Set.InjOn f₁ K₂ ∧ Set.InjOn f₂ K₁ ∧ Set.InjOn f₂ K₂ ∧
        (∀ x ∈ K₁ ∪ K₂, ∀ y ∈ B, f₁ y = f₁ x → y ∈ K₁ ∪ K₂) ∧
        (∀ x ∈ K₁ ∪ K₂, ∀ y ∈ B, f₂ y = f₂ x → y ∈ K₁ ∪ K₂) ∧
        (∀ b₀, b_opt = some b₀ → b₀ ∈ K₁) := by
    intro K₁ K₂ hne hsub hdisj hc1 hc2 hm1_12 hm1_21 hm2_12 hm2_21 hbo
    refine ⟨K₁, K₂, hne, hsub, hdisj, hc1, hc2, ?_, ?_, ?_, ?_, ?_, ?_, hbo⟩
    · intro x hx y hy hxy
      by_contra hne_xy
      have h1 := (hmate₁_iff x y).mpr ⟨hsub (Finset.mem_union_left _ hx),
        hsub (Finset.mem_union_left _ hy), Ne.symm hne_xy, hxy.symm⟩
      exact Finset.disjoint_left.mp hdisj hy (hm1_12 x hx y h1)
    · intro x hx y hy hxy
      by_contra hne_xy
      have h1 := (hmate₁_iff x y).mpr ⟨hsub (Finset.mem_union_right _ hx),
        hsub (Finset.mem_union_right _ hy), Ne.symm hne_xy, hxy.symm⟩
      exact Finset.disjoint_right.mp hdisj hy (hm1_21 x hx y h1)
    · intro x hx y hy hxy
      by_contra hne_xy
      have h2 := (hmate₂_iff x y).mpr ⟨hsub (Finset.mem_union_left _ hx),
        hsub (Finset.mem_union_left _ hy), Ne.symm hne_xy, hxy.symm⟩
      exact Finset.disjoint_left.mp hdisj hy (hm2_12 x hx y h2)
    · intro x hx y hy hxy
      by_contra hne_xy
      have h2 := (hmate₂_iff x y).mpr ⟨hsub (Finset.mem_union_right _ hx),
        hsub (Finset.mem_union_right _ hy), Ne.symm hne_xy, hxy.symm⟩
      exact Finset.disjoint_right.mp hdisj hy (hm2_21 x hx y h2)
    · intro x hx y hy hfy
      by_cases hyx : y = x
      · exact hyx ▸ hx
      · have h1 := (hmate₁_iff x y).mpr ⟨hsub hx, hy, hyx, hfy⟩
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Finset.mem_union_right _ (hm1_12 x hx1 y h1)
        · exact Finset.mem_union_left _ (hm1_21 x hx2 y h1)
    · intro x hx y hy hfy
      by_cases hyx : y = x
      · exact hyx ▸ hx
      · have h2 := (hmate₂_iff x y).mpr ⟨hsub hx, hy, hyx, hfy⟩
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Finset.mem_union_right _ (hm2_12 x hx1 y h2)
        · exact Finset.mem_union_left _ (hm2_21 x hx2 y h2)
  -- Case 1: `b_opt = some b₀`! Then `mate₂ b₀ = none`, so `mk_path` starting at `b₀` works directly!
  rcases Option.eq_none_or_eq_some b_opt with hbo | ⟨b₀, hbo⟩
  swap
  · obtain ⟨hb₀_B, hb₀_uniq⟩ := hb_opt b₀ hbo
    have hB0 : mate₂ b₀ = none := by
      cases hm : mate₂ b₀ with
      | none => rfl
      | some y =>
        obtain ⟨_, hyB, hyne, hfy⟩ := (hmate₂_iff b₀ y).mp hm
        exact absurd (hb₀_uniq y hyB hfy) hyne
    obtain ⟨K₁, K₂, hx0, hsub, hdisj, hc1, hc2, h12, h21, g12, g21⟩ :=
      mk_path mate₁ mate₂
        (fun x y h => let t := (hmate₁_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
        (fun x y h => let t := (hmate₂_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
        hmate₁_symm hmate₂_symm b₀ hb₀_B hB0
    exact finish K₁ K₂ ⟨b₀, Finset.mem_union_left _ hx0⟩ hsub hdisj hc1 hc2 h12 h21 g12 g21
      (fun b' hb' => by rw [← Option.some.inj (hbo.symm.trans hb')]; exact hx0)
  · -- Case 2: `∃ x₀ ∈ B, mate₂ x₀ = none`
    by_cases hex2 : ∃ x₀ ∈ B, mate₂ x₀ = none
    · rcases hex2 with ⟨x₀, hx₀, hB0⟩
      obtain ⟨K₁, K₂, hx0, hsub, hdisj, hc1, hc2, h12, h21, g12, g21⟩ :=
        mk_path mate₁ mate₂
          (fun x y h => let t := (hmate₁_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
          (fun x y h => let t := (hmate₂_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
          hmate₁_symm hmate₂_symm x₀ hx₀ hB0
      exact finish K₁ K₂ ⟨x₀, Finset.mem_union_left _ hx0⟩ hsub hdisj hc1 hc2 h12 h21 g12 g21
        (fun _ h => by rw [hbo] at h; cases h)
    · -- Case 3: `∃ x₀ ∈ B, mate₁ x₀ = none`
      by_cases hex1 : ∃ x₀ ∈ B, mate₁ x₀ = none
      · rcases hex1 with ⟨x₀, hx₀, hA0⟩
        obtain ⟨K₁, K₂, hx0, hsub, hdisj, hc1, hc2, g12, g21, h12, h21⟩ :=
          mk_path mate₂ mate₁
            (fun x y h => let t := (hmate₂_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
            (fun x y h => let t := (hmate₁_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
            hmate₂_symm hmate₁_symm x₀ hx₀ hA0
        exact finish K₁ K₂ ⟨x₀, Finset.mem_union_left _ hx0⟩ hsub hdisj hc1 hc2 h12 h21 g12 g21
          (fun _ h => by rw [hbo] at h; cases h)
      · -- Case 4: EVERY `x ∈ B` has BOTH `mate₁ x ≠ none` AND `mate₂ x ≠ none` → even cycle!
        push Not at hex2 hex1
        rcases hB with ⟨x₀, hx₀⟩
        let stepAt : ℕ → α → Option α := fun n => if n % 2 = 0 then mate₁ else mate₂
        have hstepAt_mem : ∀ n x y, stepAt n x = some y → x ∈ B ∧ y ∈ B ∧ y ≠ x := by
          intro n x y h; dsimp only [stepAt] at h; split_ifs at h
          · let t := (hmate₁_iff x y).mp h; exact ⟨t.1, t.2.1, t.2.2.1⟩
          · let t := (hmate₂_iff x y).mp h; exact ⟨t.1, t.2.1, t.2.2.1⟩
        have hstepAt_symm : ∀ n x y, stepAt n x = some y → stepAt n y = some x := by
          intro n x y h; dsimp only [stepAt] at h ⊢; split_ifs at h ⊢
          · exact hmate₁_symm x y h
          · exact hmate₂_symm x y h
        have hstepAt_ne : ∀ n x, x ∈ B → stepAt n x ≠ none := by
          intro n x hx; dsimp only [stepAt]; split_ifs
          · exact hex1 x hx
          · exact hex2 x hx
        let w : ℕ → Option α := Nat.rec (some x₀) (fun n acc => acc.bind (stepAt n))
        have hw_some : ∀ n, ∃ x ∈ B, w n = some x := by
          intro n; induction n with
          | zero => exact ⟨x₀, hx₀, rfl⟩
          | succ n ih =>
            rcases ih with ⟨x, hx, hwx⟩
            obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (hstepAt_ne n x hx)
            refine ⟨y, (hstepAt_mem n x y hy).2.1, ?_⟩
            change (w n).bind (stepAt n) = some y
            rw [hwx, Option.bind_some]; exact hy
        choose g hg_mem hg_eq using hw_some
        have hg_step : ∀ n, stepAt n (g n) = some (g (n + 1)) := by
          intro n
          have h1 := hg_eq (n + 1)
          change (w n).bind (stepAt n) = some (g (n + 1)) at h1
          rwa [hg_eq n, Option.bind_some] at h1
        have hex_rep : ∃ n, ∃ i < n, g i = g n := by
          let f : Fin (B.card + 1) → B := fun k => ⟨g k.val, hg_mem k.val⟩
          obtain ⟨k₁, k₂, hne_k, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
          have hval : g k₁.val = g k₂.val := congrArg Subtype.val heq
          rcases lt_or_gt_of_ne (fun h => hne_k (Fin.ext h)) with hlt | hgt
          · exact ⟨k₂.val, k₁.val, hlt, hval⟩
          · exact ⟨k₁.val, k₂.val, hgt, hval.symm⟩
        let L := @Nat.find (fun n => ∃ i < n, g i = g n) (Classical.decPred _) hex_rep
        have hL_spec : ∃ i < L, g i = g L :=
          @Nat.find_spec (fun n => ∃ i < n, g i = g n) (Classical.decPred _) hex_rep
        have hL_min : ∀ n < L, ∀ i < n, g i ≠ g n := by
          intro n hn i hi heq
          exact @Nat.find_min (fun m => ∃ j < m, g j = g m) (Classical.decPred _) hex_rep n hn ⟨i, hi, heq⟩
        rcases hL_spec with ⟨i₀, hi₀_lt, hgi0⟩
        have hL_pos : 0 < L := by omega
        -- Prove `i₀ = 0`!
        have hi₀_zero : i₀ = 0 := by
          by_contra hi0
          have hgi_step := hg_step (i₀ - 1)
          have hgi_eq : (i₀ - 1) + 1 = i₀ := by omega
          rw [hgi_eq] at hgi_step
          have hgL_step := hg_step (L - 1)
          have hgL_eq : (L - 1) + 1 = L := by omega
          rw [hgL_eq] at hgL_step
          by_cases hpar : (i₀ - 1) % 2 = (L - 1) % 2
          · have hse : stepAt (i₀ - 1) = stepAt (L - 1) := by dsimp only [stepAt]; rw [hpar]
            have h1 := hstepAt_symm (L - 1) (g (i₀ - 1)) (g i₀) (hse ▸ hgi_step)
            have h2 := hstepAt_symm (L - 1) (g (L - 1)) (g L) hgL_step
            rw [hgi0] at h1
            have heq_prev : g (i₀ - 1) = g (L - 1) := Option.some.inj (h1.symm.trans h2)
            exact hL_min (L - 1) (by omega) (i₀ - 1) (by omega) heq_prev
          · have hpar' : i₀ % 2 = (L - 1) % 2 := by omega
            have hse : stepAt i₀ = stepAt (L - 1) := by dsimp only [stepAt]; rw [hpar']
            have h1 := hg_step i₀
            have h2 := hstepAt_symm (L - 1) (g (L - 1)) (g L) hgL_step
            rw [← hgi0, ← hse] at h2
            have heq_next : g (i₀ + 1) = g (L - 1) := Option.some.inj (h1.symm.trans h2)
            by_cases hlt : i₀ + 1 < L - 1
            · exact hL_min (L - 1) (by omega) (i₀ + 1) hlt heq_next
            · by_cases heq1 : i₀ + 1 = L - 1
              · omega
              · have : i₀ = L - 1 := by omega
                rw [this] at hgi0
                exact (hstepAt_mem (L - 1) (g (L - 1)) (g L) hgL_step).2.2 hgi0.symm
        subst hi₀_zero
        -- Prove `L % 2 = 0`!
        have hL_even : L % 2 = 0 := by
          by_contra hodd
          have hpar : (L - 1) % 2 = 0 := by omega
          have hgL_step := hg_step (L - 1)
          have hgL_eq : (L - 1) + 1 = L := by omega
          rw [hgL_eq, ← hgi0] at hgL_step
          have hA : mate₁ (g (L - 1)) = some (g 0) := by simpa [stepAt, hpar] using hgL_step
          have hA' : mate₁ (g 0) = some (g (L - 1)) := hmate₁_symm _ _ hA
          have hg1 : mate₁ (g 0) = some (g 1) := by simpa [stepAt] using hg_step 0
          have heq1 : g 1 = g (L - 1) := Option.some.inj (hg1.symm.trans hA')
          by_cases hL1 : L = 1
          · rw [hL1] at hgi0
            have hne := (hstepAt_mem 0 (g 0) (g 1) (hg_step 0)).2.2
            exact hne hgi0.symm
          · exact hL_min (L - 1) (by omega) 1 (by omega) heq1
        have hg_inj : Function.Injective (fun k : Fin L => g k.val) := by
          intro a b hab
          by_contra hne
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · exact hL_min b.val b.isLt a.val hlt hab
          · exact hL_min a.val a.isLt b.val hgt hab.symm
        let I₁ : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % 2 = 0)
        let I₂ : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % 2 = 1)
        let val : Fin L → α := fun k => g k.val
        let K₁ : Finset α := I₁.image val
        let K₂ : Finset α := I₂.image val
        have hI_disj : Disjoint I₁ I₂ := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [I₁, I₂, Finset.mem_filter] at h1 h2; omega
        have hI_union : I₁ ∪ I₂ = Finset.univ := by
          ext i; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact Nat.mod_two_eq_zero_or_one i.val
        have hK_disj : Disjoint K₁ K₂ := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨j, hj, hji⟩
          exact Finset.disjoint_left.mp hI_disj hi (hg_inj hji ▸ hj)
        have hK_union : K₁ ∪ K₂ = Finset.univ.image val := by rw [← Finset.image_union, hI_union]
        have hK_card : (K₁ ∪ K₂).card = L := by
          rw [hK_union, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
        have hI1_card : I₁.card = L / 2 := by
          have hbij : I₁ = (Finset.range (L / 2)).attach.image
              (fun k => (⟨2 * k.val, by have := Finset.mem_range.mp k.2; omega⟩ : Fin L)) := by
            ext i; simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
            constructor
            · intro hi
              have hilt := i.isLt
              exact ⟨i.val / 2, by omega, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨k, _, rfl⟩; simp
          rw [hbij, Finset.card_image_of_injective]
          · simp
          · intro a b hab; exact Subtype.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
        have hI2_card : I₂.card = L / 2 := by
          have hsum : I₁.card + I₂.card = L := by
            rw [← Finset.card_union_of_disjoint hI_disj, hI_union, Finset.card_univ, Fintype.card_fin]
          omega
        have hK1_card : K₁.card = (L + 1) / 2 := by
          rw [Finset.card_image_of_injective _ hg_inj, hI1_card]; omega
        have hK2_card : K₂.card = L / 2 := by
          rw [Finset.card_image_of_injective _ hg_inj, hI2_card]
        have hK_sub : K₁ ∪ K₂ ⊆ B := by
          rw [hK_union]; intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hg_mem i.val
        refine finish K₁ K₂ ⟨val ⟨0, hL_pos⟩, Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨⟨0, hL_pos⟩, by simp [I₁], rfl⟩)⟩ hK_sub hK_disj (by rw [hK_card, hK1_card])
          (by rw [hK_card, hK2_card]) ?_ ?_ ?_ ?_ (fun _ h => by rw [hbo] at h; cases h)
        · -- `x ∈ K₁, mate₁ x = some y → y ∈ K₂`
          intro x hx y hst
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hi_ev : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
          have h1 : mate₁ (g i.val) = some (g (i.val + 1)) := by simpa [stepAt, hi_ev] using hg_step i.val
          have hy : y = g (i.val + 1) := Option.some.inj (hst.symm.trans h1)
          have hlt : i.val + 1 < L := by omega
          exact Finset.mem_image.mpr ⟨⟨i.val + 1, hlt⟩, by simp [I₂]; omega, hy.symm⟩
        · -- `x ∈ K₂, mate₁ x = some y → y ∈ K₁`
          intro x hx y hst
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hi_odd : i.val % 2 = 1 := (Finset.mem_filter.mp hi).2
          have hpar : (i.val - 1) % 2 = 0 := by omega
          have h1 := hg_step (i.val - 1)
          have hidx : (i.val - 1) + 1 = i.val := by omega
          rw [hidx] at h1
          have h2 : mate₁ (g i.val) = some (g (i.val - 1)) :=
            hmate₁_symm _ _ (by simpa [stepAt, hpar] using h1)
          have hy : y = g (i.val - 1) := Option.some.inj (hst.symm.trans h2)
          exact Finset.mem_image.mpr ⟨⟨i.val - 1, by omega⟩, by simp [I₁]; omega, hy.symm⟩
        · -- `x ∈ K₁, mate₂ x = some y → y ∈ K₂`
          intro x hx y hst
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hi_ev : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
          by_cases hi0 : i.val = 0
          · have hpar : (L - 1) % 2 = 1 := by omega
            have h1 := hg_step (L - 1)
            have hidx : (L - 1) + 1 = L := by omega
            rw [hidx, ← hgi0] at h1
            have h2 : mate₂ (g 0) = some (g (L - 1)) :=
              hmate₂_symm _ _ (by simpa [stepAt, hpar] using h1)
            have hy : y = g (L - 1) := Option.some.inj (by
              dsimp only [val] at hst; rw [hi0] at hst; exact hst.symm.trans h2)
            exact Finset.mem_image.mpr ⟨⟨L - 1, by omega⟩, by simp [I₂]; omega, hy.symm⟩
          · have hpar : (i.val - 1) % 2 = 1 := by omega
            have h1 := hg_step (i.val - 1)
            have hidx : (i.val - 1) + 1 = i.val := by omega
            rw [hidx] at h1
            have h2 : mate₂ (g i.val) = some (g (i.val - 1)) :=
              hmate₂_symm _ _ (by simpa [stepAt, hpar] using h1)
            have hy : y = g (i.val - 1) := Option.some.inj (hst.symm.trans h2)
            exact Finset.mem_image.mpr ⟨⟨i.val - 1, by omega⟩, by simp [I₂]; omega, hy.symm⟩
        · -- `x ∈ K₂, mate₂ x = some y → y ∈ K₁`
          intro x hx y hst
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hi_odd : i.val % 2 = 1 := (Finset.mem_filter.mp hi).2
          have h1 : mate₂ (g i.val) = some (g (i.val + 1)) := by simpa [stepAt, hi_odd] using hg_step i.val
          have hy : y = g (i.val + 1) := Option.some.inj (hst.symm.trans h1)
          by_cases hlast : i.val + 1 = L
          · rw [hlast, ← hgi0] at hy
            exact Finset.mem_image.mpr ⟨⟨0, hL_pos⟩, by simp [I₁], hy.symm⟩
          · exact Finset.mem_image.mpr ⟨⟨i.val + 1, by omega⟩, by simp [I₁]; omega, hy.symm⟩

/-- **Balanced Two-Fiber Bipartition Theorem (`balanced_two_fiber_partition`):**
Given any finite set `B` and two maps `f₁, f₂` whose fibers on `B` all have size `≤ 2`, there exist
disjoint `C₁, C₂ : Finset α` with `C₁ ∪ C₂ = B`, `C₁.card = (B.card + 1) / 2`,
`C₂.card = B.card / 2`, such that BOTH `f₁` and `f₂` are injective on BOTH `C₁` and `C₂`!
Moreover, if a distinguished element `b₀ ∈ B` has unique `f₂`-fiber on `B`, then `b₀ ∈ C₁`! -/
theorem balanced_two_fiber_partition {α β₁ β₂ : Type*}
    [DecidableEq α] [DecidableEq β₁] [DecidableEq β₂]
    (B : Finset α)
    (f₁ : α → β₁) (hf₁ : ∀ y : β₁, (B.filter (fun x => f₁ x = y)).card ≤ 2)
    (f₂ : α → β₂) (hf₂ : ∀ y : β₂, (B.filter (fun x => f₂ x = y)).card ≤ 2)
    (b_opt : Option α)
    (hb_opt : ∀ b₀, b_opt = some b₀ → b₀ ∈ B ∧ ∀ x ∈ B, f₂ x = f₂ b₀ → x = b₀) :
    ∃ C₁ C₂ : Finset α,
      Disjoint C₁ C₂ ∧
      C₁ ∪ C₂ = B ∧
      C₁.card = (B.card + 1) / 2 ∧
      C₂.card = B.card / 2 ∧
      Set.InjOn f₁ C₁ ∧ Set.InjOn f₁ C₂ ∧
      Set.InjOn f₂ C₁ ∧ Set.InjOn f₂ C₂ ∧
      (∀ b₀, b_opt = some b₀ → b₀ ∈ C₁) := by
  classical
  suffices ∀ (n : ℕ) (B : Finset α), B.card = n →
      (∀ y : β₁, (B.filter (fun x => f₁ x = y)).card ≤ 2) →
      (∀ y : β₂, (B.filter (fun x => f₂ x = y)).card ≤ 2) →
      ∀ (b_opt : Option α),
      (∀ b₀, b_opt = some b₀ → b₀ ∈ B ∧ ∀ x ∈ B, f₂ x = f₂ b₀ → x = b₀) →
      ∃ C₁ C₂ : Finset α,
        Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = B ∧
        C₁.card = (B.card + 1) / 2 ∧ C₂.card = B.card / 2 ∧
        Set.InjOn f₁ C₁ ∧ Set.InjOn f₁ C₂ ∧ Set.InjOn f₂ C₁ ∧ Set.InjOn f₂ C₂ ∧
        (∀ b₀, b_opt = some b₀ → b₀ ∈ C₁) from
    this B.card B rfl hf₁ hf₂ b_opt hb_opt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard hf₁ hf₂ b_opt hb_opt
    by_cases hne : B.Nonempty
    · obtain ⟨K₁, K₂, hKne, hKsub, hKdisj, hKc1, hKc2, hK1f1, hK2f1, hK1f2, hK2f2,
        hKcl1, hKcl2, hKbo⟩ :=
        extract_two_fiber_component B hne f₁ hf₁ f₂ hf₂ b_opt hb_opt
      let K := K₁ ∪ K₂
      let R := B \ K
      have hKR_disj : Disjoint K R := Finset.disjoint_sdiff
      have hKR_union : K ∪ R = B := Finset.union_sdiff_of_subset hKsub
      have hR_lt : R.card < n := by
        have h1 : K.card + R.card = B.card := by
          rw [← Finset.card_union_of_disjoint hKR_disj, hKR_union]
        have h2 : 0 < K.card := Finset.card_pos.mpr hKne
        omega
      have hf₁_R : ∀ y, (R.filter (fun x => f₁ x = y)).card ≤ 2 := fun y =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)) (hf₁ y)
      have hf₂_R : ∀ y, (R.filter (fun x => f₂ x = y)).card ≤ 2 := fun y =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)) (hf₂ y)
      obtain ⟨R₁, R₂, hRdisj, hRunion, hRc1, hRc2, hR1f1, hR2f1, hR1f2, hR2f2, _⟩ :=
        ih R.card hR_lt R rfl hf₁_R hf₂_R none (fun _ h => by cases h)
      have hcomb : ∀ (A₁ A₂ : Finset α),
          Disjoint A₁ A₂ → A₁ ∪ A₂ = R →
          Set.InjOn f₁ A₁ → Set.InjOn f₁ A₂ → Set.InjOn f₂ A₁ → Set.InjOn f₂ A₂ →
          Disjoint (K₁ ∪ A₁) (K₂ ∪ A₂) ∧
          (K₁ ∪ A₁) ∪ (K₂ ∪ A₂) = B ∧
          Set.InjOn f₁ (K₁ ∪ A₁ : Finset α) ∧ Set.InjOn f₁ (K₂ ∪ A₂ : Finset α) ∧
          Set.InjOn f₂ (K₁ ∪ A₁ : Finset α) ∧ Set.InjOn f₂ (K₂ ∪ A₂ : Finset α) ∧
          (K₁ ∪ A₁).card = K₁.card + A₁.card ∧ (K₂ ∪ A₂).card = K₂.card + A₂.card := by
        intro A₁ A₂ hAd hAu hA1f1 hA2f1 hA1f2 hA2f2
        have hK1R : Disjoint K₁ R := hKR_disj.mono_left Finset.subset_union_left
        have hK2R : Disjoint K₂ R := hKR_disj.mono_left Finset.subset_union_right
        have hA1R : A₁ ⊆ R := hAu ▸ Finset.subset_union_left
        have hA2R : A₂ ⊆ R := hAu ▸ Finset.subset_union_right
        have hK1A1 : Disjoint K₁ A₁ := hK1R.mono_right hA1R
        have hK2A2 : Disjoint K₂ A₂ := hK2R.mono_right hA2R
        have hK1A2 : Disjoint K₁ A₂ := hK1R.mono_right hA2R
        have hK2A1 : Disjoint K₂ A₁ := hK2R.mono_right hA1R
        have hdisj_all : Disjoint (K₁ ∪ A₁) (K₂ ∪ A₂) := by
          rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨hKdisj, hK1A2⟩, ⟨hK2A1.symm, hAd⟩⟩
        have hunion_all : (K₁ ∪ A₁) ∪ (K₂ ∪ A₂) = B := by
          rw [← hKR_union, ← hAu]; ext x; simp [K]; tauto
        have hinj_union1 : ∀ {S₁ S₂ : Finset α},
            S₁ ⊆ K → S₂ ⊆ R → Set.InjOn f₁ S₁ → Set.InjOn f₁ S₂ →
            Set.InjOn f₁ (S₁ ∪ S₂ : Finset α) := by
          intro S₁ S₂ hS1 hS2 hi1 hi2 a ha b hb hab
          simp only [Finset.coe_union, Set.mem_union] at ha hb
          rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
          · exact hi1 ha1 hb1 hab
          · exfalso
            have hbK := hKcl1 a (hS1 ha1) b (Finset.sdiff_subset (hS2 hb2)) hab.symm
            exact Finset.disjoint_left.mp hKR_disj hbK (hS2 hb2)
          · exfalso
            have haK := hKcl1 b (hS1 hb1) a (Finset.sdiff_subset (hS2 ha2)) hab
            exact Finset.disjoint_left.mp hKR_disj haK (hS2 ha2)
          · exact hi2 ha2 hb2 hab
        have hinj_union2 : ∀ {S₁ S₂ : Finset α},
            S₁ ⊆ K → S₂ ⊆ R → Set.InjOn f₂ S₁ → Set.InjOn f₂ S₂ →
            Set.InjOn f₂ (S₁ ∪ S₂ : Finset α) := by
          intro S₁ S₂ hS1 hS2 hi1 hi2 a ha b hb hab
          simp only [Finset.coe_union, Set.mem_union] at ha hb
          rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
          · exact hi1 ha1 hb1 hab
          · exfalso
            have hbK := hKcl2 a (hS1 ha1) b (Finset.sdiff_subset (hS2 hb2)) hab.symm
            exact Finset.disjoint_left.mp hKR_disj hbK (hS2 hb2)
          · exfalso
            have haK := hKcl2 b (hS1 hb1) a (Finset.sdiff_subset (hS2 ha2)) hab
            exact Finset.disjoint_left.mp hKR_disj haK (hS2 ha2)
          · exact hi2 ha2 hb2 hab
        refine ⟨hdisj_all, hunion_all,
          hinj_union1 Finset.subset_union_left hA1R hK1f1 hA1f1,
          hinj_union1 Finset.subset_union_right hA2R hK2f1 hA2f1,
          hinj_union2 Finset.subset_union_left hA1R hK1f2 hA1f2,
          hinj_union2 Finset.subset_union_right hA2R hK2f2 hA2f2,
          Finset.card_union_of_disjoint hK1A1, Finset.card_union_of_disjoint hK2A2⟩
      have hcard_sum : (K₁ ∪ K₂).card + R.card = B.card := by
        rw [← Finset.card_union_of_disjoint hKR_disj, hKR_union]
      by_cases hKev : (K₁ ∪ K₂).card % 2 = 0
      · obtain ⟨hd, hu, hf11, hf12, hf21, hf22, hc1, hc2⟩ :=
          hcomb R₁ R₂ hRdisj hRunion hR1f1 hR2f1 hR1f2 hR2f2
        exact ⟨K₁ ∪ R₁, K₂ ∪ R₂, hd, hu, by omega, by omega, hf11, hf12, hf21, hf22,
          fun b₀ hb => Finset.mem_union_left _ (hKbo b₀ hb)⟩
      · obtain ⟨hd, hu, hf11, hf12, hf21, hf22, hc1, hc2⟩ :=
          hcomb R₂ R₁ hRdisj.symm (by rw [Finset.union_comm, hRunion]) hR2f1 hR1f1 hR2f2 hR1f2
        exact ⟨K₁ ∪ R₂, K₂ ∪ R₁, hd, hu, by omega, by omega, hf11, hf12, hf21, hf22,
          fun b₀ hb => Finset.mem_union_left _ (hKbo b₀ hb)⟩
    · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hB0
      exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
        fun b₀ hb => absurd (hb_opt b₀ hb).1 (by simp)⟩

end Erdos583.C5ForestProto
