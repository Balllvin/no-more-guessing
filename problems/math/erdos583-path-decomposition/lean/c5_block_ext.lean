import C5BlockReduction
import C6LovaszBase

/-!
# Erdős Problem 583 — Localized Block-Cut Tree Closure & Reduction to `|V| ≥ 4, n_even ≥ 2` Blocks (Coworker 5)

Builds cleanly on `C5BlockReduction`, `C6Api`, and `C6LovaszBase` with zero `sorry` and standard axioms:
1. **Localized Per-Graph Block-Cut Tree Closure (`pDagger_of_pTree_blocks_local` &
   `erdos_583_of_pTree_blocks_local`):** For a fixed connected graph `G`, if every maximal
   2-connected induced subgraph `G[S]` (`|S| ≥ 3`) satisfies `PTree`, then `∀ y, PDagger G y`
   and `G` satisfies Erdős 583.
2. **Unconditional Tree Corollary (`pDagger_of_isAcyclic` & `erdos_583_of_isAcyclic`):**
   Every finite connected acyclic graph has no 2-connected block of size `≥ 3`, hence satisfies
   `PDagger` and Erdős 583 unconditionally.
3. **`PTree` for All-Odd & At-Most-One-Even 2-Connected Blocks (`pTree_of_all_odd_decomp` &
   `pTree_of_at_most_one_even_decomp`) + `K₃` (`pTree_of_card_three`):**
   Any 2-connected block with `≤ 1` even-degree vertex and a Lovász `⌊n/2⌋` path-and-cycle
   decomposition satisfies `PTree` (via internal path splitting at the unique even vertex when
   `y ≠ w` and `t w = 2`).
4. **Combined Reduction (`erdos_583_of_pTree_twoConnected_two_even`):**
   Conditional on Lovász's 1968 theorem, reduces ALL of `Erdos583.erdos_583` to `PTree B`
   ONLY for 2-connected graphs `B : SimpleGraph (Fin k)` with `k ≥ 4` and at least `2`
   even-degree vertices!
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction

namespace Erdos583.C5BlockExt

/-! ## 1. Maximal 2-Connected Blocks (`IsTwoConnBlock`) & Localized Closure -/

/-- A subset `S : Finset V` is a maximal 2-connected block of `G` if `G[S]` is 2-connected
(`|S| ≥ 3`, connected, no cut-vertex) and no strictly larger `T ⊇ S` induces a 2-connected graph. -/
def IsTwoConnBlock {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsTwoConnected (G.induce (S : Set V)) ∧
  ∀ T : Finset V, S ⊆ T → IsTwoConnected (G.induce (T : Set V)) → T = S

/-- Canonical graph isomorphism between `G[S]` and `(G[U])[S_sub]` when `S = S_sub.map Subtype.val`. -/
def induceSubIso {V : Type*} (G : SimpleGraph V) (U : Set V) (S_sub : Finset U) :
    G.induce ((S_sub.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) ≃g
      (G.induce U).induce (S_sub : Set U) where
  toFun a :=
    ⟨⟨a.1, by
      have ha := a.2
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at ha
      rcases ha with ⟨u, _, heq⟩
      exact heq ▸ u.2⟩, by
      have ha := a.2
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at ha
      rcases ha with ⟨u, hu, heq⟩
      have hu' : (⟨a.1, heq ▸ u.2⟩ : U) = u := Subtype.ext heq.symm
      rw [Finset.mem_coe, hu']; exact hu⟩
  invFun b :=
    ⟨b.1.1, by
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe]
      exact ⟨b.1, b.2, rfl⟩⟩
  left_inv a := by ext; rfl
  right_inv b := by ext; rfl
  map_rel_iff' := by intro a b; rfl

lemma isTwoConnected_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (hG : IsTwoConnected G) :
    IsTwoConnected G' := by
  refine ⟨by rw [← Fintype.card_congr e.toEquiv]; exact hG.1,
    hG.2.1.map e.toHom e.surjective, ?_⟩
  intro w
  have hconn := hG.2.2 (e.symm w)
  let f : G.induce ({e.symm w}ᶜ : Set V) →g G'.induce ({w}ᶜ : Set W) :=
    { toFun := fun a => ⟨e a.1, fun h => a.2 (by simpa using congrArg e.symm h)⟩
      map_rel' := fun h => e.map_rel_iff.mpr h }
  have hsurj : Function.Surjective f := by
    intro b
    refine ⟨⟨e.symm b.1, fun h => b.2 (by simpa using congrArg e h)⟩, ?_⟩
    exact Subtype.ext (e.apply_symm_apply b.1)
  exact hconn.map f hsurj

/-- No walk in `G` avoiding `z` can escape a set `U` whose only boundary vertex is `z`. -/
lemma mem_of_walk_avoid_bdry {V : Type*} {G : SimpleGraph V} {U : Set V} {z : V}
    (hbdry : ∀ u ∈ U, u ≠ z → ∀ v, G.Adj u v → v ∈ U)
    {a b : V} (w : G.Walk a b) (ha : a ∈ U) (hz : z ∉ w.support) :
    b ∈ U := by
  induction w with
  | nil => exact ha
  | @cons u v _ hadj rest ih =>
    have huz : u ≠ z := fun h => hz (by simp [Walk.support_cons, h])
    have hvU : v ∈ U := hbdry u ha huz v hadj
    have hz_rest : z ∉ rest.support := fun h => hz (by simp [Walk.support_cons, h])
    exact ih hvU hz_rest

/-- If `U` is a cut-separated subset of `G` with single boundary vertex `z ∈ U`, then every
maximal 2-connected block of `G[U]` maps to a maximal 2-connected block of `G`. -/
lemma isTwoConnBlock_of_sub {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U : Set V} {z : V}
    (hzU : z ∈ U) (hbdry : ∀ u ∈ U, u ≠ z → ∀ v, G.Adj u v → v ∈ U)
    {S_sub : Finset U} (hblk : IsTwoConnBlock (G.induce U) S_sub) :
    IsTwoConnBlock G (S_sub.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  let S : Finset V := S_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS_2c : IsTwoConnected (G.induce (S : Set V)) :=
    isTwoConnected_of_iso (induceSubIso G U S_sub).symm hblk.1
  refine ⟨hS_2c, ?_⟩
  intro T hST hT_2c
  -- Step 1: Every w ∈ T must lie in U!
  have hT_sub_U : ∀ w ∈ T, w ∈ U := by
    intro w hwT
    by_cases hwz : w = z
    · exact hwz ▸ hzU
    have hcardS_eq : Fintype.card (S : Set V) = S.card :=
      Fintype.card_of_subtype S (fun _ => Iff.rfl)
    have h1 : 1 < Fintype.card (S : Set V) := by have := hS_2c.1; omega
    have ha_ex : ∃ a : V, a ∈ S ∧ a ≠ z := by
      obtain ⟨a₁, a₂, hne⟩ := Fintype.one_lt_card_iff.mp h1
      by_cases h1z : a₁.1 = z
      · exact ⟨a₂.1, a₂.2, fun h2z => hne (Subtype.ext (h1z.trans h2z.symm))⟩
      · exact ⟨a₁.1, a₁.2, h1z⟩
    rcases ha_ex with ⟨a, haS, haz⟩
    have haT : a ∈ T := hST haS
    have haU : a ∈ U := by
      simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk] at haS
      rcases haS with ⟨u, _, rfl⟩
      exact u.2
    -- Find a walk in G from a to w avoiding z!
    by_cases hzT : z ∈ T
    · have hconn_del := hT_2c.2.2 ⟨z, hzT⟩
      have ha_ne : (⟨a, haT⟩ : (T : Set V)) ≠ ⟨z, hzT⟩ := fun h => haz (congrArg Subtype.val h)
      have hw_ne : (⟨w, hwT⟩ : (T : Set V)) ≠ ⟨z, hzT⟩ := fun h => hwz (congrArg Subtype.val h)
      obtain ⟨p⟩ := hconn_del ⟨⟨a, haT⟩, ha_ne⟩ ⟨⟨w, hwT⟩, hw_ne⟩
      let f : (G.induce (T : Set V)).induce ({(⟨z, hzT⟩ : (T : Set V))}ᶜ : Set (T : Set V)) →g G :=
        { toFun := fun x => x.1.1
          map_rel' := fun h => h }
      let pG := p.map f
      have hz_not : z ∉ pG.support := by
        intro hmem
        rw [Walk.support_map, List.mem_map] at hmem
        rcases hmem with ⟨x, _, hxz⟩
        exact x.2 (Subtype.ext hxz)
      exact mem_of_walk_avoid_bdry hbdry pG haU hz_not
    · obtain ⟨p⟩ := hT_2c.2.1 ⟨a, haT⟩ ⟨w, hwT⟩
      let pG := p.map (indHom G (T : Set V))
      have hz_not : z ∉ pG.support := by
        intro hmem
        rw [Walk.support_map, List.mem_map] at hmem
        rcases hmem with ⟨x, _, hxz⟩
        exact hzT (hxz ▸ x.2)
      exact mem_of_walk_avoid_bdry hbdry pG haU hz_not
  -- Step 2: Lift T to T_sub : Finset U and apply maximality of S_sub!
  let embT : {x // x ∈ T} ↪ U :=
    ⟨fun x => ⟨x.1, hT_sub_U x.1 x.2⟩,
      fun x y h => Subtype.ext (congrArg (Subtype.val : U → V) h)⟩
  let T_sub : Finset U := T.attach.map embT
  have hT_eq_map : T_sub.map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
    ext v
    simp only [T_sub, embT, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and]
    constructor
    · rintro ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩; exact hx
    · intro hv; exact ⟨⟨v, hT_sub_U v hv⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
  have hS_sub_T : S_sub ⊆ T_sub := by
    intro u hu
    have huT : u.1 ∈ T := hST (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
    simp only [T_sub, embT, Finset.mem_map, Finset.mem_attach, true_and]
    exact ⟨⟨u.1, huT⟩, Subtype.ext rfl⟩
  have hT_sub_2c : IsTwoConnected ((G.induce U).induce (T_sub : Set U)) := by
    have hT_2c' : IsTwoConnected (G.induce ((T_sub.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)) := by
      rwa [hT_eq_map]
    exact isTwoConnected_of_iso (induceSubIso G U T_sub) hT_2c'
  have hEq_sub : T_sub = S_sub := hblk.2 T_sub hS_sub_T hT_sub_2c
  rw [← hT_eq_map, hEq_sub]

/-- When `y` is not a cut-vertex of `G` and `|blockSet G y| ≥ 3`, `blockSet G y` is a maximal
2-connected block of `G`. -/
lemma isTwoConnBlock_blockSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (y : V)
    (hy_not_cut : (G.induce ({y}ᶜ : Set V)).Connected)
    (S_B : Finset V) (hSB : ∀ v, v ∈ S_B ↔ v ∈ blockSet G y)
    (hcard : 3 ≤ S_B.card) :
    IsTwoConnBlock G S_B := by
  classical
  have hcoe : (S_B : Set V) = blockSet G y := by ext v; exact hSB v
  have h2c : IsTwoConnected (G.induce (S_B : Set V)) := by
    have hcard' : 3 ≤ Fintype.card (blockSet G y) := by
      rwa [Fintype.card_of_subtype S_B hSB]
    have h2c_B : IsTwoConnected (G.induce (blockSet G y)) :=
      isTwoConnected_induce_blockSet hG y hy_not_cut hcard'
    let iso : G.induce (blockSet G y) ≃g G.induce (S_B : Set V) :=
      { toFun := fun a => ⟨a.1, (hSB a.1).mpr a.2⟩
        invFun := fun b => ⟨b.1, (hSB b.1).mp b.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := fun {_ _} => Iff.rfl }
    exact isTwoConnected_of_iso iso h2c_B
  refine ⟨h2c, ?_⟩
  intro T hST hT_2c
  apply Finset.Subset.antisymm _ hST
  intro w hwT
  rw [hSB]
  intro c _ hwc hyc
  have hyT : y ∈ T := hST ((hSB y).mpr (mem_blockSet_self G y))
  by_cases hcT : c ∈ T
  · have hconn_del := hT_2c.2.2 ⟨c, hcT⟩
    have hw_ne : (⟨w, hwT⟩ : (T : Set V)) ≠ ⟨c, hcT⟩ := fun h => hwc (congrArg Subtype.val h)
    have hy_ne : (⟨y, hyT⟩ : (T : Set V)) ≠ ⟨c, hcT⟩ := fun h => hyc (congrArg Subtype.val h)
    obtain ⟨p⟩ := hconn_del ⟨⟨w, hwT⟩, hw_ne⟩ ⟨⟨y, hyT⟩, hy_ne⟩
    let f : (G.induce (T : Set V)).induce ({(⟨c, hcT⟩ : (T : Set V))}ᶜ : Set (T : Set V)) →g
        G.induce ({c}ᶜ : Set V) :=
      { toFun := fun x => ⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩
        map_rel' := fun h => h }
    exact ⟨p.map f⟩
  · obtain ⟨p⟩ := hT_2c.2.1 ⟨w, hwT⟩ ⟨y, hyT⟩
    let f : G.induce (T : Set V) →g G.induce ({c}ᶜ : Set V) :=
      { toFun := fun x => ⟨x.1, fun h => hcT (h ▸ x.2)⟩
        map_rel' := fun h => h }
    exact ⟨p.map f⟩

/-- **Localized Per-Graph Block-Cut Tree Closure (`pDagger_of_pTree_blocks_local`):**
For a fixed connected graph `G`, if every maximal 2-connected block `G[S]` (`|S| ≥ 3`) satisfies
`PTree`, then `PDagger G y` holds for EVERY `y ∈ V(G)`. -/
theorem pDagger_of_pTree_blocks_local.{u} :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected →
      (∀ S : Finset V, IsTwoConnBlock G S → PTree (G.induce (S : Set V))) →
      ∀ y : V, PDagger G y := by
  have hMain : ∀ n : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → G.Connected →
      (∀ S : Finset V, IsTwoConnBlock G S → PTree (G.induce (S : Set V))) →
      ∀ y : V, PDagger G y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ G hcard hG hBlocks y
      by_cases h1 : n ≤ 1
      · have hn1 : Fintype.card V = 1 := by
          have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
          omega
        exact pDagger_of_card_one G hn1 y
      by_cases h2 : n = 2
      · have hn2 : Fintype.card V = 2 := by omega
        exact pDagger_of_pTree (pTree_of_card_two G hn2 hG) y
      have hge3 : 3 ≤ Fintype.card V := by omega
      by_cases hy_conn : (G.induce ({y}ᶜ : Set V)).Connected
      · -- Case 2: y is not a cut-vertex; extract unique block B = G[blockSet G y]
        classical
        let Bset : Set V := blockSet G y
        have hyB : y ∈ Bset := mem_blockSet_self G y
        have hB_conn : (G.induce Bset).Connected := connected_induce_blockSet hG y
        have hB_ge2 : 2 ≤ Fintype.card Bset := two_le_card_blockSet hG (by omega) y
        have hB_PTree : PTree (G.induce Bset) := by
          by_cases hB2 : Fintype.card Bset = 2
          · exact pTree_of_card_two (G.induce Bset) hB2 hB_conn
          · have hB3 : 3 ≤ Fintype.card Bset := by omega
            let S_B : Finset V := Finset.univ.filter (fun v => v ∈ Bset)
            have hSB_iff : ∀ v : V, v ∈ S_B ↔ v ∈ blockSet G y := fun v => by simp [S_B, Bset]
            have hSB_card : 3 ≤ S_B.card := by
              rwa [← Fintype.card_of_subtype S_B hSB_iff]
            have hSB_blk : IsTwoConnBlock G S_B :=
              isTwoConnBlock_blockSet hG y hy_conn S_B hSB_iff hSB_card
            have hSB_PTree : PTree (G.induce (S_B : Set V)) := hBlocks S_B hSB_blk
            let iso : G.induce Bset ≃g G.induce (S_B : Set V) :=
              { toFun := fun a => ⟨a.1, by simp [S_B, a.2]⟩
                invFun := fun b => ⟨b.1, by have hb := b.2; simp [S_B] at hb; exact hb⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_rel_iff' := fun {_ _} => Iff.rfl }
            exact pTree_of_iso iso hSB_PTree
        -- Apply strong IH to every attached child subgraph attachSet G y x (x ≠ y)
        have hchild : ∀ x : Bset, x ≠ ⟨y, hyB⟩ →
            PDagger (G.induce (attachSet G y x.1)) ⟨x.1, mem_attachSet_self G y x.1⟩ := by
          intro x hxy
          have hne : x.1 ≠ y := fun h => hxy (Subtype.ext h)
          have hlt : Fintype.card (attachSet G y x.1) < n := by
            rw [← hcard]; exact card_attachSet_lt hne
          have hbdry : ∀ u ∈ attachSet G y x.1, u ≠ x.1 → ∀ v, G.Adj u v → v ∈ attachSet G y x.1 := by
            intro u hu hux v huv
            rcases Set.mem_insert_iff.mp hu with rfl | ⟨huNotB, w₀, hw₀, hadj₀, hr₀⟩
            · exact absurd rfl hux
            · by_cases hvB : v ∈ blockSet G y
              · have hu_in_v : u ∈ attachSet G y v :=
                  Set.mem_insert_of_mem v ⟨huNotB, u, huNotB, huv, Reachable.refl _⟩
                have hvx : v = x.1 := attachSet_unique hvB x.2 huNotB hu_in_v hu
                exact hvx ▸ mem_attachSet_self G y x.1
              · have hvu_out : (G.induce ((blockSet G y)ᶜ : Set V)).Adj ⟨v, hvB⟩ ⟨u, huNotB⟩ :=
                  huv.symm
                exact Set.mem_insert_of_mem x.1
                  ⟨hvB, w₀, hw₀, hadj₀, (Adj.reachable hvu_out).trans hr₀⟩
          have hBlocks_x : ∀ S_sub : Finset (attachSet G y x.1),
              IsTwoConnBlock (G.induce (attachSet G y x.1)) S_sub →
              PTree ((G.induce (attachSet G y x.1)).induce (S_sub : Set (attachSet G y x.1))) := by
            intro S_sub hblk_sub
            have hblk := isTwoConnBlock_of_sub (mem_attachSet_self G y x.1) hbdry hblk_sub
            exact pTree_of_iso (induceSubIso G (attachSet G y x.1) S_sub).symm (hBlocks _ hblk)
          exact ih (Fintype.card (attachSet G y x.1)) hlt (G.induce (attachSet G y x.1)) rfl
            (connected_induce_attachSet y x.1) hBlocks_x ⟨x.1, mem_attachSet_self G y x.1⟩
        -- Identical demand-matching merge as Theorem B!
        let L_of : ∀ x : Bset, x ≠ ⟨y, hyB⟩ →
            List (PathPiece (G.induce (attachSet G y x.1))) :=
          fun x hxy => (hchild x hxy).choose
        have hL_spec : ∀ (x : Bset) (hxy : x ≠ ⟨y, hyB⟩),
            IsPathListDecomp (G.induce (attachSet G y x.1)) (L_of x hxy) ∧
            2 * (L_of x hxy).length ≤ Fintype.card (attachSet G y x.1) + 1 ∧
            2 * (L_of x hxy).length + 1 ≤
              Fintype.card (attachSet G y x.1) +
              endCount (L_of x hxy) ⟨x.1, mem_attachSet_self G y x.1⟩ :=
          fun x hxy => (hchild x hxy).choose_spec
        let t : Bset → ℕ := fun x =>
          if hxy : x = ⟨y, hyB⟩ then 0
          else
            let len := (L_of x hxy).length
            let sz := Fintype.card (attachSet G y x.1)
            if 2 * len + 1 ≤ sz then 0
            else if 2 * len = sz then 1
            else 2
        have ht_le2 : ∀ x : Bset, x ≠ ⟨y, hyB⟩ → t x ≤ 2 := by
          intro x hxy; dsimp only [t]; rw [dif_neg hxy]; split_ifs <;> omega
        have ht_len : ∀ (x : Bset) (hxy : x ≠ ⟨y, hyB⟩),
            2 * (L_of x hxy).length + 1 ≤ Fintype.card (attachSet G y x.1) + t x := by
          intro x hxy; have hspec := (hL_spec x hxy).2.1
          dsimp only [t]; rw [dif_neg hxy]; split_ifs <;> omega
        have ht_end : ∀ (x : Bset) (hxy : x ≠ ⟨y, hyB⟩),
            t x ≤ endCount (L_of x hxy) ⟨x.1, mem_attachSet_self G y x.1⟩ := by
          intro x hxy; have h1 := (hL_spec x hxy).2.1; have h2 := (hL_spec x hxy).2.2
          dsimp only [t]; rw [dif_neg hxy]; split_ifs <;> omega
        obtain ⟨L_B, hdecB, hsumB, htotB⟩ := hB_PTree ⟨y, hyB⟩ t ht_le2
        let M_B := L_B.map (PathPiece.map (indHom G Bset) (indHom_injective G Bset))
        let M_of : ∀ (x : Bset), x ≠ ⟨y, hyB⟩ → List (PathPiece G) :=
          fun x hxy =>
            (L_of x hxy).map
              (PathPiece.map (indHom G (attachSet G y x.1)) (indHom_injective G (attachSet G y x.1)))
        have hmerge_iter : ∀ F : Finset Bset, ⟨y, hyB⟩ ∉ F →
            ∃ L : List (PathPiece G),
              PairwiseEdgeDisj L ∧
              edgeUnion L =
                Sym2.map (indHom G Bset) '' (G.induce Bset).edgeSet ∪
                ⋃ x ∈ F, Sym2.map (indHom G (attachSet G y x.1)) ''
                  (G.induce (attachSet G y x.1)).edgeSet ∧
              (∀ P ∈ L, ∀ v ∈ P.walk.support, v ∈ Bset ∪ ⋃ x ∈ F, attachSet G y x.1) ∧
              (∀ z : Bset, z ∉ F → endCount L z.1 = endCount L_B z) ∧
              2 * L.length + (∑ x ∈ F, 2 * min (endCount L_B x) (t x)) ≤
                2 * L_B.length +
                ∑ x ∈ F, ((Fintype.card (attachSet G y x.1) - 1) + t x) := by
          intro F
          induction F using Finset.induction_on with
          | empty =>
            intro _
            refine ⟨M_B, hdecB.1.map _ _, by rw [edgeUnion_map, hdecB.2]; simp, ?_, ?_, by simp [M_B]⟩
            · intro P hP v hv
              rcases List.mem_map.mp hP with ⟨P₀, _, rfl⟩
              rw [PathPiece.map_support, List.mem_map] at hv
              rcases hv with ⟨u, _, rfl⟩; exact Or.inl u.2
            · intro z _; exact endCount_map_apply (indHom G Bset) (indHom_injective G Bset) L_B z
          | @insert x F hxF ih =>
            intro hy_not
            have hxy : x ≠ ⟨y, hyB⟩ := fun h => hy_not (h ▸ Finset.mem_insert_self x F)
            have hy_notF : ⟨y, hyB⟩ ∉ F := fun h => hy_not (Finset.mem_insert_of_mem h)
            obtain ⟨L₀, hpd₀, hunion₀, hsupp₀, hend₀, hlen₀⟩ := ih hy_notF
            let Mx := M_of x hxy
            have hpdx : PairwiseEdgeDisj Mx := (hL_spec x hxy).1.1.map _ _
            have hunionx : edgeUnion Mx =
                Sym2.map (indHom G (attachSet G y x.1)) ''
                  (G.induce (attachSet G y x.1)).edgeSet := by
              rw [edgeUnion_map, (hL_spec x hxy).1.2]
            have hsuppx : ∀ Q ∈ Mx, ∀ v ∈ Q.walk.support, v ∈ attachSet G y x.1 := by
              intro Q hQ v hv
              rcases List.mem_map.mp hQ with ⟨Q₀, _, rfl⟩
              rw [PathPiece.map_support, List.mem_map] at hv
              rcases hv with ⟨u, _, rfl⟩; exact u.2
            let S₁ : Set V := Bset ∪ ⋃ z ∈ F, attachSet G y z.1
            let S₂ : Set V := attachSet G y x.1
            have hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = x.1 := by
              intro v hv₁ hv₂
              rcases hv₁ with hvB | hvF
              · exact attachSet_inter_blockSet x.2 v hvB hv₂
              · simp only [Set.mem_iUnion, exists_prop] at hvF
                rcases hvF with ⟨z, hzF, hvz⟩
                have hzx : z.1 ≠ x.1 := fun h => hxF (by rwa [Subtype.ext h] at hzF)
                exact absurd hv₂ (Set.disjoint_left.mp (attachSet_disjoint_of_ne z.2 x.2 hzx) hvz)
            have hdisj : Disjoint (edgeUnion L₀) (edgeUnion Mx) := by
              rw [hunion₀, hunionx, Set.disjoint_left]
              intro e he₁ he₂
              induction e using Sym2.ind with | _ a b =>
              rw [image_indHom_edgeSet_iff] at he₂
              rcases he₁ with heB | heF
              · rw [image_indHom_edgeSet_iff] at heB
                exact he₂.1.ne ((attachSet_inter_blockSet x.2 a heB.2.1 he₂.2.1).trans
                  (attachSet_inter_blockSet x.2 b heB.2.2 he₂.2.2).symm)
              · simp only [Set.mem_iUnion, exists_prop] at heF
                rcases heF with ⟨z, hzF, hez⟩
                rw [image_indHom_edgeSet_iff] at hez
                have hzx : z.1 ≠ x.1 := fun h => hxF (by rwa [Subtype.ext h] at hzF)
                exact Set.disjoint_left.mp (attachSet_disjoint_of_ne z.2 x.2 hzx) hez.2.1 he₂.2.1
            have heL₀_x : endCount L₀ x.1 = endCount L_B x := hend₀ x hxF
            have heMx_x : endCount Mx x.1 =
                endCount (L_of x hxy) ⟨x.1, mem_attachSet_self G y x.1⟩ :=
              endCount_map_apply (indHom G (attachSet G y x.1))
                (indHom_injective G (attachSet G y x.1)) (L_of x hxy)
                ⟨x.1, mem_attachSet_self G y x.1⟩
            let m := min (endCount L_B x) (t x)
            have hm₁ : m ≤ endCount L₀ x.1 := by rw [heL₀_x]; exact min_le_left _ _
            have hm₂ : m ≤ endCount Mx x.1 := by
              rw [heMx_x]; exact le_trans (min_le_right _ _) (ht_end x hxy)
            obtain ⟨L₁, hpd₁, hunion₁, hsupp₁, hlen₁, _, hendv₁⟩ :=
              exists_merge_at x.1 S₁ S₂ hinter L₀ Mx hpd₀ hpdx hdisj hsupp₀ hsuppx m hm₁ hm₂
            refine ⟨L₁, hpd₁, ?_, ?_, ?_, ?_⟩
            · rw [hunion₁, hunion₀, hunionx]
              ext e
              simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, exists_prop]
              constructor
              · rintro ((hB | ⟨z, hzF, hz⟩) | hx_e)
                · exact Or.inl hB
                · exact Or.inr ⟨z, Or.inr hzF, hz⟩
                · exact Or.inr ⟨x, Or.inl rfl, hx_e⟩
              · rintro (hB | ⟨z, rfl | hzF, hz⟩)
                · exact Or.inl (Or.inl hB)
                · exact Or.inr hz
                · exact Or.inl (Or.inr ⟨z, hzF, hz⟩)
            · intro P hP v hv
              rcases hsupp₁ P hP v hv with (hvB | hvF) | hvx
              · exact Or.inl hvB
              · simp only [Set.mem_iUnion, exists_prop] at hvF
                rcases hvF with ⟨z, hzF, hvz⟩
                exact Or.inr (Set.mem_iUnion₂.mpr ⟨z, Finset.mem_insert_of_mem hzF, hvz⟩)
              · exact Or.inr (Set.mem_iUnion₂.mpr ⟨x, Finset.mem_insert_self x F, hvx⟩)
            · intro z hz_not
              have hzx : z.1 ≠ x.1 := fun h => hz_not (Subtype.ext h ▸ Finset.mem_insert_self x F)
              have hz_notF : z ∉ F := fun h => hz_not (Finset.mem_insert_of_mem h)
              rw [hendv₁ z.1 hzx, hend₀ z hz_notF]
              have hz_not_range : z.1 ∉ Set.range (indHom G (attachSet G y x.1)) := by
                rintro ⟨u, hu⟩
                exact hzx (attachSet_inter_blockSet x.2 z.1 z.2 (hu ▸ u.2))
              have h0 : endCount Mx z.1 = 0 := endCount_map_of_notMem_range _ _ _ hz_not_range
              omega
            · rw [Finset.sum_insert hxF, Finset.sum_insert hxF]
              have hMx_len : Mx.length = (L_of x hxy).length := List.length_map _
              have hsz_pos : 1 ≤ Fintype.card (attachSet G y x.1) :=
                Fintype.card_pos_iff.mpr ⟨⟨x.1, mem_attachSet_self G y x.1⟩⟩
              have htx_len := ht_len x hxy
              omega
        let F_all : Finset Bset := Finset.univ.erase ⟨y, hyB⟩
        have hy_not_Fall : ⟨y, hyB⟩ ∉ F_all := Finset.notMem_erase _ _
        obtain ⟨L, hpdL, hunionL, _, hendL, hlenL⟩ := hmerge_iter F_all hy_not_Fall
        have hunion_G : edgeUnion L = G.edgeSet := by
          rw [hunionL]
          ext e
          induction e using Sym2.ind with | _ a b =>
          simp only [Set.mem_union, Set.mem_iUnion, exists_prop, image_indHom_edgeSet_iff,
            SimpleGraph.mem_edgeSet]
          constructor
          · rintro (hB | ⟨x, _, hx⟩)
            · exact hB.1
            · exact hx.1
          · intro hab
            rcases adj_mem_blockSet_or_attachSet hG y hab with hB | ⟨x, hxB, hxy, ha, hb⟩
            · exact Or.inl ⟨hab, hB⟩
            · refine Or.inr ⟨⟨x, hxB⟩, Finset.mem_erase.mpr ⟨fun h => hxy (congrArg Subtype.val h),
                Finset.mem_univ _⟩, hab, ha, hb⟩
        have hcard_part :
            Fintype.card Bset + ∑ x ∈ F_all, (Fintype.card (attachSet G y x.1) - 1) =
              Fintype.card V := by
          let Bfin : Finset V := Finset.univ.filter (· ∈ Bset)
          let Afin : Bset → Finset V := fun x =>
            Finset.univ.filter (fun v => v ∈ attachSet G y x.1 ∧ v ≠ x.1)
          have hBcard : Fintype.card Bset = Bfin.card :=
            Fintype.card_of_subtype Bfin (by simp [Bfin])
          have hAcard : ∀ x : Bset, Fintype.card (attachSet G y x.1) - 1 = (Afin x).card := by
            intro x
            have h1 : Fintype.card (attachSet G y x.1) =
                (Finset.univ.filter (· ∈ attachSet G y x.1)).card :=
              Fintype.card_of_subtype _ (by simp)
            have h2 : Afin x = (Finset.univ.filter (· ∈ attachSet G y x.1)).erase x.1 := by
              ext v; simp [Afin, and_comm]
            rw [h1, h2, Finset.card_erase_of_mem (by simp [mem_attachSet_self])]
          rw [hBcard, Finset.sum_congr rfl (fun x _ => hAcard x)]
          have hdisj_biU : (F_all : Set Bset).PairwiseDisjoint Afin := by
            intro x₁ _ x₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro v hv₁ hv₂
            simp only [Afin, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
            exact Set.disjoint_left.mp
              (attachSet_disjoint_of_ne x₁.2 x₂.2 (fun h => hne (Subtype.ext h))) hv₁.1 hv₂.1
          rw [← Finset.card_biUnion hdisj_biU]
          have hdisj_BA : Disjoint Bfin (F_all.biUnion Afin) := by
            rw [Finset.disjoint_left]
            intro v hvB hvA
            simp only [Bfin, Finset.mem_filter, Finset.mem_univ, true_and] at hvB
            simp only [Finset.mem_biUnion, Afin, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
            rcases hvA with ⟨x, _, hvAx, hvne⟩
            exact hvne (attachSet_inter_blockSet x.2 v hvB hvAx)
          rw [← Finset.card_union_of_disjoint hdisj_BA]
          have huniv : Bfin ∪ F_all.biUnion Afin = Finset.univ := by
            ext v
            simp only [Finset.mem_union, Bfin, Finset.mem_biUnion, Afin, Finset.mem_filter,
              Finset.mem_univ, true_and, iff_true]
            by_cases hvB : v ∈ Bset
            · exact Or.inl hvB
            · right
              obtain ⟨x, hxB, hxy, hvx⟩ := exists_attachSet_of_notMem hG y hvB
              refine ⟨⟨x, hxB⟩, Finset.mem_erase.mpr ⟨fun h => hxy (congrArg Subtype.val h),
                Finset.mem_univ _⟩, hvx, fun h => hvB (h ▸ hxB)⟩
          rw [huniv, Finset.card_univ]
        have hhand_B : endCount L_B ⟨y, hyB⟩ + ∑ x ∈ F_all, endCount L_B x = 2 * L_B.length := by
          dsimp only [F_all]
          rw [Finset.add_sum_erase Finset.univ (fun x : Bset => endCount L_B x)
            (Finset.mem_univ (⟨y, hyB⟩ : Bset))]
          exact sum_endCount_eq_two_mul_length L_B
        have hdist_sum :
            (∑ x ∈ F_all, endCount L_B x) + (∑ x ∈ F_all, t x) =
              (∑ x ∈ F_all, Nat.dist (endCount L_B x) (t x)) +
              (∑ x ∈ F_all, 2 * min (endCount L_B x) (t x)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => nat_add_eq_dist_add_two_min (endCount L_B x) (t x)
        have hsum_split :
            (∑ x ∈ F_all, ((Fintype.card (attachSet G y x.1) - 1) + t x)) =
              (∑ x ∈ F_all, (Fintype.card (attachSet G y x.1) - 1)) + ∑ x ∈ F_all, t x :=
          Finset.sum_add_distrib
        have hey_L : endCount L y = endCount L_B ⟨y, hyB⟩ := hendL ⟨y, hyB⟩ hy_not_Fall
        change (∑ x ∈ F_all, Nat.dist (endCount L_B x) (t x)) + 1 ≤ Fintype.card Bset at hsumB
        change endCount L_B ⟨y, hyB⟩ + (∑ x ∈ F_all, Nat.dist (endCount L_B x) (t x)) ≤
          Fintype.card Bset + 1 at htotB
        refine ⟨L, ⟨hpdL, hunion_G⟩, ?_, ?_⟩ <;> omega
      · -- Case 1: y is a cut-vertex of G!
        obtain ⟨S₁, S₂, hy₁, hy₂, hinter, hcover, hedges, hconn₁, hconn₂, hlt₁, hlt₂⟩ :=
          exists_cutVertex_split G hG hge3 y hy_conn
        classical
        have hbdry₁ : ∀ u ∈ S₁, u ≠ y → ∀ v, G.Adj u v → v ∈ S₁ := by
          intro u hu huy v huv
          rcases hedges u v huv with ⟨_, hv₁⟩ | ⟨hu₂, _⟩
          · exact hv₁
          · exact absurd (hinter u hu hu₂) huy
        have hbdry₂ : ∀ u ∈ S₂, u ≠ y → ∀ v, G.Adj u v → v ∈ S₂ := by
          intro u hu huy v huv
          rcases hedges u v huv with ⟨hu₁, _⟩ | ⟨_, hv₂⟩
          · exact absurd (hinter u hu₁ hu) huy
          · exact hv₂
        have hBlocks₁ : ∀ S_sub : Finset S₁, IsTwoConnBlock (G.induce S₁) S_sub →
            PTree ((G.induce S₁).induce (S_sub : Set S₁)) := fun S_sub hblk =>
          pTree_of_iso (induceSubIso G S₁ S_sub).symm
            (hBlocks _ (isTwoConnBlock_of_sub hy₁ hbdry₁ hblk))
        have hBlocks₂ : ∀ S_sub : Finset S₂, IsTwoConnBlock (G.induce S₂) S_sub →
            PTree ((G.induce S₂).induce (S_sub : Set S₂)) := fun S_sub hblk =>
          pTree_of_iso (induceSubIso G S₂ S_sub).symm
            (hBlocks _ (isTwoConnBlock_of_sub hy₂ hbdry₂ hblk))
        have h₁ : PDagger (G.induce S₁) ⟨y, hy₁⟩ :=
          ih (Fintype.card S₁) (hcard ▸ hlt₁) (G.induce S₁) rfl hconn₁ hBlocks₁ ⟨y, hy₁⟩
        have h₂ : PDagger (G.induce S₂) ⟨y, hy₂⟩ :=
          ih (Fintype.card S₂) (hcard ▸ hlt₂) (G.induce S₂) rfl hconn₂ hBlocks₂ ⟨y, hy₂⟩
        exact pDagger_cutVertex G y S₁ S₂ hy₁ hy₂ hinter hcover hedges h₁ h₂
  intro V _ _ G hG hBlocks y
  exact hMain (Fintype.card V) G rfl hG hBlocks y

/-- Localized per-graph Erdős 583 closure: if every maximal 2-connected block of `G` satisfies
`PTree`, then `G` satisfies Gallai's path decomposition bound `≤ ⌈|V|/2⌉`. -/
theorem erdos_583_of_pTree_blocks_local {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hBlocks : ∀ S : Finset V, IsTwoConnBlock G S → PTree (G.induce (S : Set V))) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨y⟩ := hG.nonempty
  exact erdos_583_of_pDagger (pDagger_of_pTree_blocks_local G hG hBlocks y)

/-! ## 2. Unconditional Tree Corollary (Every 2-Connected Graph Contains a Cycle!) -/

/-- Every 2-connected graph contains a simple cycle (and every vertex has degree ≥ 2). -/
lemma not_isAcyclic_of_isTwoConnected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h2c : IsTwoConnected G) : ¬ G.IsAcyclic := by
  classical
  intro hacyc
  have hpos : 0 < Fintype.card V := by have := h2c.1; omega
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
  -- Show a has at least two distinct neighbors b ≠ c!
  have hdeg2 : 2 ≤ (G.neighborFinset a).card := by
    by_contra hlt
    push Not at hlt
    have hcard_le1 : (G.neighborFinset a).card ≤ 1 := by omega
    by_cases h0 : (G.neighborFinset a).card = 0
    · -- a is isolated -> contradicts connected since |V| ≥ 3
      have h1 : 1 < Fintype.card V := by have := h2c.1; omega
      obtain ⟨u, hua⟩ := Fintype.exists_ne_of_one_lt_card h1 a
      obtain ⟨w⟩ := h2c.2.1 a u
      cases w with
      | nil => exact hua rfl
      | @cons _ b _ hadj _ =>
        have hb : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hadj
        have := Finset.card_pos.mpr ⟨b, hb⟩
        omega
    · have h1 : (G.neighborFinset a).card = 1 := by omega
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp h1
      have hba : b ≠ a := by
        have hb : b ∈ G.neighborFinset a := by rw [hb_eq]; exact Finset.mem_singleton_self b
        exact ((mem_neighborFinset G a b).mp hb).ne.symm
      -- Pick a third vertex c ∉ {a, b} (since |V| ≥ 3)!
      have hc_ex : ∃ c : V, c ≠ a ∧ c ≠ b := by
        have hsub : (Finset.univ.filter (fun v : V => v ≠ a ∧ v ≠ b)).card ≥ 1 := by
          have hpair : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
          have huniv : Finset.univ.filter (fun v : V => v ≠ a ∧ v ≠ b) =
              Finset.univ \ {a, b} := by ext v; simp
          rw [huniv, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          have := h2c.1
          omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun v : V => v ≠ a ∧ v ≠ b)).card)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact ⟨c, hc⟩
      rcases hc_ex with ⟨c, hca, hcb⟩
      -- Since G is 2-connected, G - b is connected, so a reaches c in G - b!
      obtain ⟨w⟩ := h2c.2.2 b ⟨a, hba.symm⟩ ⟨c, hcb⟩
      cases w with
      | nil => exact hca rfl
      | @cons _ d _ hadj _ =>
        have hd_nbr : d.1 ∈ G.neighborFinset a := (mem_neighborFinset G a d.1).mpr hadj
        rw [hb_eq, Finset.mem_singleton] at hd_nbr
        exact d.2 hd_nbr
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset a).card)
  have hab : G.Adj a b := (mem_neighborFinset G a b).mp hb
  have hac : G.Adj a c := (mem_neighborFinset G a c).mp hc
  -- Since G - a is connected, there is a simple path p from b to c in G - a!
  obtain ⟨w₀⟩ := h2c.2.2 a ⟨b, hab.ne.symm⟩ ⟨c, hac.ne.symm⟩
  let p := w₀.toPath
  let pG := p.1.map (indHom G ({a}ᶜ : Set V))
  have hpG_path : pG.IsPath := p.2.map (indHom_injective G ({a}ᶜ : Set V))
  have ha_not : a ∉ pG.support := by
    intro hmem
    rw [Walk.support_map, List.mem_map] at hmem
    rcases hmem with ⟨x, _, hxa⟩
    exact x.2 hxa
  have hab' : G.Adj a (indHom G ({a}ᶜ : Set V) ⟨b, hab.ne.symm⟩) := hab
  have hca' : G.Adj (indHom G ({a}ᶜ : Set V) ⟨c, hac.ne.symm⟩) a := hac.symm
  have hcyc := (close_path_by_fresh_vertex pG hpG_path hbc ha_not hab' hca').1
  exact hacyc _ hcyc

/-- Every finite connected tree (acyclic connected graph) satisfies `PDagger G y` unconditionally. -/
theorem pDagger_of_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hacyc : G.IsAcyclic) (y : V) :
    PDagger G y := by
  refine pDagger_of_pTree_blocks_local G hG (fun S hblk => ?_) y
  exfalso
  refine not_isAcyclic_of_isTwoConnected hblk.1 ?_
  intro u c hc
  exact hacyc (c.map (indHom G (S : Set V))) (hc.map (indHom_injective G (S : Set V)))

/-- Unconditional proof of Erdős 583 (Gallai's conjecture) for all trees via Theorem B! -/
theorem erdos_583_of_isAcyclic {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hacyc : G.IsAcyclic) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  obtain ⟨y⟩ := hG.nonempty
  exact erdos_583_of_pDagger (pDagger_of_isAcyclic G hG hacyc y)

/-! ## 3. `PTree` for All-Odd & At-Most-One-Even Blocks + `K₃` -/

/-- Bridge from a `Finset G.Subgraph` path decomposition to a `List (PathPiece G)` decomposition
of length `≤ D.card`. -/
lemma pathListDecomp_of_finset {V : Type*} {G : SimpleGraph V}
    {D : Finset G.Subgraph}
    (hP : ∀ H ∈ D, Erdos583.IsPathSubgraph H)
    (hD : IsDecomposition G D) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ D.card := by
  classical
  let D' : Finset G.Subgraph := D.filter (fun H => H.edgeSet.Nonempty)
  have hpiece : ∀ H : {H // H ∈ D'}, ∃ P : PathPiece G, P.walk.toSubgraph = H.1 := by
    rintro ⟨H, hHD'⟩
    have hHD : H ∈ D := (Finset.mem_filter.mp hHD').1
    have hne_e : H.edgeSet.Nonempty := (Finset.mem_filter.mp hHD').2
    rcases hP H hHD with ⟨u, v, p, hp, hEq⟩
    have huv : u ≠ v := by
      intro heq; subst heq
      have hnil : p = Walk.nil := by
        cases p with
        | nil => rfl
        | cons h p' => exfalso; exact ((Walk.cons_isPath_iff h p').mp hp).2 (Walk.end_mem_support p')
      subst hnil
      rcases hne_e with ⟨e, he⟩
      rw [hEq] at he
      simp at he
    exact ⟨⟨u, v, p, hp, huv⟩, hEq.symm⟩
  let toP : {H // H ∈ D'} → PathPiece G := fun H => (hpiece H).choose
  have htoP : ∀ H : {H // H ∈ D'}, (toP H).walk.toSubgraph = H.1 :=
    fun H => (hpiece H).choose_spec
  let L : List (PathPiece G) := D'.attach.toList.map toP
  refine ⟨L, ⟨?_, ?_⟩, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_map]
    have hnd : D'.attach.toList.Nodup := Finset.nodup_toList _
    exact hnd.imp fun {H₁ H₂} hne => by
      rw [htoP H₁, htoP H₂]
      exact hD.1 (Finset.mem_filter.mp H₁.2).1 (Finset.mem_filter.mp H₂.2).1
        (fun h => hne (Subtype.ext h))
  · rw [← hD.2]
    ext e
    simp only [edgeUnion, L, Set.mem_iUnion, List.mem_map, Finset.mem_toList,
      Finset.mem_attach, true_and, exists_prop]
    constructor
    · rintro ⟨_, ⟨H, rfl⟩, he⟩
      rw [htoP H] at he
      exact ⟨H.1, (Finset.mem_filter.mp H.2).1, he⟩
    · rintro ⟨H, hHD, he⟩
      have hHD' : H ∈ D' := Finset.mem_filter.mpr ⟨hHD, ⟨e, he⟩⟩
      refine ⟨toP ⟨H, hHD'⟩, ⟨⟨H, hHD'⟩, rfl⟩, ?_⟩
      rwa [htoP ⟨H, hHD'⟩]
  · calc L.length = D'.attach.toList.length := List.length_map _
      _ = D'.attach.card := Finset.length_toList _
      _ = D'.card := Finset.card_attach
      _ ≤ D.card := Finset.card_filter_le _ _

/-- Every odd-degree vertex has `endCount L v ≥ 1` in any path-list decomposition `L`. -/
lemma one_le_endCount_of_odd_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : List (PathPiece G)}
    (hL : IsPathListDecomp G L) {v : V} (hodd : Odd (G.degree v)) :
    1 ≤ endCount L v := by
  classical
  let D : Finset G.Subgraph := (L.map (fun P => P.walk.toSubgraph)).toFinset
  have hPC : ∀ H ∈ D, IsPathOrCycle H := by
    intro H hH
    simp only [D, List.mem_toFinset, List.mem_map] at hH
    rcases hH with ⟨P, _, rfl⟩
    exact Or.inl ⟨P.fst, P.snd, P.walk, P.isPath, rfl⟩
  have hD : IsDecomposition G D := by
    constructor
    · intro H₁ hH₁ H₂ hH₂ hne
      simp only [D, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hH₁ hH₂
      rcases hH₁ with ⟨P₁, hP₁, rfl⟩
      rcases hH₂ with ⟨P₂, hP₂, rfl⟩
      have hPne : P₁ ≠ P₂ := fun h => hne (by subst h; rfl)
      rcases List.mem_iff_getElem.mp hP₁ with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp hP₂ with ⟨j, hj, rfl⟩
      have hij : i ≠ j := fun h => hPne (by subst h; rfl)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hL.1 i j hi hj hlt
      · exact (List.pairwise_iff_getElem.mp hL.1 j i hj hi hgt).symm
    · rw [← hL.2]
      ext e
      simp only [D, edgeUnion, Set.mem_iUnion, List.mem_toFinset, List.mem_map, exists_prop]
      constructor
      · rintro ⟨_, ⟨P, hPL, rfl⟩, he⟩; exact ⟨P, hPL, he⟩
      · rintro ⟨P, hPL, he⟩; exact ⟨P.walk.toSubgraph, ⟨P, hPL, rfl⟩, he⟩
  obtain ⟨H, hHD, hv_deg1⟩ := mem_degOneVerts_of_odd_degree hPC hD hodd
  simp only [D, List.mem_toFinset, List.mem_map] at hHD
  rcases hHD with ⟨P, hPL, rfl⟩
  rw [degOneVerts_of_isPath_ne P.isPath P.ne_ends, Finset.mem_insert, Finset.mem_singleton] at hv_deg1
  have hpos : 0 < L.countP (fun Q => decide (v = Q.fst ∨ v = Q.snd)) :=
    List.countP_pos_iff.mpr ⟨P, hPL, by simpa using hv_deg1⟩
  exact hpos

/-- Splitting a path in `L` at an internal vertex `w` (`endCount L w = 0`, `w` incident to an edge
of `G`) produces a new path-list decomposition `L'` with `endCount L' w = 2` and
`endCount L' v = endCount L v` for all `v ≠ w`. -/
lemma exists_split_at_internal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} (hL : IsPathListDecomp G L)
    {w u : V} (hwu : G.Adj w u) (h0 : endCount L w = 0) :
    ∃ L' : List (PathPiece G),
      IsPathListDecomp G L' ∧
      endCount L' w = 2 ∧
      ∀ v, v ≠ w → endCount L' v = endCount L v := by
  have hmem_e : s(w, u) ∈ edgeUnion L := by rw [hL.2]; exact hwu
  simp only [edgeUnion, Set.mem_iUnion] at hmem_e
  rcases hmem_e with ⟨P₀, hP₀L, heP₀⟩
  have hpos : 0 < L.countP (fun P => decide (s(w, u) ∈ P.walk.edges)) :=
    List.countP_pos_iff.mpr ⟨P₀, hP₀L, by simpa [Walk.mem_edges_toSubgraph] using heP₀⟩
  obtain ⟨P, L_rest, hpP, _, hPL, hpd_fn, hunion, _, hend⟩ := extract_piece L _ hpos
  obtain ⟨hpd_rest, hdisj_P⟩ := hpd_fn hL.1
  have hw_supp : w ∈ P.walk.support := by
    have he : s(w, u) ∈ P.walk.edges := by simpa using hpP
    exact Walk.fst_mem_support_of_mem_edges P.walk he
  have hw_not_ends : ¬ (w = P.fst ∨ w = P.snd) := by
    have h1 := hend w
    rw [h0] at h1
    intro h; simp [h] at h1; omega
  have hwf : P.fst ≠ w := fun h => hw_not_ends (Or.inl h.symm)
  have hws : w ≠ P.snd := fun h => hw_not_ends (Or.inr h)
  obtain ⟨hp1, hp2, hdisj12, hunion12⟩ := path_split_at_vertex P.walk P.isPath hw_supp
  let P₁ : PathPiece G := ⟨P.fst, w, P.walk.takeUntil w hw_supp, hp1, hwf⟩
  let P₂ : PathPiece G := ⟨w, P.snd, P.walk.dropUntil w hw_supp, hp2, hws⟩
  refine ⟨P₁ :: P₂ :: L_rest, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, hpd_rest⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact hdisj12
      · refine hdisj_P.mono ?_ ?_
        · rw [← hunion12]; exact Set.subset_union_left
        · intro e he; exact Set.mem_iUnion₂.mpr ⟨Q, hQ', he⟩
    · intro Q hQ
      refine hdisj_P.mono ?_ ?_
      · rw [← hunion12]; exact Set.subset_union_right
      · intro e he; exact Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩
  · rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc, hunion12, ← hunion, hL.2]
  · rw [endCount_cons, endCount_cons]
    have hrest0 : endCount L_rest w = 0 := by
      have h1 := hend w; rw [h0] at h1; simp [hw_not_ends] at h1; exact h1.symm
    simp [P₁, P₂, hrest0]
  · intro v hvw
    rw [endCount_cons, endCount_cons, hend v]
    have h1 : (v = P₁.fst ∨ v = P₁.snd) ↔ v = P.fst := by
      simp [P₁, hvw]
    have h2 : (v = P₂.fst ∨ v = P₂.snd) ↔ v = P.snd := by
      simp [P₂, hvw]
    simp only [h1, h2]
    by_cases hvf : v = P.fst <;> by_cases hvs : v = P.snd
    · exact absurd (hvf.symm.trans hvs) P.ne_ends
    · simp [hvf, P.ne_ends]
    · simp [hvs, P.ne_ends.symm]
    · simp [hvf, hvs]

/-- **`PTree` for All-Odd-Degree Graphs with a `≤ n / 2` Path Decomposition:**
If every vertex of `B` has `endCount L v = 1`, then `PTree B` holds immediately. -/
theorem pTree_of_all_odd_decomp {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hodd : ∀ v : W, Odd (B.degree v))
    {L : List (PathPiece B)} (hL : IsPathListDecomp B L)
    (hlen : L.length ≤ Fintype.card W / 2) :
    PTree B := by
  have he1 : ∀ v : W, endCount L v = 1 := by
    have hge : ∀ v : W, 1 ≤ endCount L v := fun v => one_le_endCount_of_odd_degree hL (hodd v)
    have hsum_eq : ∑ v : W, endCount L v = Fintype.card W := by
      have h1 : Fintype.card W ≤ ∑ v : W, endCount L v := by
        calc Fintype.card W = ∑ _v : W, 1 := by simp
          _ ≤ ∑ v : W, endCount L v := Finset.sum_le_sum (fun v _ => hge v)
      have h2 : ∑ v : W, endCount L v = 2 * L.length := sum_endCount_eq_two_mul_length L
      omega
    intro v
    by_contra hne
    have hgt : 2 ≤ endCount L v := by have := hge v; omega
    have hsum_gt : Fintype.card W + 1 ≤ ∑ u : W, endCount L u := by
      rw [← Finset.add_sum_erase Finset.univ (fun u => endCount L u) (Finset.mem_univ v)]
      have hrest : Fintype.card W - 1 ≤ ∑ u ∈ Finset.univ.erase v, endCount L u := by
        calc Fintype.card W - 1
            = (Finset.univ.erase v).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
          _ = ∑ _u ∈ Finset.univ.erase v, 1 := by simp
          _ ≤ ∑ u ∈ Finset.univ.erase v, endCount L u :=
                Finset.sum_le_sum (fun u _ => hge u)
      have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
      omega
    omega
  intro y t ht
  refine ⟨L, hL, ?_, ?_⟩
  · have hsum_le : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤
        Fintype.card W - 1 := by
      calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)
          ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
              have htv : t v ≤ 2 := ht v hvy
              rw [he1 v]; unfold Nat.dist; omega
        _ = (Finset.univ.erase y).card := by simp
        _ = Fintype.card W - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
    omega
  · have hsum_le : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤
        Fintype.card W - 1 := by
      calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)
          ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
              have htv : t v ≤ 2 := ht v hvy
              rw [he1 v]; unfold Nat.dist; omega
        _ = (Finset.univ.erase y).card := by simp
        _ = Fintype.card W - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    rw [he1 y]
    have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
    omega

/-- **`PTree` for Connected Blocks with At Most 1 Even-Degree Vertex & a `≤ n / 2` Path Decomposition:**
Covers BOTH all-odd-degree blocks (`n` even) and blocks with a single even-degree vertex `w`
(`n` odd, connected, `n ≥ 2`). Uses internal path splitting at `w` when `y ≠ w` and `t w = 2`! -/
theorem pTree_of_at_most_one_even_decomp {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hB : B.Connected) (hcard2 : 2 ≤ Fintype.card W)
    (hodd_many : Fintype.card W - 1 ≤ (oddVerts B).card)
    {L : List (PathPiece B)} (hL : IsPathListDecomp B L)
    (hlen : L.length ≤ Fintype.card W / 2) :
    PTree B := by
  have heven_u : Even (oddVerts B).card := even_card_oddVerts B
  have hge_odd : ∀ v ∈ oddVerts B, 1 ≤ endCount L v := by
    intro v hv
    exact one_le_endCount_of_odd_degree hL (Finset.mem_filter.mp hv).2
  have hu_ge : 2 * (Fintype.card W / 2) ≤ (oddVerts B).card := by
    rcases heven_u with ⟨k, hk⟩; omega
  have hsum_all : ∑ v : W, endCount L v = 2 * L.length := sum_endCount_eq_two_mul_length L
  have hsum_odd_le : ∑ v ∈ oddVerts B, endCount L v ≤ ∑ v : W, endCount L v :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsum_odd_ge : (oddVerts B).card ≤ ∑ v ∈ oddVerts B, endCount L v := by
    calc (oddVerts B).card = ∑ _v ∈ oddVerts B, 1 := by simp
      _ ≤ ∑ v ∈ oddVerts B, endCount L v := Finset.sum_le_sum hge_odd
  -- Exact endpoint counts: 1 on oddVerts B, 0 outside oddVerts B!
  have he_odd : ∀ v ∈ oddVerts B, endCount L v = 1 := by
    intro v hv
    by_contra hne
    have hgt : 2 ≤ endCount L v := by have := hge_odd v hv; omega
    have hsum_gt : (oddVerts B).card + 1 ≤ ∑ u ∈ oddVerts B, endCount L u := by
      rw [← Finset.add_sum_erase (oddVerts B) (fun u => endCount L u) hv]
      have hrest : (oddVerts B).card - 1 ≤ ∑ u ∈ (oddVerts B).erase v, endCount L u := by
        calc (oddVerts B).card - 1
            = ((oddVerts B).erase v).card := by rw [Finset.card_erase_of_mem hv]
          _ = ∑ _u ∈ (oddVerts B).erase v, 1 := by simp
          _ ≤ ∑ u ∈ (oddVerts B).erase v, endCount L u :=
                Finset.sum_le_sum (fun u hu => hge_odd u (Finset.mem_of_mem_erase hu))
      have hpos : 1 ≤ (oddVerts B).card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    omega
  have he_even : ∀ v : W, v ∉ oddVerts B → endCount L v = 0 := by
    intro v hv
    have hsplit : ∑ u : W, endCount L u =
        (∑ u ∈ oddVerts B, endCount L u) + (∑ u ∈ Finset.univ \ oddVerts B, endCount L u) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hzero : ∑ u ∈ Finset.univ \ oddVerts B, endCount L u = 0 := by omega
    have hmem : v ∈ Finset.univ \ oddVerts B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
    exact (Finset.sum_eq_zero_iff.mp hzero) v hmem
  -- Now prove PTree B!
  intro y t ht
  by_cases hall_odd : (oddVerts B).card = Fintype.card W
  · have hodd_all : ∀ v : W, Odd (B.degree v) := by
      intro v
      have heq : oddVerts B = Finset.univ :=
        Finset.eq_univ_of_card (oddVerts B) hall_odd
      have : v ∈ oddVerts B := by rw [heq]; exact Finset.mem_univ v
      exact (Finset.mem_filter.mp this).2
    exact pTree_of_all_odd_decomp B hodd_all hL hlen y t ht
  · -- Exactly one even-degree vertex w!
    have hcompl_card : (Finset.univ \ oddVerts B).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcompl_card
    have hw_not_odd : w ∉ oddVerts B := by
      have : w ∈ Finset.univ \ oddVerts B := by rw [hw_eq]; exact Finset.mem_singleton_self w
      exact (Finset.mem_sdiff.mp this).2
    have hne_w_odd : ∀ v : W, v ≠ w → v ∈ oddVerts B := by
      intro v hvw
      by_contra hnot
      have : v ∈ Finset.univ \ oddVerts B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩
      rw [hw_eq, Finset.mem_singleton] at this
      exact hvw this
    by_cases hcase : y = w ∨ t w ≤ 1
    · -- Use L directly!
      refine ⟨L, hL, ?_, ?_⟩
      · have hsum_le : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤
            Fintype.card W - 1 := by
          calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)
              ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                  have htv : t v ≤ 2 := ht v hvy
                  by_cases hvw : v = w
                  · subst hvw
                    have htw1 : t v ≤ 1 := hcase.resolve_left hvy.symm
                    rw [he_even v hw_not_odd]; unfold Nat.dist; omega
                  · rw [he_odd v (hne_w_odd v hvw)]; unfold Nat.dist; omega
            _ = (Finset.univ.erase y).card := by simp
            _ = Fintype.card W - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
        omega
      · have hsum_le : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤
            Fintype.card W - 1 := by
          calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)
              ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                  have htv : t v ≤ 2 := ht v hvy
                  by_cases hvw : v = w
                  · subst hvw
                    have htw1 : t v ≤ 1 := hcase.resolve_left hvy.symm
                    rw [he_even v hw_not_odd]; unfold Nat.dist; omega
                  · rw [he_odd v (hne_w_odd v hvw)]; unfold Nat.dist; omega
            _ = (Finset.univ.erase y).card := by simp
            _ = Fintype.card W - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
        have hey_le1 : endCount L y ≤ 1 := by
          by_cases hyw : y = w
          · rw [hyw, he_even w hw_not_odd]; omega
          · rw [he_odd y (hne_w_odd y hyw)]
        omega
    · -- y ≠ w AND t w = 2 -> split a path in L at internal vertex w!
      push Not at hcase
      rcases hcase with ⟨hyw, htw_gt1⟩
      have htw2 : t w = 2 := by have := ht w hyw.symm; omega
      -- Since B is connected and |W| ≥ 2, w has some neighbor u!
      have hex_nbr : ∃ u : W, B.Adj w u := by
        obtain ⟨q⟩ := hB w y
        cases q with
        | nil => exact absurd rfl hyw.symm
        | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
      rcases hex_nbr with ⟨u, hwu⟩
      obtain ⟨L', hL', hew', hev'⟩ := exists_split_at_internal hL hwu (he_even w hw_not_odd)
      have hw_mem : w ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hyw.symm, Finset.mem_univ w⟩
      have hsum_le : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L' v) (t v) ≤
          Fintype.card W - 2 := by
        rw [← Finset.add_sum_erase (Finset.univ.erase y)
          (fun v => Nat.dist (endCount L' v) (t v)) hw_mem]
        have hw_zero : Nat.dist (endCount L' w) (t w) = 0 := by rw [hew', htw2]; simp
        rw [hw_zero, zero_add]
        calc ∑ v ∈ (Finset.univ.erase y).erase w, Nat.dist (endCount L' v) (t v)
            ≤ ∑ _v ∈ (Finset.univ.erase y).erase w, 1 := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvw : v ≠ w := (Finset.mem_erase.mp hv).1
                have hvy : v ≠ y := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
                have htv : t v ≤ 2 := ht v hvy
                rw [hev' v hvw, he_odd v (hne_w_odd v hvw)]
                unfold Nat.dist; omega
          _ = ((Finset.univ.erase y).erase w).card := by simp
          _ = Fintype.card W - 2 := by
                rw [Finset.card_erase_of_mem hw_mem,
                  Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
                omega
      have hey' : endCount L' y = 1 := by
        rw [hev' y hyw, he_odd y (hne_w_odd y hyw)]
      refine ⟨L', hL', ?_, ?_⟩ <;> omega

/-- Unconditional proof of `PTree` for every 2-connected graph on 3 vertices (`K₃`). -/
theorem pTree_of_card_three {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) (hcard : Fintype.card W = 3) (h2c : IsTwoConnected B) :
    PTree B := by
  -- Every pair of distinct vertices in a 2-connected graph on 3 vertices is adjacent (B = K₃)!
  have hadj_all : ∀ a b : W, a ≠ b → B.Adj a b := by
    intro a b hab
    have hc_ex : ∃ c : W, c ≠ a ∧ c ≠ b := by
      have hcard_sdiff : (Finset.univ \ ({a, b} : Finset W)).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_pair hab, hcard]
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ ({a, b} : Finset W)).card)
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hc
      exact ⟨c, hc⟩
    rcases hc_ex with ⟨c, hca, hcb⟩
    obtain ⟨w⟩ := h2c.2.2 c ⟨a, hca.symm⟩ ⟨b, hcb.symm⟩
    cases w with
    | nil => exact absurd rfl hab
    | @cons _ d _ hstep _ =>
      have hd_eq : d.1 = b := by
        by_contra hdb
        have h3 : ({a, b, c} : Finset W).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
            Finset.card_pair hcb.symm]
        have huniv : ({a, b, c} : Finset W) = Finset.univ :=
          Finset.eq_univ_of_card _ (h3.trans hcard.symm)
        have hd_mem : d.1 ∈ ({a, b, c} : Finset W) := by rw [huniv]; exact Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
        rcases hd_mem with hda | hdb' | hdc
        · exact hstep.ne (Subtype.ext hda.symm)
        · exact hdb hdb'
        · exact d.2 hdc
      exact hd_eq ▸ hstep
  intro y t ht
  have herase_card : (Finset.univ.erase y).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard]
  obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp herase_card
  have huy : u ≠ y := (Finset.mem_erase.mp (by rw [huv_eq]; simp)).1
  have hvy : v ≠ y := (Finset.mem_erase.mp (by rw [huv_eq]; simp)).1
  have hall : ∀ x : W, x = y ∨ x = u ∨ x = v := by
    intro x
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      have hx : x ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩
      rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx
  have hyu : B.Adj y u := hadj_all y u huy.symm
  have hyv : B.Adj y v := hadj_all y v hvy.symm
  have h_uv : B.Adj u v := hadj_all u v huv
  -- Helper: the 2-path decomposition [y - b - a, y - a] for any ordering (a, b) of {u, v}!
  have h2path : ∀ a b : W, a ≠ b → a ≠ y → b ≠ y → (∀ x : W, x = y ∨ x = a ∨ x = b) →
      ∃ L : List (PathPiece B), IsPathListDecomp B L ∧
        endCount L y = 2 ∧ endCount L a = 2 ∧ endCount L b = 0 := by
    intro a b hab hay hby hall'
    have hya : B.Adj y a := hadj_all y a hay.symm
    have hyb : B.Adj y b := hadj_all y b hby.symm
    have hba : B.Adj b a := hadj_all b a hab.symm
    let P₁ : PathPiece B :=
      { fst := y
        snd := a
        walk := Walk.cons hyb (Walk.cons hba Walk.nil)
        isPath := Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.symm]))
          (by simp [hby.symm, hay.symm])
        ne_ends := hay.symm }
    let P₂ : PathPiece B :=
      { fst := y
        snd := a
        walk := Walk.cons hya Walk.nil
        isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hay.symm])
        ne_ends := hay.symm }
    refine ⟨[P₁, P₂], ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_pair]
      rw [Set.disjoint_left]
      intro e he1 he2
      simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at he1 he2
      rw [he2] at he1
      rcases he1 with h | h
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact hab h1
        · exact hby h1.symm
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
        · exact hby h1.symm
        · exact hab h1
    · ext e
      induction e using Sym2.ind with | _ p q =>
      simp only [edgeUnion_cons, edgeUnion_nil, Set.union_empty, P₁, P₂,
        Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, Set.mem_union]
      constructor
      · rintro ((h | h) | h)
        · rw [h]; exact hyb
        · rw [h]; exact hba
        · rw [h]; exact hya
      · intro hpq
        rw [SimpleGraph.mem_edgeSet] at hpq
        rcases hall' p with rfl | rfl | rfl <;> rcases hall' q with rfl | rfl | rfl
        · exact absurd rfl hpq.ne
        · exact Or.inr rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr Sym2.eq_swap
        · exact absurd rfl hpq.ne
        · exact Or.inl (Or.inr Sym2.eq_swap)
        · exact Or.inl (Or.inl Sym2.eq_swap)
        · exact Or.inl (Or.inr rfl)
        · exact absurd rfl hpq.ne
    · simp [endCount_cons, P₁, P₂]
    · simp [endCount_cons, P₁, P₂]
    · simp [endCount_cons, P₁, P₂, hby, hab.symm]
  -- Case split on (t u, t v) ∈ {0, 1, 2}²!
  have htu : t u ≤ 2 := ht u huy
  have htv : t v ≤ 2 := ht v hvy
  by_cases hboth2 : t u = 2 ∧ t v = 2
  · -- 3 single-edge paths [y-u, u-v, v-y]: endCount = (2, 2, 2)!
    let E₁ : PathPiece B := ⟨y, u, Walk.cons hyu Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [huy.symm]), huy.symm⟩
    let E₂ : PathPiece B := ⟨u, v, Walk.cons h_uv Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [huv]), huv⟩
    let E₃ : PathPiece B := ⟨v, y, Walk.cons hyv.symm Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hvy]), hvy⟩
    have hne12 : s(y, u) ≠ s(u, v) := by
      intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact huy h1.symm; exact hvy h1.symm]
    have hne13 : s(y, u) ≠ s(v, y) := by
      intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> [exact hvy h1.symm; exact huv h1]
    have hne23 : s(u, v) ≠ s(v, y) := by
      intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact huv h1; exact huy h1]
    have hdec : IsPathListDecomp B [E₁, E₂, E₃] := by
      constructor
      · rw [PairwiseEdgeDisj]
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_pair.mpr ?_⟩
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQ'
          · rw [Set.disjoint_left]; intro e h1 h2
            simp [E₁, E₂] at h1 h2; exact hne12 (h1.symm.trans h2)
          · rw [List.mem_singleton.mp hQ', Set.disjoint_left]; intro e h1 h2
            simp [E₁, E₃] at h1 h2; exact hne13 (h1.symm.trans h2)
        · rw [Set.disjoint_left]; intro e h1 h2
          simp [E₂, E₃] at h1 h2; exact hne23 (h1.symm.trans h2)
      · ext e
        induction e using Sym2.ind with | _ p q =>
        simp only [edgeUnion_cons, edgeUnion_nil, Set.union_empty, E₁, E₂, E₃,
          Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_singleton,
          Set.mem_union]
        constructor
        · rintro (h | h | h)
          · rw [h]; exact hyu
          · rw [h]; exact h_uv
          · rw [h]; exact hyv.symm
        · intro hpq
          rw [SimpleGraph.mem_edgeSet] at hpq
          rcases hall p with rfl | rfl | rfl <;> rcases hall q with rfl | rfl | rfl
          · exact absurd rfl hpq.ne
          · exact Or.inl rfl
          · exact Or.inr (Or.inr Sym2.eq_swap)
          · exact Or.inl Sym2.eq_swap
          · exact absurd rfl hpq.ne
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact absurd rfl hpq.ne
    have hey : endCount [E₁, E₂, E₃] y = 2 := by simp [endCount_cons, E₁, E₂, E₃, huy.symm, hvy.symm]
    have heu : endCount [E₁, E₂, E₃] u = 2 := by simp [endCount_cons, E₁, E₂, E₃, huy, huv]
    have hev : endCount [E₁, E₂, E₃] v = 2 := by simp [endCount_cons, E₁, E₂, E₃, hvy, huv.symm]
    refine ⟨[E₁, E₂, E₃], hdec, ?_, ?_⟩
    · rw [huv_eq, Finset.sum_pair huv, heu, hev, hboth2.1, hboth2.2, hcard]; simp
    · rw [huv_eq, Finset.sum_pair huv, hey, heu, hev, hboth2.1, hboth2.2, hcard]; simp
  · by_cases hge : t v ≤ t u
    · obtain ⟨L, hdec, hey, heu, hev⟩ := h2path u v huv huy hvy hall
      refine ⟨L, hdec, ?_, ?_⟩
      · rw [huv_eq, Finset.sum_pair huv, heu, hev, hcard]; unfold Nat.dist; omega
      · rw [huv_eq, Finset.sum_pair huv, hey, heu, hev, hcard]; unfold Nat.dist; omega
    · have hall_sw : ∀ x : W, x = y ∨ x = v ∨ x = u := fun x => by
        rcases hall x with rfl | rfl | rfl <;> tauto
      obtain ⟨L, hdec, hey, hev, heu⟩ := h2path v u huv.symm hvy huy hall_sw
      refine ⟨L, hdec, ?_, ?_⟩
      · rw [huv_eq, Finset.sum_pair huv, heu, hev, hcard]; unfold Nat.dist; omega
      · rw [huv_eq, Finset.sum_pair huv, hey, heu, hev, hcard]; unfold Nat.dist; omega

/-! ## 4. Complete Reduction to 2-Connected Blocks with `k ≥ 4` and `≥ 2` Even Vertices -/

/-- Statement of Lovász's 1968 Path-and-Cycle Decomposition Theorem on `SimpleGraph (Fin m)`
(matching `C6LovaszBase`). -/
def Lovasz1968 : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
    ∃ D : Finset H.Subgraph,
      (∀ K ∈ D, IsPathOrCycle K) ∧
      IsDecomposition H D ∧
      D.card ≤ m / 2

/-- **Grand Reduction Theorem (`erdos_583_of_pTree_twoConnected_two_even`):**
Conditional on Lovász's 1968 theorem (`Lovasz1968`), ALL of `Erdos583.erdos_583` reduces to
`PTree B` ONLY for 2-connected graphs `B : SimpleGraph (Fin k)` with `k ≥ 4` and at least `2`
even-degree vertices! -/
theorem erdos_583_of_pTree_twoConnected_two_even
    (hLov : Lovasz1968)
    (hTwoEven : ∀ (k : ℕ) (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
      4 ≤ k → IsTwoConnected B →
      2 ≤ (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card →
      PTree B) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), G.Connected →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  refine erdos_583_of_pTree_twoConnected ?_
  intro k B h2c
  classical
  have hk3 : 3 ≤ k := by simpa using h2c.1
  by_cases hk_eq3 : k = 3
  · exact pTree_of_card_three B (by rw [Fintype.card_fin, hk_eq3]) h2c
  · have hk4 : 4 ≤ k := by omega
    by_cases h2ev : 2 ≤ (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card
    · exact hTwoEven k B hk4 h2c h2ev
    · -- At most 1 even-degree vertex -> Lovász 1968 + all_paths_of_lovasz_decomp -> PTree B!
      have hodd_many : Fintype.card (Fin k) - 1 ≤ (oddVerts B).card := by
        have hpart : (oddVerts B).card +
            (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card = k := by
          have hcompl : Finset.univ.filter (fun v : Fin k => Even (B.degree v)) =
              Finset.univ \ oddVerts B := by
            ext v
            simp only [oddVerts, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Nat.not_odd_iff_even]
          rw [hcompl, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]
        rw [Fintype.card_fin]
        omega
      obtain ⟨D, hPC, hD, hCard⟩ := hLov k B
      have hAllPaths : ∀ H ∈ D, Erdos583.IsPathSubgraph H :=
        all_paths_of_lovasz_decomp B hodd_many hPC hD (by simpa using hCard)
      obtain ⟨L, hL, hlen⟩ := pathListDecomp_of_finset hAllPaths hD
      exact pTree_of_at_most_one_even_decomp B h2c.2.1 (by rw [Fintype.card_fin]; omega)
        hodd_many hL (le_trans hlen (by simpa using hCard))

end Erdos583.C5BlockExt
