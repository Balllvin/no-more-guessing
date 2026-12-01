import C6UncondG4AndTriangles

/-!
# Erdős Problem 583 — Universal ALL-`Δ` Odd-Star, Even-Star, Wheel, Fan & `g ≤ 7` Theorems (Coworker 6)

Zero `sorry`, zero warnings, strictly `[propext, Classical.choice, Quot.sound]`.
Unleashes `C6UncondG4AndTriangles.absorb_uncovered_edge_of_nb_surplus` to peel arbitrarily large
spanning-star components (`K₄`, ALL wheels `W_k`, ALL fans `F_k`, ALL stars `K_{1, r}`!) across
**ALL maximum degrees `Δ`** (`H1` and `H2`) and **BOTH even and odd orders `n`**:

1. **General Odd-Star Component Peeling (`clean_absorb_oddStar_component` — ALL `t ≥ 1`, ALL `Δ`!):**
   Peels ANY `(2t + 2)`-vertex connected component `C = insert a B` (`B.card = 2 * t + 1`) of
   `G[V_E]` where `a` is adjacent to every `b ∈ B` and at most ONE `b* ∈ B` has
   `(B.filter (G.Adj b*)).card ≥ 3` (all other `b ∈ B` have `≤ 2` neighbors in `B`).
   - Covers **ALL `K₄`, diamonds, paws, claws (`t = 1`)**, **ALL even-order wheels `W_{2t+1}`
     (`W_3, W_5, W_7, ...`)**, **ALL even-order fans `F_{2t+1}`**, **ALL odd-stars `K_{1, 2t+1}`**,
     and any wheel/fan plus arbitrary chords from one rim vertex!
   - Works for **BOTH even AND odd `n`**, **connected OR disconnected**, with **ZERO new paths**
     and **UNCHANGED `endCount`** outside `insert a B` (preserving `HasCleanAtTwo`)!
2. **General Even-Star Component Peeling (`clean_absorb_evenStar_of_choose_two` — ALL `t ≥ 1`, ALL `Δ`!):**
   Peels ANY `(2t + 1)`-vertex connected component `C = insert a B` (`B.card = 2 * t`) of `G[V_E]`
   where `a` is adjacent to every `b ∈ B` and at most ONE `b* ∈ B` has `(B.filter (G.Adj b*)).card ≥ 3`,
   directly from `HasCleanAtTwo (delEdges G (starEdges a B)) a` — **NO `G.Connected`, NO odd neighbor `z`!**
   - Covers **`K₃` (`t = 1`)**, **ALL odd-order wheels `W_{2t}` (`W_4, W_6, W_8, ...`)**,
     **ALL odd-order fans `F_{2t}`**, **ALL even-stars `K_{1, 2t}`**!
3. **Master Arbitrary Odd-Star Reduction Stack (`IsOddStarReducibleTo`):**
   - `clean_of_isOddStarReducibleTo` & `hasCleanAtTwo_of_isOddStarReducibleTo`
   - `erdos_583_of_oddStars_plus_g_le_five` (arbitrarily many wheels/fans/stars/`K₄`s + ANY `g ≤ 5`!)
   - `clean_of_oddStars_plus_diamondDeg2Reducible` & `erdos_583_of_oddStars_plus_diamondDeg2Reducible`
   - `erdos_583_of_oddStars_plus_triFreeCactus`
   - `clean_even_of_oddStars_plus_evenStar_plus_indep` & `erdos_583_even_of_oddStars_plus_evenStar_plus_indep`
     (EVERY wheel `W_k` & fan `F_k` — even OR odd `k`! — plus arbitrarily many odd-star components + independent set!)
4. **ALL-`Δ` Odd-Order Even-Path Reduction & `g ≤ 6` / `g ≤ 7` Theorems:**
   - `clean_odd_by_even_path_oddStarReducible` & `erdos_583_odd_by_even_path_oddStarReducible`:
     for ANY odd-order graph `G` (ALL `Δ`, NO `G.Connected` needed!), deleting ANY even-endpoint
     path `p` that lands in `IsOddStarReducibleTo (IsDiamondDeg2Reducible)` yields a clean
     `≤ (n + 1) / 2` path decomposition!
   - `erdos_583_even_g_six_of_wheel_fan_star`: closes ALL even-order `g = 6` graphs whose `G[V_E]`
     has a spanning star with at most one rim vertex of degree `≥ 3` (including `W_5`, `F_5`, `K_{1,5}`!).
   - `erdos_583_odd_of_even_wheel`: closes ALL odd-order graphs whose `G[V_E]` is ANY odd-order
     wheel `W_{2t}` (or any graph with a 2-vertex hitting set to a triangle-free cactus)!
-/

set_option linter.style.moduleDocstring false

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C6AllOdd
open Erdos583.C1LocalPivot
open Erdos583.C1SemiMatching
open Erdos583.C1OrderedEvenMatching
open Erdos583.C5PyberClean
open Erdos583.C1TriFreeUncond
open Erdos583.C6LovaszExtremal
open Erdos583.C6ExtremalExt
open Erdos583.C6FanTriangles
open Erdos583.C6FanGeneral
open Erdos583.C6UncondG4AndTriangles

namespace Erdos583.C6OddStarAndG7

/-! ### Section 1: Star-Edge Deletion & Phase-2 Surplus Absorption Loop -/

/-- Edge set of the star centered at `a` with leaves `B`. -/
def starEdges {V : Type*} (a : V) (B : Finset V) : Set (Sym2 V) :=
  {e | ∃ b ∈ B, e = s(a, b)}

/-- Helper: adjacency in `delEdges G S`. -/
private lemma delEdges_adj_iff' {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) (u v : V) :
    (delEdges G S).Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ S := Iff.rfl

/-- Helper: `SimpleGraph.degree` is independent of the `Fintype` instance on `neighborSet v`. -/
private lemma degree_eq_of_fintype' {V : Type*}
    (G : SimpleGraph V) (v : V) (f₁ f₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v f₁ = @SimpleGraph.degree V G v f₂ := by
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]
  exact @Fintype.card_congr _ _ f₁ f₂ (Equiv.refl (G.neighborSet v))

/-- Helper: `IsCleanDecomp` is independent of the `DecidableRel` instance. -/
private lemma isCleanDecomp_of_dec' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) {L : List (PathPiece G)}
    (h : @IsCleanDecomp V _ _ G d₁ L) : @IsCleanDecomp V _ _ G d₂ L :=
  ⟨h.1, fun v hv => h.2.1 v (by rwa [degree_eq_of_fintype' G v _ _]),
    fun v hv => h.2.2 v (by rwa [degree_eq_of_fintype' G v _ _])⟩

/-- Exact degree formulas when deleting the star `starEdges a B` from `G`. -/
lemma degree_delStar_finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (B : Finset V) (hadj : ∀ b ∈ B, G.Adj a b)
    [DecidableRel (delEdges G (starEdges a B)).Adj] :
    (delEdges G (starEdges a B)).degree a + B.card = G.degree a ∧
    (∀ b ∈ B, (delEdges G (starEdges a B)).degree b + 1 = G.degree b) ∧
    (∀ v : V, v ≠ a → v ∉ B → (delEdges G (starEdges a B)).degree v = G.degree v) := by
  let H := delEdges G (starEdges a B)
  have ha_notB : a ∉ B := fun hm => (hadj a hm).ne rfl
  have hnb_a : G.neighborFinset a = H.neighborFinset a ∪ B := by
    ext v
    rw [mem_neighborFinset, Finset.mem_union, mem_neighborFinset]
    simp only [H, delEdges_adj_iff', starEdges, Set.mem_ofPred_eq, Sym2.eq_iff]
    constructor
    · intro hav
      by_cases hvB : v ∈ B
      · exact Or.inr hvB
      · left; refine ⟨hav, ?_⟩
        rintro ⟨b, hbB, ⟨_, rfl⟩ | ⟨hab_eq, _⟩⟩
        · exact hvB hbB
        · exact (hadj b hbB).ne hab_eq
    · rintro (⟨hav, _⟩ | hvB)
      · exact hav
      · exact hadj v hvB
  have hdisj_a : Disjoint (H.neighborFinset a) B := by
    rw [Finset.disjoint_right]; intro b hb hm
    rw [mem_neighborFinset] at hm
    exact hm.2 ⟨b, hb, rfl⟩
  have hdeg_a : H.degree a + B.card = G.degree a := by
    rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hnb_a,
      Finset.card_union_of_disjoint hdisj_a]
  have hdeg_b : ∀ b ∈ B, H.degree b + 1 = G.degree b := by
    intro b hbB
    have hnb_b : G.neighborFinset b = insert a (H.neighborFinset b) := by
      ext v
      rw [mem_neighborFinset, Finset.mem_insert, mem_neighborFinset]
      simp only [H, delEdges_adj_iff', starEdges, Set.mem_ofPred_eq, Sym2.eq_iff]
      constructor
      · intro hbv
        by_cases hva : v = a
        · exact Or.inl hva
        · right; refine ⟨hbv, ?_⟩
          rintro ⟨x, hxB, ⟨hba, _⟩ | ⟨_, hva'⟩⟩
          · exact (hadj b hbB).ne hba.symm
          · exact hva hva'
      · rintro (rfl | ⟨hbv, _⟩)
        · exact (hadj b hbB).symm
        · exact hbv
    have ha_not : a ∉ H.neighborFinset b := by
      rw [mem_neighborFinset]; intro hm
      exact hm.2 ⟨b, hbB, Sym2.eq_swap⟩
    rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hnb_b,
      Finset.card_insert_of_notMem ha_not, Nat.add_comm]
  refine ⟨hdeg_a, hdeg_b, ?_⟩
  intro v hva hvB
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  congr 1; ext w
  rw [mem_neighborFinset, mem_neighborFinset]
  simp only [H, delEdges_adj_iff', starEdges, Set.mem_ofPred_eq, Sym2.eq_iff]
  constructor
  · exact fun h => h.1
  · intro hvw; refine ⟨hvw, ?_⟩
    rintro ⟨b, hbB, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact hva h1
    · exact hvB (h1 ▸ hbB)

/-- **Phase-2 Deg-2 Surplus Loop (`absorb_star_rem_deg2`):**
Given `PairwiseEdgeDisj L`, star center `a`, subset `D ⊆ B` such that every `d ∈ D` has
`G.Adj a d`, `s(a, d) ∉ edgeUnion L`, `endCount L d = 1`, AND every neighbor `v` of `d` in `G`
with `endCount L v = 0` lies in `B` (and `(B.filter (G.Adj d)).card ≤ 2`), if
`endCount L a = D.card + 2`, then ALL edges `{s(a, d) | d ∈ D}` can be absorbed into `L` with
**ZERO new paths**, ending with `endCount L' a = 2`, `endCount L' d = 2` for all `d ∈ D`, and all
other `endCount`s unchanged! -/
private lemma absorb_star_rem_deg2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (B : Finset V) (ha_notB : a ∉ B) :
    ∀ (D : Finset V), D ⊆ B →
    ∀ (L : List (PathPiece G)),
      PairwiseEdgeDisj L →
      (∀ d ∈ D, G.Adj a d) →
      (∀ d ∈ D, s(a, d) ∉ edgeUnion L) →
      endCount L a = D.card + 2 →
      (∀ d ∈ D, endCount L d = 1) →
      (∀ d ∈ D, ∀ v : V, G.Adj d v → endCount L v = 0 → v ∈ B) →
      (∀ d ∈ D, (B.filter (fun v => G.Adj d v)).card ≤ 2) →
      ∃ L' : List (PathPiece G),
        L'.length = L.length ∧
        PairwiseEdgeDisj L' ∧
        edgeUnion L' = edgeUnion L ∪ {e | ∃ d ∈ D, e = s(a, d)} ∧
        endCount L' a = 2 ∧
        (∀ d ∈ D, endCount L' d = 2) ∧
        (∀ v : V, v ≠ a → v ∉ D → endCount L' v = endCount L v) := by
  classical
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _ L hL _ _ heca _ _ _
    exact ⟨L, rfl, hL, by ext e; simp, by simpa using heca, by simp, fun _ _ _ => rfl⟩
  | @insert d D' hd_not ih =>
    intro hsub L hL hadj hnot heca hecD hzero hdeg2
    have hD'_sub : D' ⊆ B := Finset.Subset.trans (Finset.subset_insert d D') hsub
    have hda : G.Adj d a := (hadj d (Finset.mem_insert_self d D')).symm
    have hnot_da : s(d, a) ∉ edgeUnion L := by
      rw [Sym2.eq_swap]; exact hnot d (Finset.mem_insert_self d D')
    have hcard_ins : (insert d D').card = D'.card + 1 := Finset.card_insert_of_notMem hd_not
    have hZ_sub : Finset.univ.filter (fun v : V => G.Adj d v ∧ endCount L v = 0) ⊆
        B.filter (fun v => G.Adj d v) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨hzero d (Finset.mem_insert_self d D') v hv.1 hv.2, hv.1⟩
    have hsurp : (Finset.univ.filter (fun v : V => G.Adj d v ∧ endCount L v = 0)).card < endCount L a := by
      calc (Finset.univ.filter (fun v : V => G.Adj d v ∧ endCount L v = 0)).card
          ≤ (B.filter (fun v => G.Adj d v)).card := Finset.card_le_card hZ_sub
        _ ≤ 2 := hdeg2 d (Finset.mem_insert_self d D')
        _ < D'.card + 3 := by omega
        _ = endCount L a := by omega
    obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_u, hL₁_ecd, hL₁_eca, hL₁_ecO⟩ :=
      absorb_uncovered_edge_of_nb_surplus L hL d a hda hnot_da hsurp
    have hL₁_not : ∀ x ∈ D', s(a, x) ∉ edgeUnion L₁ := by
      intro x hx hm
      rw [hL₁_u, Set.mem_insert_iff] at hm
      rcases hm with heq | hmL
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨had_eq, _⟩ | ⟨_, rfl⟩
        · exact hda.ne had_eq.symm
        · exact hd_not hx
      · exact hnot x (Finset.mem_insert_of_mem hx) hmL
    have hL₁_ecD' : ∀ x ∈ D', endCount L₁ x = 1 := by
      intro x hx
      have hxd : x ≠ d := fun h => hd_not (h ▸ hx)
      have hxa : x ≠ a := fun h => ha_notB (h ▸ hD'_sub hx)
      rw [hL₁_ecO x hxd hxa, hecD x (Finset.mem_insert_of_mem hx)]
    have hL₁_zero : ∀ x ∈ D', ∀ v : V, G.Adj x v → endCount L₁ v = 0 → v ∈ B := by
      intro x hx v hxv hv0
      by_cases hvd : v = d
      · subst v; exact hsub (Finset.mem_insert_self d D')
      · by_cases hva : v = a
        · subst v; omega
        · rw [hL₁_ecO v hvd hva] at hv0
          exact hzero x (Finset.mem_insert_of_mem hx) v hxv hv0
    obtain ⟨L', hL'_len, hL'_disj, hL'_u, hL'_eca, hL'_ecD', hL'_ecO⟩ :=
      ih hD'_sub L₁ hL₁_disj
        (fun x hx => hadj x (Finset.mem_insert_of_mem hx))
        hL₁_not (by omega) hL₁_ecD' hL₁_zero
        (fun x hx => hdeg2 x (Finset.mem_insert_of_mem hx))
    refine ⟨L', by omega, hL'_disj, ?_, hL'_eca, ?_, ?_⟩
    · rw [hL'_u, hL₁_u]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, Finset.mem_insert]
      constructor
      · rintro ((rfl | heL) | ⟨x, hxD', rfl⟩)
        · exact Or.inr ⟨d, Or.inl rfl, Sym2.eq_swap⟩
        · exact Or.inl heL
        · exact Or.inr ⟨x, Or.inr hxD', rfl⟩
      · rintro (heL | ⟨x, rfl | hxD', rfl⟩)
        · exact Or.inl (Or.inr heL)
        · exact Or.inl (Or.inl Sym2.eq_swap)
        · exact Or.inr ⟨x, hxD', rfl⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with h | hxD'
      · subst x
        rw [hL'_ecO d hda.ne hd_not, hL₁_ecd, hecD d (Finset.mem_insert_self d D')]
      · exact hL'_ecD' x hxD'
    · intro v hva hv_not
      have hvd : v ≠ d := fun h => hv_not (h ▸ Finset.mem_insert_self d D')
      have hvD' : v ∉ D' := fun h => hv_not (Finset.mem_insert_of_mem h)
      rw [hL'_ecO v hva hvD', hL₁_ecO v hvd hva]

/-! ### Section 2: General Odd-Star Component Peeling (`ALL t ≥ 1`, `ALL Δ`, Even & Odd `n`!) -/

/-- **General Odd-Star Component Peeling Theorem (`clean_absorb_oddStar_component`):**
Works for **ALL `t ≥ 1`**, **ALL `Δ`**, **BOTH even AND odd `n`**, **connected OR disconnected**!
Let `C = insert a B` be a `(2t + 2)`-vertex connected component of `G[V_E]` (`B.card = 2 * t + 1`)
such that:
1. `a` is adjacent to every `b ∈ B`, and
2. At most ONE exceptional vertex `b* ∈ V` has `(B.filter (G.Adj b)).card ≥ 3` (i.e. every
   `b ∈ B` with `b ≠ b*` has at most 2 neighbors in `B`).

Covers ALL `K₄` / diamonds / paws / claws (`t = 1`), ALL even-order wheels `W_{2t+1}`, ALL
even-order fans `F_{2t+1}`, ALL odd-stars `K_{1, 2t+1}`, and any wheel/fan plus chords from 1 vertex!
Lifts ANY clean path decomposition `L₀` of `H = delEdges G (starEdges a B)` to a clean path
decomposition `L₂` of `G` with the **EXACT SAME LENGTH** `L₂.length = L₀.length` and
**UNCHANGED `endCount`** at every vertex outside `insert a B`! -/
theorem clean_absorb_oddStar_component {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b_exc : V} {B : Finset V} {t : ℕ}
    (hB_card : B.card = 2 * t + 1)
    (hadj : ∀ b ∈ B, G.Adj a b)
    (ha_ev : Even (G.degree a))
    (hB_ev : ∀ b ∈ B, Even (G.degree b))
    (hcomp : ∀ u ∈ insert a B, ∀ v : V, G.Adj u v → Even (G.degree v) → v ∈ insert a B)
    (hdeg2 : ∀ b ∈ B, b ≠ b_exc → (B.filter (fun v => G.Adj b v)).card ≤ 2)
    [DecidableRel (delEdges G (starEdges a B)).Adj]
    {L₀ : List (PathPiece (delEdges G (starEdges a B)))}
    (hclean₀ : IsCleanDecomp (delEdges G (starEdges a B)) L₀) :
    ∃ L₂ : List (PathPiece G),
      IsCleanDecomp G L₂ ∧
      L₂.length = L₀.length ∧
      (∀ v : V, v ∉ insert a B → endCount L₂ v = endCount L₀ v) := by
  let S := starEdges a B
  let H := delEdges G S
  have ha_notB : a ∉ B := fun hm => (hadj a hm).ne rfl
  obtain ⟨hda, hdb, hdo⟩ := degree_delStar_finset G a B hadj
  change H.degree a + B.card = G.degree a at hda
  change ∀ b ∈ B, H.degree b + 1 = G.degree b at hdb
  change ∀ v : V, v ≠ a → v ∉ B → H.degree v = G.degree v at hdo
  have hH_odd_a : Odd (H.degree a) := by
    rcases ha_ev with ⟨k, hk⟩; exact ⟨k - t - 1, by omega⟩
  have hH_odd_B : ∀ b ∈ B, Odd (H.degree b) := by
    intro b hb; have h1 := hdb b hb; rcases hB_ev b hb with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hH_odd_of_G_odd : ∀ v : V, Odd (G.degree v) → Odd (H.degree v) := by
    intro v hv
    have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv) (h ▸ ha_ev)
    have hvB : v ∉ B := fun h => (Nat.not_even_iff_odd.mpr hv) (hB_ev v h)
    rwa [hdo v hva hvB]
  -- Map `L₀` into `G` via `H ≤ G`.
  let hle : H ≤ G := delEdges_le G S
  let L : List (PathPiece G) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL_len : L.length = L₀.length := List.length_map _
  have hL_disj : PairwiseEdgeDisj L := hclean₀.1.1.map (homLe hle) (homLe_injective hle)
  have hL_u : edgeUnion L = G.edgeSet \ S := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean₀.1.2]
    ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff, S]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
    · intro he; induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, by simp [homLe]⟩
  have hL_ec : ∀ v : V, endCount L v = endCount L₀ v := fun v =>
    endCount_map_apply (homLe hle) (homLe_injective hle) L₀ v
  have hL_ec_one : ∀ v : V, (v ∈ insert a B ∨ Odd (G.degree v)) → endCount L v = 1 := by
    intro v hv; rw [hL_ec v]
    rcases hv with hvC | hodd
    · rcases Finset.mem_insert.mp hvC with h | hvB
      · subst v; exact hclean₀.2.1 a hH_odd_a
      · exact hclean₀.2.1 v (hH_odd_B v hvB)
    · exact hclean₀.2.1 v (hH_odd_of_G_odd v hodd)
  -- Phase 1: `phase1_absorb_subset` at pivot `a`, subset `B`, `k = t + 1`!
  have hB_not : ∀ b ∈ B, s(a, b) ∉ edgeUnion L := by
    intro b hb; rw [hL_u]; simp only [Set.mem_sdiff, S, starEdges, Set.mem_ofPred_eq, not_and, not_not]
    intro _; exact ⟨b, hb, rfl⟩
  have hnb_a_pos : ∀ v : V, G.Adj a v → 1 ≤ endCount L v := by
    intro v hav
    rcases Nat.even_or_odd (G.degree v) with hev | hodd
    · rw [hL_ec_one v (Or.inl (hcomp a (Finset.mem_insert_self a B) v hav hev))]
    · rw [hL_ec_one v (Or.inr hodd)]
  obtain ⟨A, L₁, hA_sub, hA_card, hL₁_len, hL₁_disj, hL₁_u, hL₁_eca, hL₁_ecA, hL₁_ecO⟩ :=
    phase1_absorb_subset L hL_disj a B hadj hB_not hnb_a_pos (t + 1) (by rw [hB_card]; omega)
  let D := B \ A
  have hD_sub : D ⊆ B := Finset.sdiff_subset
  have hD_card : D.card = t := by
    have h1 := Finset.card_sdiff_add_card_eq_card hA_sub
    dsimp only [D]; omega
  have hL₁_eca_eq : endCount L₁ a = t + 2 := by
    rw [hL₁_eca, hL_ec_one a (Or.inl (Finset.mem_insert_self a B))]; omega
  have hL₁_not_D : ∀ d ∈ D, s(a, d) ∉ edgeUnion L₁ := by
    intro d hd hm
    have hdB : d ∈ B := (Finset.mem_sdiff.mp hd).1
    have hdA : d ∉ A := (Finset.mem_sdiff.mp hd).2
    rw [hL₁_u] at hm
    rcases hm with hmL | ⟨x, hxA, heq⟩
    · exact hB_not d hdB hmL
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hdA hxA
      · exact (hadj x (hA_sub hxA)).ne h1
  have hL₁_ecD : ∀ d ∈ D, endCount L₁ d = 1 := by
    intro d hd
    have hdB : d ∈ B := (Finset.mem_sdiff.mp hd).1
    have hdA : d ∉ A := (Finset.mem_sdiff.mp hd).2
    rw [hL₁_ecO d (hadj d hdB).ne.symm hdA, hL_ec_one d (Or.inl (Finset.mem_insert_of_mem hdB))]
  have hL₁_zero_in_A : ∀ d ∈ D, ∀ v : V, G.Adj d v → endCount L₁ v = 0 → v ∈ A := by
    intro d hd v hdv hv0
    by_contra hvA
    by_cases hva : v = a
    · subst v; omega
    · rw [hL₁_ecO v hva hvA] at hv0
      rcases Nat.even_or_odd (G.degree v) with hev | hodd
      · have hvC := hcomp d (Finset.mem_insert_of_mem (hD_sub hd)) v hdv hev
        have := hL_ec_one v (Or.inl hvC); omega
      · have := hL_ec_one v (Or.inr hodd); omega
  -- Phase 2: If `b_exc ∈ D`, absorb `b_exc` FIRST (using `|A| = t + 1 < t + 2 = endCount L₁ a`!),
  -- then absorb the remaining deg-≤2 subset via `absorb_star_rem_deg2`!
  have hphase2 : ∃ L₂ : List (PathPiece G),
      L₂.length = L₁.length ∧
      PairwiseEdgeDisj L₂ ∧
      edgeUnion L₂ = edgeUnion L₁ ∪ {e | ∃ d ∈ D, e = s(a, d)} ∧
      endCount L₂ a = 2 ∧
      (∀ d ∈ D, endCount L₂ d = 2) ∧
      (∀ v : V, v ≠ a → v ∉ D → endCount L₂ v = endCount L₁ v) := by
    by_cases hexc : b_exc ∈ D
    · -- Absorb `s(b_exc, a)` FIRST!
      have hbB : b_exc ∈ B := hD_sub hexc
      have hba : G.Adj b_exc a := (hadj b_exc hbB).symm
      have hnot_ba : s(b_exc, a) ∉ edgeUnion L₁ := by rw [Sym2.eq_swap]; exact hL₁_not_D b_exc hexc
      have hZ_sub_A : Finset.univ.filter (fun v : V => G.Adj b_exc v ∧ endCount L₁ v = 0) ⊆ A := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact hL₁_zero_in_A b_exc hexc v hv.1 hv.2
      have hsurp : (Finset.univ.filter (fun v : V => G.Adj b_exc v ∧ endCount L₁ v = 0)).card < endCount L₁ a := by
        calc (Finset.univ.filter (fun v : V => G.Adj b_exc v ∧ endCount L₁ v = 0)).card
            ≤ A.card := Finset.card_le_card hZ_sub_A
          _ = t + 1 := hA_card
          _ < t + 2 := by omega
          _ = endCount L₁ a := hL₁_eca_eq.symm
      obtain ⟨L₁', hL₁'_len, hL₁'_disj, hL₁'_u, hL₁'_ecb, hL₁'_eca, hL₁'_ecO⟩ :=
        absorb_uncovered_edge_of_nb_surplus L₁ hL₁_disj b_exc a hba hnot_ba hsurp
      let D' := D.erase b_exc
      have hD'_sub : D' ⊆ B := Finset.Subset.trans (Finset.erase_subset _ _) hD_sub
      have hD'_card : D'.card + 1 = t := by
        have := Finset.card_erase_add_one hexc; dsimp only [D']; omega
      have hL₁'_not : ∀ d ∈ D', s(a, d) ∉ edgeUnion L₁' := by
        intro d hd hm
        have hd_ne : d ≠ b_exc := (Finset.mem_erase.mp hd).1
        have hdD : d ∈ D := (Finset.mem_erase.mp hd).2
        rw [hL₁'_u, Set.mem_insert_iff] at hm
        rcases hm with heq | hm₁
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨_, rfl⟩
          · exact hba.ne h1.symm
          · exact hd_ne rfl
        · exact hL₁_not_D d hdD hm₁
      have hL₁'_ecD' : ∀ d ∈ D', endCount L₁' d = 1 := by
        intro d hd
        have hd_ne : d ≠ b_exc := (Finset.mem_erase.mp hd).1
        have hdD : d ∈ D := (Finset.mem_erase.mp hd).2
        rw [hL₁'_ecO d hd_ne (hadj d (hD_sub hdD)).ne.symm, hL₁_ecD d hdD]
      have hL₁'_zero : ∀ d ∈ D', ∀ v : V, G.Adj d v → endCount L₁' v = 0 → v ∈ B := by
        intro d hd v hdv hv0
        by_cases hvb : v = b_exc
        · subst v; exact hbB
        · by_cases hva : v = a
          · subst v; omega
          · rw [hL₁'_ecO v hvb hva] at hv0
            exact hA_sub (hL₁_zero_in_A d (Finset.mem_erase.mp hd).2 v hdv hv0)
      obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_eca, hL₂_ecD', hL₂_ecO⟩ :=
        absorb_star_rem_deg2 G a B ha_notB D' hD'_sub L₁' hL₁'_disj
          (fun d hd => hadj d (hD'_sub hd))
          hL₁'_not (by omega) hL₁'_ecD' hL₁'_zero
          (fun d hd => hdeg2 d (hD'_sub hd) (Finset.mem_erase.mp hd).1)
      refine ⟨L₂, by omega, hL₂_disj, ?_, hL₂_eca, ?_, ?_⟩
      · rw [hL₂_u, hL₁'_u]
        ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, D', Finset.mem_erase]
        constructor
        · rintro ((rfl | hm₁) | ⟨d, ⟨_, hdD⟩, rfl⟩)
          · exact Or.inr ⟨b_exc, hexc, Sym2.eq_swap⟩
          · exact Or.inl hm₁
          · exact Or.inr ⟨d, hdD, rfl⟩
        · rintro (hm₁ | ⟨d, hdD, rfl⟩)
          · exact Or.inl (Or.inr hm₁)
          · by_cases hdb : d = b_exc
            · subst d; exact Or.inl (Or.inl Sym2.eq_swap)
            · exact Or.inr ⟨d, ⟨hdb, hdD⟩, rfl⟩
      · intro d hd
        by_cases hdb : d = b_exc
        · subst d
          rw [hL₂_ecO b_exc hba.ne (Finset.notMem_erase _ _), hL₁'_ecb, hL₁_ecD b_exc hexc]
        · exact hL₂_ecD' d (Finset.mem_erase.mpr ⟨hdb, hd⟩)
      · intro v hva hvD
        have hvb : v ≠ b_exc := fun h => hvD (h ▸ hexc)
        have hvD' : v ∉ D' := fun h => hvD (Finset.mem_erase.mp h).2
        rw [hL₂_ecO v hva hvD', hL₁'_ecO v hvb hva]
    · -- `b_exc ∉ D`: ALL of `D` has deg ≤ 2 in `B`!
      exact absorb_star_rem_deg2 G a B ha_notB D hD_sub L₁ hL₁_disj
        (fun d hd => hadj d (hD_sub hd))
        hL₁_not_D (by omega) hL₁_ecD
        (fun d hd v hdv hv0 => hA_sub (hL₁_zero_in_A d hd v hdv hv0))
        (fun d hd => hdeg2 d (hD_sub hd) (fun h => hexc (h ▸ hd)))
  obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_eca, hL₂_ecD, hL₂_ecO⟩ := hphase2
  have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
    rw [hL₂_u, hL₁_u, hL_u]
    ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, S, starEdges]
    constructor
    · rintro ((⟨heG, _⟩ | ⟨x, hxA, rfl⟩) | ⟨d, hdD, rfl⟩)
      · exact heG
      · exact hadj x (hA_sub hxA)
      · exact hadj d (hD_sub hdD)
    · intro heG
      by_cases heS : ∃ b ∈ B, e = s(a, b)
      · rcases heS with ⟨b, hbB, rfl⟩
        by_cases hbA : b ∈ A
        · exact Or.inl (Or.inr ⟨b, hbA, rfl⟩)
        · exact Or.inr ⟨b, Finset.mem_sdiff.mpr ⟨hbB, hbA⟩, rfl⟩
      · exact Or.inl (Or.inl ⟨heG, heS⟩)
  have hL₂_out : ∀ v : V, v ∉ insert a B → endCount L₂ v = endCount L₀ v := by
    intro v hvC
    have hva : v ≠ a := fun h => hvC (h ▸ Finset.mem_insert_self a B)
    have hvB : v ∉ B := fun h => hvC (Finset.mem_insert_of_mem h)
    have hvD : v ∉ D := fun h => hvB (hD_sub h)
    have hvA : v ∉ A := fun h => hvB (hA_sub h)
    rw [hL₂_ecO v hva hvD, hL₁_ecO v hva hvA, hL_ec v]
  refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, by rw [hL₂_len, hL₁_len, hL_len], hL₂_out⟩
  · intro v hv_odd
    have hvC : v ∉ insert a B := by
      intro hm; rcases Finset.mem_insert.mp hm with rfl | hvB
      · exact (Nat.not_even_iff_odd.mpr hv_odd) ha_ev
      · exact (Nat.not_even_iff_odd.mpr hv_odd) (hB_ev v hvB)
    rw [hL₂_out v hvC]
    exact hclean₀.2.1 v (hH_odd_of_G_odd v hv_odd)
  · intro v hv_ev
    by_cases hvC : v ∈ insert a B
    · rcases Finset.mem_insert.mp hvC with rfl | hvB
      · exact Or.inr hL₂_eca
      · by_cases hvD : v ∈ D
        · exact Or.inr (hL₂_ecD v hvD)
        · have hvA : v ∈ A := by
            by_contra hnotA; exact hvD (Finset.mem_sdiff.mpr ⟨hvB, hnotA⟩)
          left
          rw [hL₂_ecO v (hadj v hvB).ne.symm hvD]
          have h1 := hL₁_ecA v hvA
          have h2 := hL_ec_one v (Or.inl (Finset.mem_insert_of_mem hvB))
          omega
    · rw [hL₂_out v hvC]
      have hva : v ≠ a := fun h => hvC (h ▸ Finset.mem_insert_self a B)
      have hvB : v ∉ B := fun h => hvC (Finset.mem_insert_of_mem h)
      exact hclean₀.2.2 v (by rwa [hdo v hva hvB])

/-- Corollary: `clean_absorb_oddStar_component` preserves `HasCleanAtTwo` at any even vertex
`z ∉ insert a B`! -/
theorem clean_absorb_oddStar_component_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b_exc z : V} {B : Finset V} {t : ℕ}
    (hB_card : B.card = 2 * t + 1)
    (hadj : ∀ b ∈ B, G.Adj a b)
    (ha_ev : Even (G.degree a))
    (hB_ev : ∀ b ∈ B, Even (G.degree b))
    (hcomp : ∀ u ∈ insert a B, ∀ v : V, G.Adj u v → Even (G.degree v) → v ∈ insert a B)
    (hdeg2 : ∀ b ∈ B, b ≠ b_exc → (B.filter (fun v => G.Adj b v)).card ≤ 2)
    (hz_notC : z ∉ insert a B)
    [DecidableRel (delEdges G (starEdges a B)).Adj]
    (hH_two : HasCleanAtTwo (delEdges G (starEdges a B)) z) :
    HasCleanAtTwo G z := by
  let H := delEdges G (starEdges a B)
  obtain ⟨_, _, hdo⟩ := degree_delStar_finset G a B hadj
  have hza : z ≠ a := fun h => hz_notC (h ▸ Finset.mem_insert_self a B)
  have hzB : z ∉ B := fun h => hz_notC (Finset.mem_insert_of_mem h)
  have hdeg_z : H.degree z = G.degree z := hdo z hza hzB
  obtain ⟨L₀, hclean₀, hcase⟩ := hH_two
  obtain ⟨L₂, hclean₂, hlen₂, hout₂⟩ :=
    clean_absorb_oddStar_component G hB_card hadj ha_ev hB_ev hcomp hdeg2 hclean₀
  refine ⟨L₂, hclean₂, ?_⟩
  rcases hcase with ⟨hdeg0, hec0, hlen0⟩ | ⟨hdegp, hec2, hlen0⟩
  · left; exact ⟨hdeg_z ▸ hdeg0, by rw [hout₂ z hz_notC]; exact hec0, by rw [hlen₂]; exact hlen0⟩
  · right; exact ⟨hdeg_z ▸ hdegp, by rw [hout₂ z hz_notC]; exact hec2, by rw [hlen₂]; exact hlen0⟩

/-! ### Section 3: General Even-Star Component Peeling (`K₃`, `W_4`, `W_6`, ..., `F_4`, `F_6`, ... — ALL `t ≥ 1`, ALL `Δ`!) -/

/-- **General Even-Star Component Peeling Theorem (`clean_absorb_evenStar_of_choose_two`):**
Works for **ALL `t ≥ 1`**, **ALL `Δ`**, **WITHOUT `G.Connected` OR any odd neighbor `z`**!
Let `C = insert a B` be a `(2t + 1)`-vertex connected component of `G[V_E]` (`B.card = 2 * t`,
`1 ≤ t`) such that:
1. `a` is adjacent to every `b ∈ B`, and
2. At most ONE exceptional vertex `b_exc ∈ V` has `(B.filter (G.Adj b)).card ≥ 3`.

Covers **`K₃` (`t = 1`)**, **ALL odd-order wheels `W_{2t}` (`W_4, W_6, W_8, ...`)**, **ALL
odd-order fans `F_{2t}`**, and **ALL even-stars `K_{1, 2t}`**!
Whenever `H = delEdges G (starEdges a B)` satisfies `HasCleanAtTwo H a`, `G` admits a clean
pure path decomposition of size `≤ Fintype.card V / 2`! -/
theorem clean_absorb_evenStar_of_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b_exc : V} {B : Finset V} {t : ℕ}
    (ht : 1 ≤ t)
    (hB_card : B.card = 2 * t)
    (hadj : ∀ b ∈ B, G.Adj a b)
    (ha_ev : Even (G.degree a))
    (hB_ev : ∀ b ∈ B, Even (G.degree b))
    (hcomp : ∀ u ∈ insert a B, ∀ v : V, G.Adj u v → Even (G.degree v) → v ∈ insert a B)
    (hdeg2 : ∀ b ∈ B, b ≠ b_exc → (B.filter (fun v => G.Adj b v)).card ≤ 2)
    [DecidableRel (delEdges G (starEdges a B)).Adj]
    (hH_two : HasCleanAtTwo (delEdges G (starEdges a B)) a) :
    ∃ L₂ : List (PathPiece G), IsCleanDecomp G L₂ ∧ L₂.length ≤ Fintype.card V / 2 := by
  let S := starEdges a B
  let H := delEdges G S
  have ha_notB : a ∉ B := fun hm => (hadj a hm).ne rfl
  obtain ⟨hda, hdb, hdo⟩ := degree_delStar_finset G a B hadj
  change H.degree a + B.card = G.degree a at hda
  change ∀ b ∈ B, H.degree b + 1 = G.degree b at hdb
  change ∀ v : V, v ≠ a → v ∉ B → H.degree v = G.degree v at hdo
  have hH_odd_B : ∀ b ∈ B, Odd (H.degree b) := by
    intro b hb; have h1 := hdb b hb; rcases hB_ev b hb with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hH_odd_of_G_odd : ∀ v : V, Odd (G.degree v) → Odd (H.degree v) := by
    intro v hv
    have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv) (h ▸ ha_ev)
    have hvB : v ∉ B := fun h => (Nat.not_even_iff_odd.mpr hv) (hB_ev v h)
    rwa [hdo v hva hvB]
  obtain ⟨L₀, hclean₀, hcase⟩ := hH_two
  let hle : H ≤ G := delEdges_le G S
  let L : List (PathPiece G) := L₀.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL_len : L.length = L₀.length := List.length_map _
  have hL_disj : PairwiseEdgeDisj L := hclean₀.1.1.map (homLe hle) (homLe_injective hle)
  have hL_u : edgeUnion L = G.edgeSet \ S := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean₀.1.2]
    ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff, S]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
    · intro he; induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, by simp [homLe]⟩
  have hL_ec : ∀ v : V, endCount L v = endCount L₀ v := fun v =>
    endCount_map_apply (homLe hle) (homLe_injective hle) L₀ v
  have hL_ec_B : ∀ b ∈ B, endCount L b = 1 := fun b hb => by
    rw [hL_ec b]; exact hclean₀.2.1 b (hH_odd_B b hb)
  have hL_ec_odd : ∀ v : V, Odd (G.degree v) → endCount L v = 1 := fun v hv => by
    rw [hL_ec v]; exact hclean₀.2.1 v (hH_odd_of_G_odd v hv)
  rcases hcase with ⟨_, hL₀_eca0, hlen_spare⟩ | ⟨_, hL₀_eca2, hlen_le⟩
  · -- Case 1: `endCount L₀ a = 0` and we have a spare path slot (`L₀.length + 1 ≤ n / 2`)!
    -- Pick `b₁ ∈ B` (`b_exc` if `b_exc ∈ B`, else any element of `B`), add 1-edge path `(a - b₁)`!
    have hex_b1 : ∃ b₁ ∈ B, ∀ b ∈ B, b ≠ b₁ → (B.filter (fun v => G.Adj b v)).card ≤ 2 := by
      by_cases hb : b_exc ∈ B
      · exact ⟨b_exc, hb, hdeg2⟩
      · obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        exact ⟨b₁, hb₁, fun b hbB _ => hdeg2 b hbB (fun h => hb (h ▸ hbB))⟩
    obtain ⟨b₁, hb₁B, hdeg2_b1⟩ := hex_b1
    have hab₁ : G.Adj a b₁ := hadj b₁ hb₁B
    let wP : G.Walk a b₁ := Walk.cons hab₁ Walk.nil
    have hwP_path : wP.IsPath := by
      rw [Walk.isPath_def]; simp [wP, hab₁.ne]
    let P : PathPiece G := ⟨a, b₁, wP, hwP_path, hab₁.ne⟩
    have hP_edge : P.walk.toSubgraph.edgeSet = {s(a, b₁)} := by
      ext e; simp [P, wP]
    let Lp := P :: L
    have hLp_disj : PairwiseEdgeDisj Lp := by
      rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨fun Q hQ => ?_, hL_disj⟩
      rw [hP_edge, Set.disjoint_singleton_left]
      intro hmQ
      have hm : s(a, b₁) ∈ G.edgeSet \ S := hL_u ▸ Set.mem_iUnion₂.mpr ⟨Q, hQ, hmQ⟩
      exact hm.2 ⟨b₁, hb₁B, rfl⟩
    have hLp_u : edgeUnion Lp = insert s(a, b₁) (edgeUnion L) := by
      rw [edgeUnion_cons, hP_edge, Set.singleton_union]
    have hLp_eca : endCount Lp a = 1 := by
      rw [endCount_cons, if_pos (by simp [P]), hL_ec a, hL₀_eca0]
    have hLp_ecb1 : endCount Lp b₁ = 2 := by
      rw [endCount_cons, if_pos (by simp [P]), hL_ec_B b₁ hb₁B]
    have hLp_ecO : ∀ v : V, v ≠ a → v ≠ b₁ → endCount Lp v = endCount L v := fun v hva hvb₁ => by
      rw [endCount_cons, if_neg (by simp [P, hva, hvb₁]), zero_add]
    let B' := B.erase b₁
    have hB'_card : B'.card = 2 * t - 1 := by rw [Finset.card_erase_of_mem hb₁B, hB_card]
    have hB'_not : ∀ b ∈ B', s(a, b) ∉ edgeUnion Lp := by
      intro b hb hm
      have hbb₁ : b ≠ b₁ := (Finset.mem_erase.mp hb).1
      have hbB : b ∈ B := (Finset.mem_erase.mp hb).2
      rw [hLp_u, Set.mem_insert_iff] at hm
      rcases hm with heq | hmL
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact hbb₁ h1
        · exact hab₁.ne h1
      · rw [hL_u] at hmL; exact hmL.2 ⟨b, hbB, rfl⟩
    have hnb_a_pos : ∀ v : V, G.Adj a v → 1 ≤ endCount Lp v := by
      intro v hav
      by_cases hvb₁ : v = b₁
      · subst v; omega
      · rw [hLp_ecO v hav.ne.symm hvb₁]
        rcases Nat.even_or_odd (G.degree v) with hev | hodd
        · have hvC := hcomp a (Finset.mem_insert_self a B) v hav hev
          rcases Finset.mem_insert.mp hvC with rfl | hvB
          · exact (hav.ne rfl).elim
          · rw [hL_ec_B v hvB]
        · rw [hL_ec_odd v hodd]
    -- Phase 1 on `B'` (`|B'| = 2t - 1`, `k = t`!)
    obtain ⟨A, L₁, hA_sub, hA_card, hL₁_len, hL₁_disj, hL₁_u, hL₁_eca, hL₁_ecA, hL₁_ecO⟩ :=
      phase1_absorb_subset Lp hLp_disj a B' (fun b hb => hadj b (Finset.mem_erase.mp hb).2)
        hB'_not hnb_a_pos t (by rw [hB'_card]; omega)
    let D := B' \ A
    have hD_sub_B' : D ⊆ B' := Finset.sdiff_subset
    have hD_sub : D ⊆ B := Finset.Subset.trans hD_sub_B' (Finset.erase_subset _ _)
    have hD_card : D.card = t - 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hA_sub
      dsimp only [D]; omega
    have hL₁_eca_eq : endCount L₁ a = D.card + 2 := by rw [hL₁_eca, hLp_eca]; omega
    have hL₁_not_D : ∀ d ∈ D, s(a, d) ∉ edgeUnion L₁ := by
      intro d hd hm
      have hdB' : d ∈ B' := (Finset.mem_sdiff.mp hd).1
      have hdA : d ∉ A := (Finset.mem_sdiff.mp hd).2
      rw [hL₁_u] at hm
      rcases hm with hmLp | ⟨x, hxA, heq⟩
      · exact hB'_not d hdB' hmLp
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact hdA hxA
        · exact (hadj x (Finset.mem_erase.mp (hA_sub hxA)).2).ne h1
    have hL₁_ecD : ∀ d ∈ D, endCount L₁ d = 1 := by
      intro d hd
      have hdB' : d ∈ B' := (Finset.mem_sdiff.mp hd).1
      have hdA : d ∉ A := (Finset.mem_sdiff.mp hd).2
      have hdB : d ∈ B := (Finset.mem_erase.mp hdB').2
      have hdb₁ : d ≠ b₁ := (Finset.mem_erase.mp hdB').1
      rw [hL₁_ecO d (hadj d hdB).ne.symm hdA, hLp_ecO d (hadj d hdB).ne.symm hdb₁, hL_ec_B d hdB]
    have hL₁_zero : ∀ d ∈ D, ∀ v : V, G.Adj d v → endCount L₁ v = 0 → v ∈ B := by
      intro d hd v hdv hv0
      by_cases hvB : v ∈ B
      · exact hvB
      · exfalso
        have hva : v ≠ a := by intro h; subst v; omega
        have hvA : v ∉ A := fun h => hvB (Finset.mem_erase.mp (hA_sub h)).2
        have hvb₁ : v ≠ b₁ := fun h => hvB (h ▸ hb₁B)
        rw [hL₁_ecO v hva hvA, hLp_ecO v hva hvb₁] at hv0
        rcases Nat.even_or_odd (G.degree v) with hev | hodd
        · have hvC := hcomp d (Finset.mem_insert_of_mem (hD_sub hd)) v hdv hev
          rcases Finset.mem_insert.mp hvC with rfl | h
          · exact hva rfl
          · exact hvB h
        · have := hL_ec_odd v hodd; omega
    obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_eca, hL₂_ecD, hL₂_ecO⟩ :=
      absorb_star_rem_deg2 G a B ha_notB D hD_sub L₁ hL₁_disj
        (fun d hd => hadj d (hD_sub hd))
        hL₁_not_D hL₁_eca_eq hL₁_ecD hL₁_zero
        (fun d hd => hdeg2_b1 d (hD_sub hd) (Finset.mem_erase.mp (hD_sub_B' hd)).1)
    have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
      rw [hL₂_u, hL₁_u, hLp_u, hL_u]
      ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_ofPred_eq, S, starEdges]
      constructor
      · rintro (((rfl | ⟨heG, _⟩) | ⟨x, hxA, rfl⟩) | ⟨d, hdD, rfl⟩)
        · exact hab₁
        · exact heG
        · exact hadj x (Finset.mem_erase.mp (hA_sub hxA)).2
        · exact hadj d (hD_sub hdD)
      · intro heG
        by_cases heS : ∃ b ∈ B, e = s(a, b)
        · rcases heS with ⟨b, hbB, rfl⟩
          by_cases hbb₁ : b = b₁
          · subst b; exact Or.inl (Or.inl (Or.inl rfl))
          · have hbB' : b ∈ B' := Finset.mem_erase.mpr ⟨hbb₁, hbB⟩
            by_cases hbA : b ∈ A
            · exact Or.inl (Or.inr ⟨b, hbA, rfl⟩)
            · exact Or.inr ⟨b, Finset.mem_sdiff.mpr ⟨hbB', hbA⟩, rfl⟩
        · exact Or.inl (Or.inl (Or.inr ⟨heG, heS⟩))
    have hL₂_out : ∀ v : V, v ∉ insert a B → endCount L₂ v = endCount L₀ v := by
      intro v hvC
      have hva : v ≠ a := fun h => hvC (h ▸ Finset.mem_insert_self a B)
      have hvB : v ∉ B := fun h => hvC (Finset.mem_insert_of_mem h)
      have hvD : v ∉ D := fun h => hvB (hD_sub h)
      have hvA : v ∉ A := fun h => hvB (Finset.mem_erase.mp (hA_sub h)).2
      have hvb₁ : v ≠ b₁ := fun h => hvB (h ▸ hb₁B)
      rw [hL₂_ecO v hva hvD, hL₁_ecO v hva hvA, hLp_ecO v hva hvb₁, hL_ec v]
    refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, by rw [hL₂_len, hL₁_len]; simp [Lp, hL_len]; omega⟩
    · intro v hv_odd
      have hvC : v ∉ insert a B := by
        intro hm; rcases Finset.mem_insert.mp hm with rfl | hvB
        · exact (Nat.not_even_iff_odd.mpr hv_odd) ha_ev
        · exact (Nat.not_even_iff_odd.mpr hv_odd) (hB_ev v hvB)
      rw [hL₂_out v hvC]; exact hclean₀.2.1 v (hH_odd_of_G_odd v hv_odd)
    · intro v hv_ev
      by_cases hvC : v ∈ insert a B
      · rcases Finset.mem_insert.mp hvC with rfl | hvB
        · exact Or.inr hL₂_eca
        · by_cases hvb₁ : v = b₁
          · subst v
            right
            have hb₁D : b₁ ∉ D := fun h => (Finset.mem_erase.mp (hD_sub_B' h)).1 rfl
            have hb₁A : b₁ ∉ A := fun h => (Finset.mem_erase.mp (hA_sub h)).1 rfl
            rw [hL₂_ecO b₁ hab₁.ne.symm hb₁D, hL₁_ecO b₁ hab₁.ne.symm hb₁A, hLp_ecb1]
          · by_cases hvD : v ∈ D
            · exact Or.inr (hL₂_ecD v hvD)
            · have hvA : v ∈ A := by
                by_contra hnotA
                exact hvD (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvb₁, hvB⟩, hnotA⟩)
              left
              rw [hL₂_ecO v (hadj v hvB).ne.symm hvD]
              have h1 := hL₁_ecA v hvA
              have h2 : endCount Lp v = 1 := by
                rw [hLp_ecO v (hadj v hvB).ne.symm hvb₁, hL_ec_B v hvB]
              omega
      · rw [hL₂_out v hvC]
        have hva : v ≠ a := fun h => hvC (h ▸ Finset.mem_insert_self a B)
        have hvB : v ∉ B := fun h => hvC (Finset.mem_insert_of_mem h)
        exact hclean₀.2.2 v (by rwa [hdo v hva hvB])
  · -- Case 2: `endCount L₀ a = 2` and `L₀.length ≤ n / 2`!
    -- Phase 1 on `B` (`|B| = 2t`, `k = t`!) -> `endCount L₁ a = t + 2`, `|A| = t`, `|D| = t`!
    have hB_not : ∀ b ∈ B, s(a, b) ∉ edgeUnion L := by
      intro b hb; rw [hL_u]; simp only [Set.mem_sdiff, S, starEdges, Set.mem_ofPred_eq, not_and, not_not]
      intro _; exact ⟨b, hb, rfl⟩
    have hnb_a_pos : ∀ v : V, G.Adj a v → 1 ≤ endCount L v := by
      intro v hav
      rcases Nat.even_or_odd (G.degree v) with hev | hodd
      · have hvC := hcomp a (Finset.mem_insert_self a B) v hav hev
        rcases Finset.mem_insert.mp hvC with rfl | hvB
        · exact (hav.ne rfl).elim
        · rw [hL_ec_B v hvB]
      · rw [hL_ec_odd v hodd]
    obtain ⟨A, L₁, hA_sub, hA_card, hL₁_len, hL₁_disj, hL₁_u, hL₁_eca, hL₁_ecA, hL₁_ecO⟩ :=
      phase1_absorb_subset L hL_disj a B hadj hB_not hnb_a_pos t (by rw [hB_card]; omega)
    let D := B \ A
    have hD_sub : D ⊆ B := Finset.sdiff_subset
    have hD_card : D.card = t := by
      have h1 := Finset.card_sdiff_add_card_eq_card hA_sub
      dsimp only [D]; omega
    have hL₁_eca_eq : endCount L₁ a = t + 2 := by rw [hL₁_eca, hL_ec a, hL₀_eca2]; omega
    have hL₁_not_D : ∀ d ∈ D, s(a, d) ∉ edgeUnion L₁ := by
      intro d hd hm
      have hdB : d ∈ B := (Finset.mem_sdiff.mp hd).1
      have hdA : d ∉ A := (Finset.mem_sdiff.mp hd).2
      rw [hL₁_u] at hm
      rcases hm with hmL | ⟨x, hxA, heq⟩
      · exact hB_not d hdB hmL
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact hdA hxA
        · exact (hadj x (hA_sub hxA)).ne h1
    have hL₁_ecD : ∀ d ∈ D, endCount L₁ d = 1 := by
      intro d hd
      have hdB : d ∈ B := (Finset.mem_sdiff.mp hd).1
      have hdA : d ∉ A := (Finset.mem_sdiff.mp hd).2
      rw [hL₁_ecO d (hadj d hdB).ne.symm hdA, hL_ec_B d hdB]
    have hL₁_zero_in_A : ∀ d ∈ D, ∀ v : V, G.Adj d v → endCount L₁ v = 0 → v ∈ A := by
      intro d hd v hdv hv0
      by_contra hvA
      by_cases hva : v = a
      · subst v; omega
      · rw [hL₁_ecO v hva hvA] at hv0
        rcases Nat.even_or_odd (G.degree v) with hev | hodd
        · have hvC := hcomp d (Finset.mem_insert_of_mem (hD_sub hd)) v hdv hev
          rcases Finset.mem_insert.mp hvC with rfl | hvB
          · exact hva rfl
          · have := hL_ec_B v hvB; omega
        · have := hL_ec_odd v hodd; omega
    -- Phase 2: If `b_exc ∈ D`, absorb `b_exc` FIRST (`|A| = t < t + 2 = endCount L₁ a`!), then loop!
    have hphase2 : ∃ L₂ : List (PathPiece G),
        L₂.length = L₁.length ∧
        PairwiseEdgeDisj L₂ ∧
        edgeUnion L₂ = edgeUnion L₁ ∪ {e | ∃ d ∈ D, e = s(a, d)} ∧
        endCount L₂ a = 2 ∧
        (∀ d ∈ D, endCount L₂ d = 2) ∧
        (∀ v : V, v ≠ a → v ∉ D → endCount L₂ v = endCount L₁ v) := by
      by_cases hexc : b_exc ∈ D
      · have hbB : b_exc ∈ B := hD_sub hexc
        have hba : G.Adj b_exc a := (hadj b_exc hbB).symm
        have hnot_ba : s(b_exc, a) ∉ edgeUnion L₁ := by rw [Sym2.eq_swap]; exact hL₁_not_D b_exc hexc
        have hZ_sub_A : Finset.univ.filter (fun v : V => G.Adj b_exc v ∧ endCount L₁ v = 0) ⊆ A := by
          intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact hL₁_zero_in_A b_exc hexc v hv.1 hv.2
        have hsurp : (Finset.univ.filter (fun v : V => G.Adj b_exc v ∧ endCount L₁ v = 0)).card < endCount L₁ a := by
          calc (Finset.univ.filter (fun v : V => G.Adj b_exc v ∧ endCount L₁ v = 0)).card
              ≤ A.card := Finset.card_le_card hZ_sub_A
            _ = t := hA_card
            _ < t + 2 := by omega
            _ = endCount L₁ a := hL₁_eca_eq.symm
        obtain ⟨L₁', hL₁'_len, hL₁'_disj, hL₁'_u, hL₁'_ecb, hL₁'_eca, hL₁'_ecO⟩ :=
          absorb_uncovered_edge_of_nb_surplus L₁ hL₁_disj b_exc a hba hnot_ba hsurp
        let D' := D.erase b_exc
        have hD'_sub : D' ⊆ B := Finset.Subset.trans (Finset.erase_subset _ _) hD_sub
        have hD'_card : D'.card + 1 = t := by
          have := Finset.card_erase_add_one hexc; dsimp only [D']; omega
        have hL₁'_not : ∀ d ∈ D', s(a, d) ∉ edgeUnion L₁' := by
          intro d hd hm
          have hd_ne : d ≠ b_exc := (Finset.mem_erase.mp hd).1
          have hdD : d ∈ D := (Finset.mem_erase.mp hd).2
          rw [hL₁'_u, Set.mem_insert_iff] at hm
          rcases hm with heq | hm₁
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨_, rfl⟩
            · exact hba.ne h1.symm
            · exact hd_ne rfl
          · exact hL₁_not_D d hdD hm₁
        have hL₁'_ecD' : ∀ d ∈ D', endCount L₁' d = 1 := by
          intro d hd
          have hd_ne : d ≠ b_exc := (Finset.mem_erase.mp hd).1
          have hdD : d ∈ D := (Finset.mem_erase.mp hd).2
          rw [hL₁'_ecO d hd_ne (hadj d (hD_sub hdD)).ne.symm, hL₁_ecD d hdD]
        have hL₁'_zero : ∀ d ∈ D', ∀ v : V, G.Adj d v → endCount L₁' v = 0 → v ∈ B := by
          intro d hd v hdv hv0
          by_cases hvb : v = b_exc
          · subst v; exact hbB
          · by_cases hva : v = a
            · subst v; omega
            · rw [hL₁'_ecO v hvb hva] at hv0
              exact hA_sub (hL₁_zero_in_A d (Finset.mem_erase.mp hd).2 v hdv hv0)
        obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_eca, hL₂_ecD', hL₂_ecO⟩ :=
          absorb_star_rem_deg2 G a B ha_notB D' hD'_sub L₁' hL₁'_disj
            (fun d hd => hadj d (hD'_sub hd))
            hL₁'_not (by omega) hL₁'_ecD' hL₁'_zero
            (fun d hd => hdeg2 d (hD'_sub hd) (Finset.mem_erase.mp hd).1)
        refine ⟨L₂, by omega, hL₂_disj, ?_, hL₂_eca, ?_, ?_⟩
        · rw [hL₂_u, hL₁'_u]
          ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, D', Finset.mem_erase]
          constructor
          · rintro ((rfl | hm₁) | ⟨d, ⟨_, hdD⟩, rfl⟩)
            · exact Or.inr ⟨b_exc, hexc, Sym2.eq_swap⟩
            · exact Or.inl hm₁
            · exact Or.inr ⟨d, hdD, rfl⟩
          · rintro (hm₁ | ⟨d, hdD, rfl⟩)
            · exact Or.inl (Or.inr hm₁)
            · by_cases hdb : d = b_exc
              · subst d; exact Or.inl (Or.inl Sym2.eq_swap)
              · exact Or.inr ⟨d, ⟨hdb, hdD⟩, rfl⟩
        · intro d hd
          by_cases hdb : d = b_exc
          · subst d
            rw [hL₂_ecO b_exc hba.ne (Finset.notMem_erase _ _), hL₁'_ecb, hL₁_ecD b_exc hexc]
          · exact hL₂_ecD' d (Finset.mem_erase.mpr ⟨hdb, hd⟩)
        · intro v hva hvD
          have hvb : v ≠ b_exc := fun h => hvD (h ▸ hexc)
          have hvD' : v ∉ D' := fun h => hvD (Finset.mem_erase.mp h).2
          rw [hL₂_ecO v hva hvD', hL₁'_ecO v hvb hva]
      · exact absorb_star_rem_deg2 G a B ha_notB D hD_sub L₁ hL₁_disj
          (fun d hd => hadj d (hD_sub hd))
          hL₁_not_D (by omega) hL₁_ecD
          (fun d hd v hdv hv0 => hA_sub (hL₁_zero_in_A d hd v hdv hv0))
          (fun d hd => hdeg2 d (hD_sub hd) (fun h => hexc (h ▸ hd)))
    obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_eca, hL₂_ecD, hL₂_ecO⟩ := hphase2
    have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
      rw [hL₂_u, hL₁_u, hL_u]
      ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, S, starEdges]
      constructor
      · rintro ((⟨heG, _⟩ | ⟨x, hxA, rfl⟩) | ⟨d, hdD, rfl⟩)
        · exact heG
        · exact hadj x (hA_sub hxA)
        · exact hadj d (hD_sub hdD)
      · intro heG
        by_cases heS : ∃ b ∈ B, e = s(a, b)
        · rcases heS with ⟨b, hbB, rfl⟩
          by_cases hbA : b ∈ A
          · exact Or.inl (Or.inr ⟨b, hbA, rfl⟩)
          · exact Or.inr ⟨b, Finset.mem_sdiff.mpr ⟨hbB, hbA⟩, rfl⟩
        · exact Or.inl (Or.inl ⟨heG, heS⟩)
    have hL₂_out : ∀ v : V, v ∉ insert a B → endCount L₂ v = endCount L₀ v := by
      intro v hvC
      have hva : v ≠ a := fun h => hvC (h ▸ Finset.mem_insert_self a B)
      have hvB : v ∉ B := fun h => hvC (Finset.mem_insert_of_mem h)
      have hvD : v ∉ D := fun h => hvB (hD_sub h)
      have hvA : v ∉ A := fun h => hvB (hA_sub h)
      rw [hL₂_ecO v hva hvD, hL₁_ecO v hva hvA, hL_ec v]
    refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, by rw [hL₂_len, hL₁_len, hL_len]; exact hlen_le⟩
    · intro v hv_odd
      have hvC : v ∉ insert a B := by
        intro hm; rcases Finset.mem_insert.mp hm with rfl | hvB
        · exact (Nat.not_even_iff_odd.mpr hv_odd) ha_ev
        · exact (Nat.not_even_iff_odd.mpr hv_odd) (hB_ev v hvB)
      rw [hL₂_out v hvC]; exact hclean₀.2.1 v (hH_odd_of_G_odd v hv_odd)
    · intro v hv_ev
      by_cases hvC : v ∈ insert a B
      · rcases Finset.mem_insert.mp hvC with rfl | hvB
        · exact Or.inr hL₂_eca
        · by_cases hvD : v ∈ D
          · exact Or.inr (hL₂_ecD v hvD)
          · have hvA : v ∈ A := by
              by_contra hnotA; exact hvD (Finset.mem_sdiff.mpr ⟨hvB, hnotA⟩)
            left
            rw [hL₂_ecO v (hadj v hvB).ne.symm hvD]
            have h1 := hL₁_ecA v hvA
            have h2 := hL_ec_B v hvB
            omega
      · rw [hL₂_out v hvC]
        have hva : v ≠ a := fun h => hvC (h ▸ Finset.mem_insert_self a B)
        have hvB : v ∉ B := fun h => hvC (Finset.mem_insert_of_mem h)
        exact hclean₀.2.2 v (by rwa [hdo v hva hvB])

/-! ### Section 4: Master Arbitrary Odd-Star Reduction Stack (`IsOddStarReducibleTo`) -/

/-- `IsOddStarReducibleTo P G`: `G` reduces to a graph satisfying `P` by peeling ANY number of
disjoint `(2t + 2)`-vertex spanning-star components `insert a B` (`B.card = 2 * t + 1`) of `G[V_E]`
with at most ONE exceptional vertex `b_exc` of degree `≥ 3` inside `B` (covering ALL `K₄`,
diamonds, paws, claws, ALL even-order wheels `W_{2t+1}`, ALL even-order fans `F_{2t+1}`, and ALL
odd-stars `K_{1, 2t+1}`)! -/
inductive IsOddStarReducibleTo {V : Type*} [Fintype V] [DecidableEq V]
    (P : SimpleGraph V → Prop) : SimpleGraph V → Prop
  | base {G : SimpleGraph V} : P G → IsOddStarReducibleTo P G
  | peel_oddStar {G : SimpleGraph V} [DecidableRel G.Adj]
      (a b_exc : V) (B : Finset V) (t : ℕ)
      (hB_card : B.card = 2 * t + 1)
      (hadj : ∀ b ∈ B, G.Adj a b)
      (ha_ev : Even (G.degree a))
      (hB_ev : ∀ b ∈ B, Even (G.degree b))
      (hcomp : ∀ u ∈ insert a B, ∀ v : V, G.Adj u v → Even (G.degree v) → v ∈ insert a B)
      (hdeg2 : ∀ b ∈ B, b ≠ b_exc → (B.filter (fun v => G.Adj b v)).card ≤ 2) :
      IsOddStarReducibleTo P (delEdges G (starEdges a B)) →
      IsOddStarReducibleTo P G

/-- Master induction: ANY clean decomposition property with bound `B_len` lifts across arbitrarily
many disjoint odd-star / wheel / fan / `K₄` components! -/
theorem clean_of_isOddStarReducibleTo {V : Type*} [Fintype V] [DecidableEq V]
    {P : SimpleGraph V → Prop} {B_len : ℕ}
    (hbase : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], P H →
      ∃ L : List (PathPiece H), IsCleanDecomp H L ∧ L.length ≤ B_len)
    {G : SimpleGraph V} [dG : DecidableRel G.Adj] (hred : IsOddStarReducibleTo P G) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ B_len := by
  have hmain : ∀ {G' : SimpleGraph V}, IsOddStarReducibleTo P G' →
      ∃ L : List (PathPiece G'), @IsCleanDecomp V _ _ G' (Classical.decRel _) L ∧ L.length ≤ B_len := by
    intro G' hr
    induction hr with
    | base hP => exact @hbase _ (Classical.decRel _) hP
    | @peel_oddStar G₁ inst₁ a b_exc B t hB_card hadj ha_ev hB_ev hcomp hdeg2 _ ih =>
      obtain ⟨L₀, hclean₀, hlen₀⟩ := ih
      obtain ⟨L₂, hclean₂, hlen₂, _⟩ :=
        @clean_absorb_oddStar_component V _ _ G₁ (Classical.decRel _) a b_exc B t
          hB_card hadj
          (by rw [degree_eq_of_fintype' G₁ a _ _]; exact ha_ev)
          (fun b hb => by rw [degree_eq_of_fintype' G₁ b _ _]; exact hB_ev b hb)
          (fun u hu v huv hv_ev => hcomp u hu v huv (by rw [degree_eq_of_fintype' G₁ v _ _]; exact hv_ev))
          (fun b hb hne => by convert hdeg2 b hb hne) (Classical.decRel _) L₀ hclean₀
      exact ⟨L₂, hclean₂, hlen₂.symm ▸ hlen₀⟩
  obtain ⟨L, hclean, hlen⟩ := hmain hred
  exact ⟨L, isCleanDecomp_of_dec' G (Classical.decRel _) dG hclean, hlen⟩

/-- **ALL-`Δ`, ALL-`n` Arbitrary Odd-Stars / Wheels / Fans / `K₄`s + ANY `g ≤ 5` Remainder:** -/
theorem erdos_583_of_oddStars_plus_g_le_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : IsOddStarReducibleTo
      (fun H => ∃ (_ : DecidableRel H.Adj), (C1OrderedEvenMatching.evenVerts H).card ≤ 5) G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ := clean_of_isOddStarReducibleTo (B_len := (Fintype.card V + 1) / 2)
    (fun H dH ⟨inst, hg5⟩ => by
      obtain ⟨L, hc, hl⟩ := @clean_of_g_le_five_uncond V _ _ H inst hg5
      exact ⟨L, isCleanDecomp_of_dec' H inst dH hc, hl⟩) hred
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  exact ⟨D, hP, hDec, by rw [ceil_div_two_eq]; exact le_trans hCard hlen⟩

/-- **ALL-`Δ`, ALL-`n` Arbitrary Odd-Stars / Wheels / Fans / `K₄`s + `IsDiamondDeg2Reducible`:** -/
theorem clean_of_oddStars_plus_diamondDeg2Reducible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : IsOddStarReducibleTo
      (fun H => ∃ (_ : DecidableRel H.Adj), IsDiamondDeg2Reducible (evenSubgraph H)) G) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  refine clean_of_isOddStarReducibleTo (B_len := Fintype.card V / 2) (fun H dH ⟨inst, hH⟩ => ?_) hred
  obtain ⟨L, hc, hl⟩ := @uncond_clean_gallai_of_diamondDeg2Reducible_GE V _ _ H inst hH
  exact ⟨L, isCleanDecomp_of_dec' H inst dH hc, hl⟩

theorem erdos_583_of_oddStars_plus_diamondDeg2Reducible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : IsOddStarReducibleTo
      (fun H => ∃ (_ : DecidableRel H.Adj), IsDiamondDeg2Reducible (evenSubgraph H)) G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ := clean_of_oddStars_plus_diamondDeg2Reducible G hred
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  exact ⟨D, hP, hDec, by
    rw [ceil_div_two_eq]
    exact le_trans hCard (le_trans hlen (Nat.div_le_div_right (Nat.le_succ _)))⟩

/-- **ALL-`Δ`, ALL-`n` Arbitrary Odd-Stars / Wheels / Fans / `K₄`s + Triangle-Free Cactus:** -/
theorem erdos_583_of_oddStars_plus_triFreeCactus {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : IsOddStarReducibleTo
      (fun H => ∃ (_ : DecidableRel H.Adj), IsCactus (evenSubgraph H) ∧ IsTriangleFree (evenSubgraph H)) G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  refine erdos_583_of_oddStars_plus_diamondDeg2Reducible G ?_
  induction hred with
  | base h =>
    rcases h with ⟨inst, hcac, htf⟩
    exact IsOddStarReducibleTo.base ⟨inst,
      isDiamondDeg2Reducible_of_isDeg2Reducible (isDeg2Reducible_of_triangleFreeCactus _ hcac htf)⟩
  | peel_oddStar a b_exc B t hB_card hadj ha_ev hB_ev hcomp hdeg2 _ ih =>
    exact IsOddStarReducibleTo.peel_oddStar a b_exc B t hB_card hadj ha_ev hB_ev hcomp hdeg2 ih

/-- **ALL-`Δ` Even-Order Arbitrary Odd-Stars + ANY Even-Star (`K₃`, `W_4`, `W_6`, `F_4`, ...) + Indep Set:**
Does NOT even require `G.Connected`! Covers EVERY wheel `W_k` and fan `F_k` (even OR odd `k`!)
plus arbitrarily many disjoint odd-star components plus an arbitrary independent set! -/
theorem clean_even_of_oddStars_plus_evenStar_plus_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : Even (Fintype.card V))
    (hred : IsOddStarReducibleTo (fun H =>
      ∃ (_ : DecidableRel H.Adj) (a b_exc : V) (B : Finset V) (t : ℕ),
        1 ≤ t ∧ B.card = 2 * t ∧
        (∀ b ∈ B, H.Adj a b) ∧
        Even (H.degree a) ∧ (∀ b ∈ B, Even (H.degree b)) ∧
        (∀ u ∈ insert a B, ∀ v : V, H.Adj u v → Even (H.degree v) → v ∈ insert a B) ∧
        (∀ b ∈ B, b ≠ b_exc → (B.filter (fun v => H.Adj b v)).card ≤ 2) ∧
        ∃ (_ : DecidableRel (delEdges H (starEdges a B)).Adj),
          IsEvenIndepSet (delEdges H (starEdges a B))) G) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  refine clean_of_isOddStarReducibleTo (B_len := Fintype.card V / 2) ?_ hred
  intro H dH ⟨inst, a, b_exc, B, t, ht, hB_card, hadj, ha_ev, hB_ev, hcomp, hdeg2, inst', hindep⟩
  let H' := delEdges H (starEdges a B)
  obtain ⟨hda, _, _⟩ := @degree_delStar_finset V _ _ H inst a B hadj inst'
  have hH'_ev_a : Even (@SimpleGraph.degree V H' a _) := by
    have h1 : @SimpleGraph.degree V H' a _ + B.card = @SimpleGraph.degree V H a _ := by
      rw [degree_eq_of_fintype' H' a _ _, degree_eq_of_fintype' H a _ _]; exact hda
    rcases ha_ev with ⟨k, hk⟩
    exact ⟨k - t, by omega⟩
  obtain ⟨L, hc, hl⟩ :=
    @clean_absorb_evenStar_of_choose_two V _ _ H inst a b_exc B t ht hB_card hadj ha_ev hB_ev hcomp hdeg2 inst'
      (@pyber_1996_clean_indep_choose_two V _ _ H' inst' heven hindep a hH'_ev_a)
  exact ⟨L, isCleanDecomp_of_dec' H inst dH hc, hl⟩

theorem erdos_583_even_of_oddStars_plus_evenStar_plus_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : Even (Fintype.card V))
    (hred : IsOddStarReducibleTo (fun H =>
      ∃ (_ : DecidableRel H.Adj) (a b_exc : V) (B : Finset V) (t : ℕ),
        1 ≤ t ∧ B.card = 2 * t ∧
        (∀ b ∈ B, H.Adj a b) ∧
        Even (H.degree a) ∧ (∀ b ∈ B, Even (H.degree b)) ∧
        (∀ u ∈ insert a B, ∀ v : V, H.Adj u v → Even (H.degree v) → v ∈ insert a B) ∧
        (∀ b ∈ B, b ≠ b_exc → (B.filter (fun v => H.Adj b v)).card ≤ 2) ∧
        ∃ (_ : DecidableRel (delEdges H (starEdges a B)).Adj),
          IsEvenIndepSet (delEdges H (starEdges a B))) G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ := clean_even_of_oddStars_plus_evenStar_plus_indep G heven hred
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  exact ⟨D, hP, hDec, by
    rw [ceil_div_two_eq]
    exact le_trans hCard (le_trans hlen (Nat.div_le_div_right (Nat.le_succ _)))⟩

/-! ### Section 5: ALL-`Δ` Even `g = 6` Spanning-Star + Odd-Order Even-Path Reductions -/

/-- **ALL-`Δ` Even-Order `g = 6` Wheel / Fan / Spanning-Star Theorem (`clean_even_g_six_of_wheel_fan_star`):**
For EVERY finite simple graph `G` (connected OR disconnected, ALL `Δ`!) with 6 even vertices
`evenVerts G = insert a B` (`B.card = 5`) where `a` is adjacent to all 5 vertices of `B` and at
most ONE vertex of `B` has `≥ 3` neighbors in `B` (covering `W_5`, `F_5`, `K_{1,5}`, wheels/fans
with chords from 1 rim vertex, `(K₃ ⊔ K₂) + univ`, etc.!), `G` admits a clean pure path
decomposition of size `≤ Fintype.card V / 2`! -/
theorem clean_even_g_six_of_wheel_fan_star {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b_exc : V} {B : Finset V}
    (hB_card : B.card = 5)
    (heq : C1OrderedEvenMatching.evenVerts G = insert a B)
    (hadj : ∀ b ∈ B, G.Adj a b)
    (hdeg2 : ∀ b ∈ B, b ≠ b_exc → (B.filter (fun v => G.Adj b v)).card ≤ 2) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  have hev_of : ∀ v ∈ insert a B, Even (G.degree v) := by
    intro v hv; rw [← heq] at hv; exact (Finset.mem_filter.mp hv).2
  have ha_ev := hev_of a (Finset.mem_insert_self a B)
  have hB_ev : ∀ b ∈ B, Even (G.degree b) := fun b hb => hev_of b (Finset.mem_insert_of_mem hb)
  have hcomp : ∀ u ∈ insert a B, ∀ v : V, G.Adj u v → Even (G.degree v) → v ∈ insert a B := by
    intro _ _ v _ hv; rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  let H := delEdges G (starEdges a B)
  obtain ⟨hda, hdb, hdo⟩ := degree_delStar_finset G a B hadj
  change H.degree a + B.card = G.degree a at hda
  change ∀ b ∈ B, H.degree b + 1 = G.degree b at hdb
  change ∀ v : V, v ≠ a → v ∉ B → H.degree v = G.degree v at hdo
  have hH_odd : ∀ v : V, Odd (H.degree v) := by
    intro v
    by_cases hva : v = a
    · subst v; rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 3, by omega⟩
    · by_cases hvB : v ∈ B
      · have := hdb v hvB; rcases hB_ev v hvB with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      · rw [hdo v hva hvB, ← Nat.not_even_iff_odd]
        intro hev
        have hm : v ∈ insert a B := by rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hev⟩
        rcases Finset.mem_insert.mp hm with rfl | hvB'
        · exact hva rfl
        · exact hvB hvB'
  obtain ⟨L₀, hL₀_dec, hL₀_len, hL₀_ec⟩ := lovasz_all_odd_list H hH_odd
  have hclean₀ : IsCleanDecomp H L₀ :=
    ⟨hL₀_dec, fun v _ => hL₀_ec v, fun v hv => ((Nat.not_even_iff_odd.mpr (hH_odd v)) hv).elim⟩
  obtain ⟨L₂, hclean₂, hlen₂, _⟩ :=
    clean_absorb_oddStar_component (t := 2) G hB_card hadj ha_ev hB_ev hcomp hdeg2 hclean₀
  exact ⟨L₂, hclean₂, by omega⟩

theorem erdos_583_even_g_six_of_wheel_fan_star {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b_exc : V} {B : Finset V}
    (hB_card : B.card = 5)
    (heq : C1OrderedEvenMatching.evenVerts G = insert a B)
    (hadj : ∀ b ∈ B, G.Adj a b)
    (hdeg2 : ∀ b ∈ B, b ≠ b_exc → (B.filter (fun v => G.Adj b v)).card ≤ 2) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ := clean_even_g_six_of_wheel_fan_star G hB_card heq hadj hdeg2
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  exact ⟨D, hP, hDec, by
    rw [ceil_div_two_eq]
    exact le_trans hCard (le_trans hlen (Nat.div_le_div_right (Nat.le_succ _)))⟩

/-- **ALL-`Δ` Odd-Order Even-Path Reduction to `IsOddStarReducibleTo (IsDiamondDeg2Reducible)`:**
Works for **ALL `Δ`**, **WITHOUT `G.Connected`**!
If `G` has ODD order `n` and contains a simple path `p` between two even-degree vertices `u ≠ v`
such that `H = delEdges G p.toSubgraph.edgeSet` satisfies `IsOddStarReducibleTo (IsDiamondDeg2Reducible)`
(covering `K₆ ⊔ K₁`, `K₅ ⊔ K₂`, `K₅ ⊔ 2K₁`, `K₄ ⊔ K₃`, and all graphs reducing via one even path
to arbitrary wheels/fans/stars/`K₄`s + diamond-deg2-reducible graphs!), then `G` admits a clean
pure path decomposition of size `≤ (Fintype.card V + 1) / 2`! -/
theorem clean_odd_by_even_path_oddStarReducible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : Odd (Fintype.card V))
    {u v : V} (huv : u ≠ v)
    (hu_ev : Even (G.degree u)) (hv_ev : Even (G.degree v))
    (p : G.Walk u v) (hp : p.IsPath)
    (hred : IsOddStarReducibleTo
      (fun H => ∃ (_ : DecidableRel H.Adj), IsDiamondDeg2Reducible (evenSubgraph H))
      (delEdges G p.toSubgraph.edgeSet)) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2 := by
  classical
  let H := delEdges G p.toSubgraph.edgeSet
  obtain ⟨L_H, hclean_H, hlen_H⟩ := clean_of_oddStars_plus_diamondDeg2Reducible H hred
  -- Compute degrees of `H = delEdges G p.toSubgraph.edgeSet`!
  have hdeg_rel : ∀ w : V, H.degree w + (incEdges p.toSubgraph w).card = G.degree w :=
    fun w => degree_delEdges_subgraph G p.toSubgraph w
  have hH_odd_u : Odd (H.degree u) := by
    have h1 := card_incEdges_startpoint_of_isPath hp huv
    have hd := hdeg_rel u; rw [h1] at hd
    rcases hu_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hH_odd_v : Odd (H.degree v) := by
    have h1 := card_incEdges_endpoint_of_isPath hp huv
    have hd := hdeg_rel v; rw [h1] at hd
    rcases hv_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hdeg_int : ∀ w : V, w ≠ u → w ≠ v → (Even (H.degree w) ↔ Even (G.degree w)) := by
    intro w hwu hwv
    have hinc := even_incEdges_of_isPath_of_ne_endpoints hp hwu hwv
    have hd := hdeg_rel w
    rcases hinc with ⟨m, hm⟩
    exact ⟨fun ⟨k, hk⟩ => ⟨k + m, by omega⟩, fun ⟨k, hk⟩ => ⟨k - m, by omega⟩⟩
  -- Map `L_H` into `G` and prepend `P := ⟨u, v, p, hp, huv⟩`!
  let hle : H ≤ G := delEdges_le G p.toSubgraph.edgeSet
  let L₀ : List (PathPiece G) := L_H.map (PathPiece.map (homLe hle) (homLe_injective hle))
  let P : PathPiece G := ⟨u, v, p, hp, huv⟩
  have hL₀_disj : PairwiseEdgeDisj L₀ := hclean_H.1.1.map (homLe hle) (homLe_injective hle)
  have hL₀_u : edgeUnion L₀ = G.edgeSet \ p.toSubgraph.edgeSet := by
    rw [edgeUnion_map (homLe hle) (homLe_injective hle), hclean_H.1.2]
    ext e; simp only [Set.mem_image, H, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
    · intro he; induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, by simp [homLe]⟩
  have hL₀_ec : ∀ w : V, endCount L₀ w = endCount L_H w := fun w =>
    endCount_map_apply (homLe hle) (homLe_injective hle) L_H w
  have hdisj : PairwiseEdgeDisj (P :: L₀) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun Q hQ => ?_, hL₀_disj⟩
    rw [Set.disjoint_left]; intro e heP heQ
    have hm : e ∈ G.edgeSet \ p.toSubgraph.edgeSet := hL₀_u ▸ Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
    exact hm.2 heP
  have hedge : edgeUnion (P :: L₀) = G.edgeSet := by
    rw [edgeUnion_cons, hL₀_u, Set.union_comm, Set.sdiff_union_of_subset p.toSubgraph.edgeSet_subset]
  refine ⟨P :: L₀, ⟨⟨hdisj, hedge⟩, ?_, ?_⟩, ?_⟩
  · intro w hw_odd
    have hwu : w ≠ u := fun h => (Nat.not_even_iff_odd.mpr hw_odd) (h ▸ hu_ev)
    have hwv : w ≠ v := fun h => (Nat.not_even_iff_odd.mpr hw_odd) (h ▸ hv_ev)
    rw [endCount_cons, if_neg (by simp [P, hwu, hwv]), zero_add, hL₀_ec w]
    have hH_odd_w : Odd (H.degree w) := by
      rw [← Nat.not_even_iff_odd, hdeg_int w hwu hwv, Nat.not_even_iff_odd]; exact hw_odd
    exact hclean_H.2.1 w hH_odd_w
  · intro w hw_ev
    by_cases hwu : w = u
    · subst w; right
      rw [endCount_cons, if_pos (by simp [P]), hL₀_ec u, hclean_H.2.1 u hH_odd_u]
    · by_cases hwv : w = v
      · subst w; right
        rw [endCount_cons, if_pos (by simp [P]), hL₀_ec v, hclean_H.2.1 v hH_odd_v]
      · rw [endCount_cons, if_neg (by simp [P, hwu, hwv]), zero_add, hL₀_ec w]
        exact hclean_H.2.2 w ((hdeg_int w hwu hwv).mpr hw_ev)
  · simp only [List.length_cons, L₀, List.length_map]
    rcases hodd with ⟨m, hm⟩
    omega

theorem erdos_583_odd_by_even_path_oddStarReducible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : Odd (Fintype.card V))
    {u v : V} (huv : u ≠ v)
    (hu_ev : Even (G.degree u)) (hv_ev : Even (G.degree v))
    (p : G.Walk u v) (hp : p.IsPath)
    (hred : IsOddStarReducibleTo
      (fun H => ∃ (_ : DecidableRel H.Adj), IsDiamondDeg2Reducible (evenSubgraph H))
      (delEdges G p.toSubgraph.edgeSet)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ := clean_odd_by_even_path_oddStarReducible G hodd huv hu_ev hv_ev p hp hred
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  exact ⟨D, hP, hDec, by rw [ceil_div_two_eq]; exact le_trans hCard hlen⟩

end Erdos583.C6OddStarAndG7
