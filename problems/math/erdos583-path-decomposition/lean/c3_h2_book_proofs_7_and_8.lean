import C5TriFreeCactusPTree

/-!
# Erdős Problem 583 — Stage 2 (`H2`: `Δ ≥ 6`) Book Proofs #7 & #8 (`C3H2BookProofs7And8`)

First Lean 4 `H2` (`Δ = 6` and arbitrary `Δ`) formalization module, proving —
with **0 `sorry`, 0 warnings, strictly `[propext, Classical.choice, Quot.sound]`**:

1. **Book Proof #7 (`erdos_583_of_windmill_cactus` — ALL `Δ`):**
   Every finite simple graph `G` (arbitrary `Δ`) whose even-degree subgraph `evenSubgraph G` is
   a generalized windmill (any number of triangles `K₃`, odd cycles `C_{2r+1}`, and even cycles
   `C_{2r}` sharing a single hub `u`, plus any attached forest) admits a clean pure path
   decomposition `L` with `L.length ≤ (|V| + 1) / 2` (and `L.length ≤ |V| / 2` when `|V|` is even).
   More generally, `clean_decomp_of_feedback_hub_triangle` proves the same whenever `evenSubgraph G`
   has a triangle `(u, a, b)` with `deg_{G_E}(a) = 2` and `IsEvenForest (delEdges G {s(a, u)})`.

2. **Book Proof #8 (`halfClean_deg6_allEven_notB0` — Breakthrough `Δ = 6` `HalfClean` Lift):**
   Let `G` have `∀ w, G.degree w ≤ 6`, `v : V` with `G.degree v = 6`, all 6 neighbors of `v` of
   even degree in `G`, and `B₀ ⊆ evenVerts G` with `v ∉ B₀`.
   Then `HalfClean` on `G - v` for `B₀ \ N_G(v)` **UNCONDITIONALLY** lifts to a clean path
   decomposition `L` of `G` with `2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card` (ZERO exceptions!).
   Also provides the induced-subgraph form `halfClean_deg6_allEven_notB0_of_induce`.

3. **First `Δ = 6` `H2` `PTree` Blocks in Lean 4:**
   - `pTree_of_six_regular_of_del_evenForest`
   - `pTree_of_six_regular_card_le_nine` (ALL 6-regular graphs of order `≤ 9`, i.e., `K_7`, `n = 8`, `n = 9`)
   - `pTree_of_six_regular_card_eight` (ALL 6-regular graphs on `n = 8`, i.e., `K_{2,2,2,2}`)
   - `pTree_of_six_regular_card_nine` (ALL 6-regular graphs on `n = 9`)
-/

namespace Erdos583.C3H2BookProofs7And8

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C6AllOdd
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C5TriFreeCactusPTree

/- ## Part 1: Book Proof #7 — All-`Δ` Generalized Windmill Cactus (`erdos_583_of_windmill_cactus`) -/

/-- A graph `F` is a **generalized windmill** with hub `u` if every simple cycle `c` of `F` passes
through `u` and every vertex `x ∈ c.support \ {u}` has no incident edges in `F` outside `c`.
Includes any number of `K₃`, `C_{2r+1}`, `C_{2r}` sharing `u`, plus any attached forest! -/
def IsGeneralizedWindmill {V : Type*} (F : SimpleGraph V) (u : V) : Prop :=
  ∀ {a : V} (c : F.Walk a a), c.IsCycle →
    u ∈ c.support ∧
    ∀ x ∈ c.support, x ≠ u → ∀ w : V, F.Adj x w → s(x, w) ∈ c.toSubgraph.edgeSet

/-- Exact path-count identity for any clean decomposition `L`:
`2 * L.length = |V_O(G)| + 2 * |evenSupport G L|`. -/
lemma two_mul_length_of_clean {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : List (PathPiece G)} (hclean : IsCleanDecomp G L) :
    2 * L.length =
      (Finset.univ.filter (fun v : V => Odd (G.degree v))).card +
      2 * (evenSupport G L).card := by
  have hsum := sum_endCount_eq_two_mul_length L
  rw [← hsum]
  have hpart : ∀ v : V,
      endCount L v =
        (if Odd (G.degree v) then 1 else 0) +
        (if v ∈ evenSupport G L then 2 else 0) := by
    intro v
    by_cases hodd : Odd (G.degree v)
    · have hnev : ¬ Even (G.degree v) := Nat.not_even_iff_odd.mpr hodd
      have hns : v ∉ evenSupport G L := fun hm => hnev (mem_evenSupport.mp hm).1
      simp only [if_pos hodd, if_neg hns, add_zero]
      exact hclean.2.1 v hodd
    · have hev : Even (G.degree v) := Nat.not_odd_iff_even.mp hodd
      simp only [if_neg hodd, zero_add]
      rcases hclean.2.2 v hev with h0 | h2
      · have hns : v ∉ evenSupport G L := fun hm => by
          have := (mem_evenSupport.mp hm).2; omega
        simp only [if_neg hns]; exact h0
      · have hs : v ∈ evenSupport G L := mem_evenSupport.mpr ⟨hev, h2⟩
        simp only [if_pos hs]; exact h2
  calc
    ∑ v : V, endCount L v
        = ∑ v : V, ((if Odd (G.degree v) then 1 else 0) +
            (if v ∈ evenSupport G L then 2 else 0)) := by
          refine Finset.sum_congr rfl (fun v _ => hpart v)
    _ = (∑ v : V, if Odd (G.degree v) then 1 else 0) +
        (∑ v : V, if v ∈ evenSupport G L then 2 else 0) := Finset.sum_add_distrib
    _ = (Finset.univ.filter (fun v : V => Odd (G.degree v))).card +
        2 * (evenSupport G L).card := by
          congr 1
          · simp [Finset.sum_boole]
          · simp [Finset.sum_ite_mem, Finset.univ_inter, mul_comm]

/-- Handshaking parity: the number of odd-degree vertices of any finite simple graph is even. -/
lemma even_card_oddVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Even (Finset.univ.filter (fun v : V => Odd (G.degree v))).card := by
  have hhs := G.sum_degrees_eq_twice_card_edges
  have hmod : (∑ v : V, G.degree v) % 2 = 0 := by omega
  have hsum_mod : (∑ v : V, G.degree v) % 2 =
      (Finset.univ.filter (fun v : V => Odd (G.degree v))).card % 2 := by
    have h1 : (∑ v : V, G.degree v) % 2 = (∑ v : V, (G.degree v % 2)) % 2 := by
      rw [Finset.sum_nat_mod]
    rw [h1]
    have h2 : ∀ v : V, G.degree v % 2 = if Odd (G.degree v) then 1 else 0 := by
      intro v
      by_cases ho : Odd (G.degree v)
      · rw [if_pos ho]; exact Nat.odd_iff.mp ho
      · rw [if_neg ho]; exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
    simp only [h2, Finset.sum_boole, Nat.cast_id]
  rw [Nat.even_iff]; omega

/-- From `2 * |evenSupport G L| ≤ |V_E(G)| + 1`, derive BOTH `L.length ≤ (n + 1) / 2` ALWAYS
AND `L.length ≤ n / 2` whenever `n` is even! -/
lemma length_bounds_of_evenSupport_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : List (PathPiece G)} (hclean : IsCleanDecomp G L)
    (hS : 2 * (evenSupport G L).card ≤
      (Finset.univ.filter (fun v : V => Even (G.degree v))).card + 1) :
    L.length ≤ (Fintype.card V + 1) / 2 ∧
    (Even (Fintype.card V) → L.length ≤ Fintype.card V / 2) := by
  have hlen := two_mul_length_of_clean hclean
  have hodd_ev := even_card_oddVerts G
  have hpart : (Finset.univ.filter (fun v : V => Odd (G.degree v))).card +
      (Finset.univ.filter (fun v : V => Even (G.degree v))).card = Fintype.card V := by
    have hdisj : Disjoint (Finset.univ.filter (fun v : V => Odd (G.degree v)))
        (Finset.univ.filter (fun v : V => Even (G.degree v))) := by
      rw [Finset.disjoint_filter]
      intro v _ ho he; exact (Nat.not_even_iff_odd.mpr ho) he
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter (fun v : V => Odd (G.degree v))) ∪
        (Finset.univ.filter (fun v : V => Even (G.degree v))) = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (Nat.even_or_odd (G.degree v)).symm
    rw [hunion, Finset.card_univ]
  constructor
  · omega
  · rintro ⟨k, hk⟩
    rcases hodd_ev with ⟨m, hm⟩
    omega

/-- Helper: `degree` after deleting a single edge `s(a, u)` from `G`. -/
private lemma degree_delSingleEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a u : V} (hau : G.Adj a u)
    [DecidableRel (delEdges G {s(a, u)}).Adj] :
    (delEdges G {s(a, u)}).degree a + 1 = G.degree a ∧
    (delEdges G {s(a, u)}).degree u + 1 = G.degree u ∧
    ∀ v : V, v ≠ a → v ≠ u → (delEdges G {s(a, u)}).degree v = G.degree v := by
  let G' := delEdges G {s(a, u)}
  have hNa : G'.neighborFinset a = (G.neighborFinset a).erase u := by
    ext w
    rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
    simp only [G', delEdges, Set.mem_singleton_iff]
    constructor
    · rintro ⟨haw, hne⟩
      refine ⟨fun hwu => hne (by subst hwu; rfl), haw⟩
    · rintro ⟨hwu, haw⟩
      refine ⟨haw, fun h => ?_⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hwu rfl
      · exact hau.ne h1
  have hNu : G'.neighborFinset u = (G.neighborFinset u).erase a := by
    ext w
    rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
    simp only [G', delEdges, Set.mem_singleton_iff]
    constructor
    · rintro ⟨huw, hne⟩
      refine ⟨fun hwa => hne (by subst hwa; exact Sym2.eq_swap), huw⟩
    · rintro ⟨hwa, huw⟩
      refine ⟨huw, fun h => ?_⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, rfl⟩
      · exact hau.ne h1.symm
      · exact hwa rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hNa]
    exact Finset.card_erase_add_one ((mem_neighborFinset G a u).mpr hau)
  · rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hNu]
    exact Finset.card_erase_add_one ((mem_neighborFinset G u a).mpr hau.symm)
  · intro v hva hvu
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    congr 1; ext w
    rw [mem_neighborFinset, mem_neighborFinset]
    simp only [G', delEdges, Set.mem_singleton_iff]
    refine ⟨fun h => h.1, fun h => ⟨h, fun heq => ?_⟩⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hva rfl
    · exact hvu rfl

/-- **Book Proof #7 Core (`clean_decomp_of_feedback_hub_triangle` — ALL `Δ`):**
If `evenSubgraph G` contains a triangle `(u, a, b)` where `a` has no other neighbors in
`evenSubgraph G` besides `{u, b}` and `G - s(a, u)` is an even-forest (`IsEvenForest`),
then `G` admits a clean path decomposition `L` with `L.length ≤ (|V| + 1) / 2`
(and `L.length ≤ |V| / 2` for even `|V|`). -/
theorem clean_decomp_of_feedback_hub_triangle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u a b : V}
    (hu_ev : Even (G.degree u)) (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b))
    (hua : G.Adj u a) (hub : G.Adj u b) (hab : G.Adj a b)
    (ha_deg2 : ∀ w : V, G.Adj a w → Even (G.degree w) → w = u ∨ w = b)
    [DecidableRel (delEdges G {s(a, u)}).Adj]
    (hfor : IsEvenForest (delEdges G {s(a, u)})) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      L.length ≤ (Fintype.card V + 1) / 2 ∧
      (Even (Fintype.card V) → L.length ≤ Fintype.card V / 2) := by
  classical
  let G' := delEdges G {s(a, u)}
  have hle : G' ≤ G := delEdges_le G _
  obtain ⟨hdeg_a, hdeg_u, hdeg_other⟩ := degree_delSingleEdge G hua.symm
  change G'.degree a + 1 = G.degree a at hdeg_a
  change G'.degree u + 1 = G.degree u at hdeg_u
  have hodd_a' : Odd (G'.degree a) := by rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hodd_u' : Odd (G'.degree u) := by rcases hu_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hbu : b ≠ u := hub.ne.symm
  have hba : b ≠ a := hab.ne.symm
  have hau : a ≠ u := hua.ne.symm
  have hev_b' : Even (G'.degree b) := by rw [hdeg_other b hba hbu]; exact hb_ev
  -- Apply `halfClean_of_evenForest` on `G'` to `B₀' = (evenVerts G) \ {u, a, b}`!
  let evenG : Finset V := Finset.univ.filter (fun v : V => Even (G.degree v))
  let B₀' : Finset V := ((evenG.erase u).erase a).erase b
  have hB0'_ev' : ∀ v ∈ B₀', Even (G'.degree v) := by
    intro v hv
    simp only [B₀', evenG, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [hdeg_other v hv.2.1 hv.2.2.1]
    exact hv.2.2.2
  obtain ⟨L₀', hclean₀', hhalf₀'⟩ := halfClean_of_evenForest G' hfor B₀' hB0'_ev'
  -- Ensure `endCount L' b = 2` (split at internal vertex `b` if `endCount L₀' b = 0`, using `G'.Adj b a`)!
  have hba' : G'.Adj b a := by
    refine ⟨hab.symm, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
    exact ⟨fun h => hba h.1, fun h => hbu h.1⟩
  have hex_L' : ∃ L' : List (PathPiece G'),
      IsCleanDecomp G' L' ∧
      endCount L' b = 2 ∧
      (∀ v : V, v ≠ b → endCount L' v = endCount L₀' v) := by
    rcases hclean₀'.2.2 b hev_b' with hb0 | hb2
    · obtain ⟨L', hL'_dec, hL'_b, hL'_ne⟩ := exists_split_at_internal hclean₀'.1 hba' hb0
      refine ⟨L', ⟨hL'_dec, ?_, ?_⟩, hL'_b, hL'_ne⟩
      · intro v hodd_v
        have hvb : v ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_v) hev_b'
        rw [hL'_ne v hvb]; exact hclean₀'.2.1 v hodd_v
      · intro v hev_v
        by_cases hvb : v = b
        · subst hvb; exact Or.inr hL'_b
        · rw [hL'_ne v hvb]; exact hclean₀'.2.2 v hev_v
    · exact ⟨L₀', hclean₀', hb2, fun _ _ => rfl⟩
  obtain ⟨L', hclean', hb_ec', hne_b'⟩ := hex_L'
  -- Map `L'` into `G` via `homLe hle`, then absorb `s(a, u)` at pivot `a`, target `u`!
  let L_map : List (PathPiece G) := L'.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL_map_pd : PairwiseEdgeDisj L_map := hclean'.1.1.map _ _
  have hL_map_end : ∀ v : V, endCount L_map v = endCount L' v :=
    fun v => endCount_map_apply (homLe hle) (homLe_injective hle) L' v
  have hL_map_union : edgeUnion L_map = G.edgeSet \ {s(a, u)} := by
    rw [edgeUnion_map, hclean'.1.2, delEdges_edgeSet]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      have heq : Sym2.map (homLe hle) e₀ = e₀ := by
        induction e₀ using Sym2.ind with | _ x y => rfl
      rwa [heq]
    · intro he
      exact ⟨e, he, by induction e using Sym2.ind with | _ x y => rfl⟩
  have hnot_au : s(a, u) ∉ edgeUnion L_map := by rw [hL_map_union]; simp
  have hu_pos : 1 ≤ endCount L_map u := by rw [hL_map_end u, hclean'.2.1 u hodd_u']
  have hnb_pos : ∀ w : V, s(a, w) ∈ edgeUnion L_map → 1 ≤ endCount L_map w := by
    intro w hw
    rw [hL_map_union, Set.mem_sdiff, Set.mem_singleton_iff] at hw
    have haw : G.Adj a w := hw.1
    have hwu : w ≠ u := fun h => hw.2 (by subst h; rfl)
    rw [hL_map_end w]
    by_cases hwb : w = b
    · subst hwb; omega
    · have hodd_w : Odd (G.degree w) := by
        by_contra hnot
        rcases ha_deg2 w haw (Nat.not_odd_iff_even.mp hnot) with rfl | rfl
        · exact hwu rfl
        · exact hwb rfl
      have hwa : w ≠ a := haw.ne.symm
      have hodd_w' : Odd (G'.degree w) := by rwa [hdeg_other w hwa hwu]
      rw [hclean'.2.1 w hodd_w']
  obtain ⟨L, _, hL_pd, hL_union, hL_a, hL_u, hL_other⟩ :=
    local_absorb_uncovered_edge L_map hL_map_pd a u hua.symm hnot_au hu_pos hnb_pos
  have hL_union_G : edgeUnion L = G.edgeSet := by
    rw [hL_union, hL_map_union]
    ext e; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨he, _⟩)
      · exact hua.symm
      · exact he
    · intro he
      by_cases h : e = s(a, u)
      · exact Or.inl h
      · exact Or.inr ⟨he, h⟩
  have ha_ec : endCount L a = 2 := by
    have := hclean'.2.1 a hodd_a'; rw [hL_map_end a] at hL_a; omega
  have hu_ec : endCount L u = 0 := by
    have := hclean'.2.1 u hodd_u'; rw [hL_map_end u] at hL_u; omega
  have hb_ec : endCount L b = 2 := by
    rw [hL_other b hba hbu, hL_map_end b, hb_ec']
  have hclean_L : IsCleanDecomp G L := by
    refine ⟨⟨hL_pd, hL_union_G⟩, ?_, ?_⟩
    · intro v hodd_v
      have hva : v ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_v) ha_ev
      have hvu : v ≠ u := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_v) hu_ev
      have hodd_v' : Odd (G'.degree v) := by rwa [hdeg_other v hva hvu]
      rw [hL_other v hva hvu, hL_map_end v, hclean'.2.1 v hodd_v']
    · intro v hev_v
      by_cases hva : v = a
      · subst hva; exact Or.inr ha_ec
      · by_cases hvu : v = u
        · subst hvu; exact Or.inl hu_ec
        · rw [hL_other v hva hvu, hL_map_end v]
          have hev_v' : Even (G'.degree v) := by rwa [hdeg_other v hva hvu]
          exact hclean'.2.2 v hev_v'
  -- Bound `evenSupport G L ⊆ insert a (insert b (B₀' ∩ evenSupport G' L₀'))`!
  have hS_sub : evenSupport G L ⊆ insert a (insert b (B₀' ∩ evenSupport G' L₀')) := by
    intro v hv
    obtain ⟨hev_v, hec_v⟩ := mem_evenSupport.mp hv
    simp only [Finset.mem_insert, Finset.mem_inter]
    by_cases hva : v = a
    · exact Or.inl hva
    · by_cases hvb : v = b
      · exact Or.inr (Or.inl hvb)
      · right; right
        have hvu : v ≠ u := fun h => by subst h; omega
        have hvB0' : v ∈ B₀' := by
          simp only [B₀', evenG, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hvb, hva, hvu, hev_v⟩
        refine ⟨hvB0', mem_evenSupport.mpr ⟨hB0'_ev' v hvB0', ?_⟩⟩
        rw [← hne_b' v hvb, ← hL_map_end v, ← hL_other v hva hvu]
        exact hec_v
  have hB0'_card : B₀'.card + 3 = evenG.card := by
    have hu_in : u ∈ evenG := by simp [evenG, hu_ev]
    have ha_in : a ∈ evenG.erase u := Finset.mem_erase.mpr ⟨hau, by simp [evenG, ha_ev]⟩
    have hb_in : b ∈ (evenG.erase u).erase a :=
      Finset.mem_erase.mpr ⟨hba, Finset.mem_erase.mpr ⟨hbu, by simp [evenG, hb_ev]⟩⟩
    have h1 := Finset.card_erase_add_one hb_in
    have h2 := Finset.card_erase_add_one ha_in
    have h3 := Finset.card_erase_add_one hu_in
    dsimp only [B₀']; omega
  have hS_card : (evenSupport G L).card ≤ 2 + (B₀' ∩ evenSupport G' L₀').card := by
    have h1 := Finset.card_le_card hS_sub
    have h2 := Finset.card_insert_le a (insert b (B₀' ∩ evenSupport G' L₀'))
    have h3 := Finset.card_insert_le b (B₀' ∩ evenSupport G' L₀')
    omega
  have hS_bound : 2 * (evenSupport G L).card ≤ evenG.card + 1 := by omega
  obtain ⟨hb1, hb2⟩ := length_bounds_of_evenSupport_le hclean_L hS_bound
  exact ⟨L, hclean_L, hb1, hb2⟩

/-- **Book Proof #7 (`erdos_583_of_windmill_cactus` — ALL `Δ`!):**
Every finite simple graph `G` (arbitrary `Δ`) whose even-degree subgraph `evenSubgraph G` is a
generalized windmill with hub `u` admits a clean path decomposition `L` of size
`≤ (|V| + 1) / 2` (and `≤ |V| / 2` when `|V|` is even)! -/
theorem erdos_583_of_windmill_cactus {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (hwind : IsGeneralizedWindmill (evenSubgraph G) u) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      L.length ≤ (Fintype.card V + 1) / 2 ∧
      (Even (Fintype.card V) → L.length ≤ Fintype.card V / 2) := by
  classical
  by_cases htri : ∃ (v₀ : V) (c : (evenSubgraph G).Walk v₀ v₀), c.IsCycle ∧ c.length = 3
  · rcases htri with ⟨v₀, c, hc, hlen3⟩
    obtain ⟨hu_mem, hdeg2⟩ := hwind c hc
    let cr := c.rotate u hu_mem
    have hcr : cr.IsCycle := hc.rotate hu_mem
    have hcr_len : cr.length = 3 := by simpa [cr] using hlen3
    -- Unpack the 3 edges of `cr : (evenSubgraph G).Walk u u`!
    cases hcr_eq : cr with
    | nil => rw [hcr_eq] at hcr_len; simp at hcr_len
    | @cons _ a _ hua' p1 =>
      cases p1 with
      | nil => rw [hcr_eq] at hcr_len; simp at hcr_len
      | @cons _ b _ hab' p2 =>
        cases p2 with
        | nil => rw [hcr_eq] at hcr_len; simp at hcr_len
        | @cons _ u' _ hbu' p3 =>
          cases p3 with
          | nil =>
            have hu_ev : Even (G.degree u) := hua'.2.1
            have ha_ev : Even (G.degree a) := hua'.2.2
            have hb_ev : Even (G.degree b) := hab'.2.2
            have hua : G.Adj u a := hua'.1
            have hab : G.Adj a b := hab'.1
            have hub : G.Adj u b := hbu'.1.symm
            have ha_ne_u : a ≠ u := hua.ne.symm
            have ha_in_c : a ∈ c.support := by
              rw [← Walk.mem_support_rotate_iff (h := hu_mem)]
              change a ∈ cr.support
              rw [hcr_eq]; simp
            have ha_deg2 : ∀ w : V, G.Adj a w → Even (G.degree w) → w = u ∨ w = b := by
              intro w haw hw_ev
              have hmem := hdeg2 a ha_in_c ha_ne_u w ⟨haw, ha_ev, hw_ev⟩
              rw [Walk.mem_edges_toSubgraph] at hmem
              have hmem_r : s(a, w) ∈ cr.edges :=
                (c.rotate_edges u hu_mem).mem_iff.mpr hmem
              rw [hcr_eq] at hmem_r
              simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
                or_false, Sym2.eq_iff] at hmem_r
              rcases hmem_r with (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨_, h2⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)
              · exact absurd h1 ha_ne_u
              · exact Or.inl h2
              · exact Or.inr h2
              · exact absurd h1 hab.ne
              · exact absurd h1 hab.ne
              · exact absurd h1 ha_ne_u
            -- Show `IsEvenForest (delEdges G {s(a, u)})` since `u` becomes ODD!
            have hfor : IsEvenForest (delEdges G {s(a, u)}) := by
              intro x cy hcy
              obtain ⟨hdeg_a, hdeg_u, hdeg_other⟩ := degree_delSingleEdge G hua.symm
              have hodd_a' : Odd ((delEdges G {s(a, u)}).degree a) := by
                rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
              have hodd_u' : Odd ((delEdges G {s(a, u)}).degree u) := by
                rcases hu_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
              have hsub_le : evenSubgraph (delEdges G {s(a, u)}) ≤ evenSubgraph G := by
                intro p q ⟨hpq, hp_ev, hq_ev⟩
                have hpa : p ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_a') hp_ev
                have hpu : p ≠ u := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_u') hp_ev
                have hqa : q ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_a') hq_ev
                have hqu : q ≠ u := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_u') hq_ev
                exact ⟨hpq.1, by rwa [← hdeg_other p hpa hpu], by rwa [← hdeg_other q hqa hqu]⟩
              let cyG : (evenSubgraph G).Walk x x := cy.map (homLe hsub_le)
              have hcyG : cyG.IsCycle := hcy.map (homLe_injective hsub_le)
              have hu_in_cyG : u ∈ cyG.support := (hwind cyG hcyG).1
              have hu_in_cy : u ∈ cy.support := by simpa [cyG, Walk.support_map, homLe] using hu_in_cyG
              -- Every vertex in a cycle of `evenSubgraph G'` has an incident edge, hence is EVEN in `G'`!
              let cyr := cy.rotate u hu_in_cy
              have hcyr : cyr.IsCycle := hcy.rotate hu_in_cy
              cases hcyr_eq : cyr with
              | nil => exact hcyr.ne_nil hcyr_eq
              | @cons _ z _ huz _ => exact (Nat.not_even_iff_odd.mpr hodd_u') huz.2.1
            exact clean_decomp_of_feedback_hub_triangle G hu_ev ha_ev hb_ev hua hub hab ha_deg2 hfor
          | cons _ _ => rw [hcr_eq] at hcr_len; simp at hcr_len
  · -- No triangles in `evenSubgraph G` ⇒ `EveryCycleIsEndCycle (evenSubgraph G)`!
    have hec : EveryCycleIsEndCycle (evenSubgraph G) := by
      intro a c hc
      have hge3 : 3 ≤ c.length := hc.three_le_length
      have hne3 : c.length ≠ 3 := fun h3 => htri ⟨a, c, hc, h3⟩
      obtain ⟨hu, hdeg2⟩ := hwind c hc
      exact ⟨by omega, u, hu, hdeg2⟩
    let evenG : Finset V := Finset.univ.filter (fun v : V => Even (G.degree v))
    obtain ⟨L, hclean, hhalf⟩ :=
      halfClean_of_everyCycleIsEndCycle G hec evenG (fun v hv => (Finset.mem_filter.mp hv).2)
    have hinter : evenG ∩ evenSupport G L = evenSupport G L := by
      ext v; simp only [Finset.mem_inter, evenG, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨(mem_evenSupport.mp h).1, h⟩⟩
    rw [hinter] at hhalf
    have hS_bound : 2 * (evenSupport G L).card ≤
        (Finset.univ.filter (fun v : V => Even (G.degree v))).card + 1 := by
      dsimp only [evenG] at hhalf; omega
    obtain ⟨hb1, hb2⟩ := length_bounds_of_evenSupport_le hclean hS_bound
    exact ⟨L, hclean, hb1, hb2⟩

/- ## Part 2: Book Proof #8 — Breakthrough `Δ = 6` `HalfClean` Lift (`halfClean_deg6_allEven_notB0`) -/

/-- Delete all edges incident to vertex `v`, leaving `v` isolated on the same vertex type `V`. -/
def deleteVertexEdges {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph V :=
  delEdges G {e | v ∈ e}

lemma deleteVertexEdges_adj {V : Type*} {G : SimpleGraph V} {v x y : V} :
    (deleteVertexEdges G v).Adj x y ↔ G.Adj x y ∧ x ≠ v ∧ y ≠ v := by
  simp only [deleteVertexEdges, delEdges, Set.mem_ofPred_eq, Sym2.mem_iff, not_or]
  exact ⟨fun ⟨h, h1, h2⟩ => ⟨h, Ne.symm h1, Ne.symm h2⟩,
    fun ⟨h, h1, h2⟩ => ⟨h, Ne.symm h1, Ne.symm h2⟩⟩

instance instDecidableRelDeleteVertexEdges {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    DecidableRel (deleteVertexEdges G v).Adj :=
  fun x y => decidable_of_iff (G.Adj x y ∧ x ≠ v ∧ y ≠ v) deleteVertexEdges_adj.symm

lemma deleteVertexEdges_le {V : Type*} (G : SimpleGraph V) (v : V) :
    deleteVertexEdges G v ≤ G := delEdges_le G _

lemma deleteVertexEdges_degree_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    [DecidableRel (deleteVertexEdges G v).Adj] :
    (deleteVertexEdges G v).degree v = 0 := by
  rw [← (deleteVertexEdges G v).card_neighborFinset_eq_degree, Finset.card_eq_zero]
  ext w
  rw [mem_neighborFinset, deleteVertexEdges_adj]
  simp

lemma deleteVertexEdges_degree_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v w : V} (hvw : G.Adj v w)
    [DecidableRel (deleteVertexEdges G v).Adj] :
    (deleteVertexEdges G v).degree w + 1 = G.degree w := by
  have hN : (deleteVertexEdges G v).neighborFinset w = (G.neighborFinset w).erase v := by
    ext x
    rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset, deleteVertexEdges_adj]
    exact ⟨fun ⟨hwx, _, hxv⟩ => ⟨hxv, hwx⟩, fun ⟨hxv, hwx⟩ => ⟨hwx, hvw.ne.symm, hxv⟩⟩
  rw [← (deleteVertexEdges G v).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hN]
  exact Finset.card_erase_add_one ((mem_neighborFinset G w v).mpr hvw.symm)

lemma deleteVertexEdges_degree_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v w : V} (hwv : w ≠ v) (hnot : ¬ G.Adj v w)
    [DecidableRel (deleteVertexEdges G v).Adj] :
    (deleteVertexEdges G v).degree w = G.degree w := by
  rw [← (deleteVertexEdges G v).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  congr 1; ext x
  rw [mem_neighborFinset, mem_neighborFinset, deleteVertexEdges_adj]
  refine ⟨fun h => h.1, fun h => ⟨h, hwv, fun hxv => hnot (by subst hxv; exact h.symm)⟩⟩

lemma not_mem_support_of_deleteVertexEdges {V : Type*} {G : SimpleGraph V} {v : V}
    (P : PathPiece (deleteVertexEdges G v)) : v ∉ P.walk.support := by
  rcases P with ⟨a, b, w, _, hne⟩
  intro hv
  have hex' : ∀ {a b : V} (w : (deleteVertexEdges G v).Walk a b),
      ¬ w.Nil → ∀ z ∈ w.support, ∃ u : V, (deleteVertexEdges G v).Adj z u := by
    intro a b w
    induction w with
    | nil => intro h; exact absurd Walk.Nil.nil h
    | @cons x y c hxy w' ih =>
      intro _ z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ⟨y, hxy⟩
      · cases w' with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at hz'
          subst hz'; exact ⟨x, hxy.symm⟩
        | @cons _ y' _ hyy' w'' =>
          exact ih (by intro h; cases h) z hz'
  have hnn : ¬ w.Nil := by intro h; cases h; exact hne rfl
  obtain ⟨u, hvu⟩ := hex' w hnn v hv
  exact (deleteVertexEdges_adj.mp hvu).2.1 rfl

/- ### Piece Constructors & Splitting Helpers -/

private def singleEdgePiece {V : Type*} {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    PathPiece G where
  fst := a
  snd := b
  walk := Walk.cons h Walk.nil
  isPath := by simp [Walk.cons_isPath_iff, h.ne]
  ne_ends := h.ne

private lemma singleEdgePiece_edgeSet {V : Type*} {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    (singleEdgePiece h).walk.toSubgraph.edgeSet = {s(a, b)} := by
  ext e; simp [singleEdgePiece]

private def twoEdgePiece {V : Type*} {G : SimpleGraph V} {a v b : V}
    (h1 : G.Adj a v) (h2 : G.Adj v b) (hab : a ≠ b) : PathPiece G where
  fst := a
  snd := b
  walk := Walk.cons h1 (Walk.cons h2 Walk.nil)
  isPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨by simp [Walk.cons_isPath_iff, h2.ne], ?_⟩
    simp [h1.ne, hab]
  ne_ends := hab

private lemma twoEdgePiece_edgeSet {V : Type*} {G : SimpleGraph V} {a v b : V}
    (h1 : G.Adj a v) (h2 : G.Adj v b) (hab : a ≠ b) :
    (twoEdgePiece h1 h2 hab).walk.toSubgraph.edgeSet = {s(a, v), s(v, b)} := by
  ext e; simp [twoEdgePiece, or_comm]

/-- The other endpoint of a `PathPiece G` opposite `w`. -/
private def otherEnd {V : Type*} [DecidableEq V] {G : SimpleGraph V} (P : PathPiece G) (w : V) : V :=
  if w = P.fst then P.snd else P.fst

private lemma otherEnd_ne {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w : V} (hw : w = P.fst ∨ w = P.snd) :
    otherEnd P w ≠ w := by
  unfold otherEnd
  split_ifs with h
  · rw [h]; exact P.ne_ends.symm
  · rcases hw with h1 | h2
    · exact absurd h1 h
    · rw [h2]; exact P.ne_ends

private lemma otherEnd_mem_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (w : V) : otherEnd P w ∈ P.walk.support := by
  unfold otherEnd
  split_ifs
  · exact Walk.end_mem_support P.walk
  · exact Walk.start_mem_support P.walk

private lemma mem_ends_iff_eq_or_otherEnd {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w : V} (hw : w = P.fst ∨ w = P.snd) (z : V) :
    (z = P.fst ∨ z = P.snd) ↔ (z = w ∨ z = otherEnd P w) := by
  unfold otherEnd
  split_ifs with h
  · subst h; rfl
  · rcases hw with h1 | h2
    · exact absurd h1 h
    · subst h2; exact or_comm

/-- Extend a path `P` by one edge `(w, v)` at endpoint `w`, given `v ∉ P.walk.support`. -/
private def extendPiece1 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v : V} (hw : w = P.fst ∨ w = P.snd)
    (hwv : G.Adj w v) (hv : v ∉ P.walk.support) : PathPiece G :=
  if h : w = P.fst then
    { fst := v
      snd := P.snd
      walk := Walk.cons (h ▸ hwv.symm) P.walk
      isPath := (Walk.cons_isPath_iff _ _).mpr ⟨P.isPath, hv⟩
      ne_ends := fun heq => hv (heq ▸ Walk.end_mem_support P.walk) }
  else
    have h2 : w = P.snd := hw.resolve_left h
    { fst := v
      snd := P.fst
      walk := Walk.cons (h2 ▸ hwv.symm) P.walk.reverse
      isPath := (Walk.cons_isPath_iff _ _).mpr ⟨P.isPath.reverse, by simpa using hv⟩
      ne_ends := fun heq => hv (heq ▸ Walk.start_mem_support P.walk) }

private lemma extendPiece1_ends {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v : V} (hw : w = P.fst ∨ w = P.snd)
    (hwv : G.Adj w v) (hv : v ∉ P.walk.support) :
    (extendPiece1 P hw hwv hv).fst = v ∧ (extendPiece1 P hw hwv hv).snd = otherEnd P w := by
  unfold extendPiece1 otherEnd
  split_ifs <;> exact ⟨rfl, rfl⟩

private lemma extendPiece1_edgeSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v : V} (hw : w = P.fst ∨ w = P.snd)
    (hwv : G.Adj w v) (hv : v ∉ P.walk.support) :
    (extendPiece1 P hw hwv hv).walk.toSubgraph.edgeSet =
      insert s(v, w) P.walk.toSubgraph.edgeSet := by
  unfold extendPiece1
  by_cases h : w = P.fst
  · rw [dif_pos h]; subst h
    ext e; simp
  · rw [dif_neg h]
    have h2 : w = P.snd := hw.resolve_left h
    subst h2
    ext e; simp

/-- Extend a path `P` by two edges `(w, v)` and `(v, x)` at endpoint `w`, given `v, x ∉ P.walk.support`. -/
private def extendPiece2 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v x : V} (hw : w = P.fst ∨ w = P.snd)
    (hwv : G.Adj w v) (hvx : G.Adj v x)
    (hv : v ∉ P.walk.support) (hx : x ∉ P.walk.support) : PathPiece G :=
  if h : w = P.fst then
    { fst := x
      snd := P.snd
      walk := Walk.cons hvx.symm (Walk.cons (h ▸ hwv.symm) P.walk)
      isPath := by
        rw [Walk.cons_isPath_iff]
        refine ⟨(Walk.cons_isPath_iff _ _).mpr ⟨P.isPath, hv⟩, ?_⟩
        simp [hvx.ne.symm, hx]
      ne_ends := fun heq => hx (heq ▸ Walk.end_mem_support P.walk) }
  else
    have h2 : w = P.snd := hw.resolve_left h
    { fst := x
      snd := P.fst
      walk := Walk.cons hvx.symm (Walk.cons (h2 ▸ hwv.symm) P.walk.reverse)
      isPath := by
        rw [Walk.cons_isPath_iff]
        refine ⟨(Walk.cons_isPath_iff _ _).mpr ⟨P.isPath.reverse, by simpa using hv⟩, ?_⟩
        simp [hvx.ne.symm, hx]
      ne_ends := fun heq => hx (heq ▸ Walk.start_mem_support P.walk) }

private lemma extendPiece2_ends {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v x : V} (hw : w = P.fst ∨ w = P.snd)
    (hwv : G.Adj w v) (hvx : G.Adj v x)
    (hv : v ∉ P.walk.support) (hx : x ∉ P.walk.support) :
    (extendPiece2 P hw hwv hvx hv hx).fst = x ∧
    (extendPiece2 P hw hwv hvx hv hx).snd = otherEnd P w := by
  unfold extendPiece2 otherEnd
  split_ifs <;> exact ⟨rfl, rfl⟩

private lemma extendPiece2_edgeSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v x : V} (hw : w = P.fst ∨ w = P.snd)
    (hwv : G.Adj w v) (hvx : G.Adj v x)
    (hv : v ∉ P.walk.support) (hx : x ∉ P.walk.support) :
    (extendPiece2 P hw hwv hvx hv hx).walk.toSubgraph.edgeSet =
      insert s(v, x) (insert s(v, w) P.walk.toSubgraph.edgeSet) := by
  unfold extendPiece2
  by_cases h : w = P.fst
  · rw [dif_pos h]; subst h
    ext e; simp [Sym2.eq_swap]; tauto
  · rw [dif_neg h]
    have h2 : w = P.snd := hw.resolve_left h
    subst h2
    ext e; simp [Sym2.eq_swap]; tauto

/-- Split a path `P` at an internal vertex `z ∈ P.walk.support` (`z ≠ P.fst`, `z ≠ P.snd`)
into two edge-disjoint paths `(A, B)` with `A : P.fst → z` and `B : z → P.snd`. -/
private def splitPathAtInternal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {z : V} (hz : z ∈ P.walk.support)
    (hz1 : z ≠ P.fst) (hz2 : z ≠ P.snd) : PathPiece G × PathPiece G :=
  ( { fst := P.fst
      snd := z
      walk := P.walk.takeUntil z hz
      isPath := P.isPath.takeUntil hz
      ne_ends := hz1.symm },
    { fst := z
      snd := P.snd
      walk := P.walk.dropUntil z hz
      isPath := P.isPath.dropUntil hz
      ne_ends := hz2 } )

private lemma splitPathAtInternal_spec {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {z : V} (hz : z ∈ P.walk.support)
    (hz1 : z ≠ P.fst) (hz2 : z ≠ P.snd) :
    let A := (splitPathAtInternal P hz hz1 hz2).1
    let B := (splitPathAtInternal P hz hz1 hz2).2
    A.fst = P.fst ∧ A.snd = z ∧ B.fst = z ∧ B.snd = P.snd ∧
    Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet ∧
    A.walk.toSubgraph.edgeSet ∪ B.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
    (∀ y ∈ A.walk.support, y ∈ P.walk.support) ∧
    (∀ y ∈ B.walk.support, y ∈ P.walk.support) ∧
    (∀ y, y ∈ A.walk.support → y ∈ B.walk.support → y = z) ∧
    (∀ y ∈ P.walk.support, y ∈ A.walk.support ∨ y ∈ B.walk.support) ∧
    (∀ y ∈ P.walk.support, P.walk.support.idxOf y < P.walk.support.idxOf z → y ∉ B.walk.support) ∧
    (∀ y ∈ P.walk.support, P.walk.support.idxOf z < P.walk.support.idxOf y → y ∉ A.walk.support) := by
  intro A B
  have hspec : (P.walk.takeUntil z hz).append (P.walk.dropUntil z hz) = P.walk := P.walk.take_spec hz
  have hedg : A.walk.edges ++ B.walk.edges = P.walk.edges := by
    change (P.walk.takeUntil z hz).edges ++ (P.walk.dropUntil z hz).edges = P.walk.edges
    rw [← Walk.edges_append, hspec]
  have hnd_e : P.walk.edges.Nodup := P.isPath.edges_nodup
  have hnd_s : P.walk.support.Nodup := P.isPath.support_nodup
  have hdisj : Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]
    intro e heA heB
    rw [Walk.mem_edges_toSubgraph] at heA heB
    rw [← hedg, List.nodup_append] at hnd_e
    exact hnd_e.2.2 e heA e heB rfl
  have hunion : A.walk.toSubgraph.edgeSet ∪ B.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
    ext e; simp only [Set.mem_union, Walk.mem_edges_toSubgraph, ← hedg, List.mem_append]
  have hsupp_app : P.walk.support = A.walk.support ++ B.walk.support.tail := by
    have h1 := Walk.support_append (P.walk.takeUntil z hz) (P.walk.dropUntil z hz)
    exact (congrArg Walk.support hspec).symm.trans h1
  have hB_cons : B.walk.support = z :: B.walk.support.tail :=
    (Walk.cons_tail_support B.walk).symm
  have hsubA : ∀ y ∈ A.walk.support, y ∈ P.walk.support := by
    intro y hy; rw [hsupp_app]; exact List.mem_append_left _ hy
  have hsubB : ∀ y ∈ B.walk.support, y ∈ P.walk.support := by
    intro y hy
    rw [hB_cons, List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact hz
    · rw [hsupp_app]; exact List.mem_append_right _ hy'
  have hAB_disj_tail : ∀ y ∈ A.walk.support, y ∉ B.walk.support.tail := by
    rw [hsupp_app, List.nodup_append] at hnd_s
    intro y hyA hyB; exact hnd_s.2.2 y hyA y hyB rfl
  have hinter : ∀ y, y ∈ A.walk.support → y ∈ B.walk.support → y = z := by
    intro y hyA hyB
    rw [hB_cons, List.mem_cons] at hyB
    rcases hyB with rfl | hyB'
    · rfl
    · exact absurd hyB' (hAB_disj_tail y hyA)
  have hcov : ∀ y ∈ P.walk.support, y ∈ A.walk.support ∨ y ∈ B.walk.support := by
    intro y hy
    rw [hsupp_app, List.mem_append] at hy
    rcases hy with hyA | hyB
    · exact Or.inl hyA
    · exact Or.inr (by rw [hB_cons]; exact List.mem_cons_of_mem _ hyB)
  -- Index comparison via `P.walk.support = A.walk.support ++ B.walk.support.tail`!
  have hzA : z ∈ A.walk.support := Walk.end_mem_support A.walk
  have hidx_z : P.walk.support.idxOf z = A.walk.support.idxOf z := by
    rw [hsupp_app, List.idxOf_append_of_mem hzA]
  have hidx_z_lt : P.walk.support.idxOf z < A.walk.support.length := by
    rw [hidx_z]; exact List.idxOf_lt_length_of_mem hzA
  have hlt_B : ∀ y ∈ P.walk.support,
      P.walk.support.idxOf y < P.walk.support.idxOf z → y ∉ B.walk.support := by
    intro y _ hlt hyB
    rw [hB_cons, List.mem_cons] at hyB
    rcases hyB with rfl | hyB'
    · omega
    · have hnotA : y ∉ A.walk.support := fun hyA => hAB_disj_tail y hyA hyB'
      have hge : A.walk.support.length ≤ P.walk.support.idxOf y := by
        rw [hsupp_app, List.idxOf_append_of_notMem hnotA]; omega
      omega
  have hgt_A : ∀ y ∈ P.walk.support,
      P.walk.support.idxOf z < P.walk.support.idxOf y → y ∉ A.walk.support := by
    intro y _ hgt hyA
    have hz_last : A.walk.support.getLast (Walk.support_ne_nil A.walk) = z :=
      Walk.getLast_support A.walk
    have hndA : A.walk.support.Nodup := A.isPath.support_nodup
    have hpos_ne : 0 < A.walk.support.length := List.length_pos_iff.mpr (Walk.support_ne_nil A.walk)
    have hget_z : A.walk.support[A.walk.support.length - 1]'(by omega) = z := by
      rw [← List.getLast_eq_getElem]; exact hz_last
    have hidx_z_eq : A.walk.support.idxOf z = A.walk.support.length - 1 := by
      rw [← hget_z, List.Nodup.idxOf_getElem hndA]
    have hidx_y_eq : P.walk.support.idxOf y = A.walk.support.idxOf y := by
      rw [hsupp_app, List.idxOf_append_of_mem hyA]
    have hidx_y_lt : A.walk.support.idxOf y < A.walk.support.length :=
      List.idxOf_lt_length_of_mem hyA
    omega
  exact ⟨rfl, rfl, rfl, rfl, hdisj, hunion, hsubA, hsubB, hinter, hcov, hlt_B, hgt_A⟩

/- ### Internal Vertex Degree Pigeonhole (`exists_avoiding_of_deg_le_five`) -/

private lemma exists_inc_edge_of_mem_support {V : Type*} {H : SimpleGraph V}
    (P : PathPiece H) {x : V} (hx : x ∈ P.walk.support) :
    ∃ e ∈ P.walk.edges, x ∈ e := by
  rcases P with ⟨a, b, w, _, hne⟩
  have hex : ∀ {a b : V} (w : H.Walk a b), ¬ w.Nil → ∀ z ∈ w.support, ∃ e ∈ w.edges, z ∈ e := by
    intro a b w
    induction w with
    | nil => intro h; exact absurd Walk.Nil.nil h
    | @cons u v c huv w' ih =>
      intro _ z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with hzu | hz'
      · subst hzu; exact ⟨s(z, v), by simp, by simp⟩
      · cases w' with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at hz'
          subst hz'
          exact ⟨s(u, z), by simp, by simp⟩
        | @cons _ v' _ hvv' w'' =>
          obtain ⟨e, he, hze⟩ := ih (by intro h; cases h) z hz'
          exact ⟨e, List.mem_cons_of_mem _ he, hze⟩
  have hnn : ¬ w.Nil := by intro h; cases h; exact hne rfl
  exact hex w hnn x hx

private lemma exists_avoiding_of_deg_le_five {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L : List (PathPiece H)} (hpd : PairwiseEdgeDisj L)
    {i₁ i₂ i₃ i₄ : Fin L.length}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    {x : V} (hdeg : H.degree x ≤ 5)
    (hx4 : x = (L[i₄.val]).fst ∨ x = (L[i₄.val]).snd)
    (hx1 : x ≠ (L[i₁.val]).fst ∧ x ≠ (L[i₁.val]).snd)
    (hx2 : x ≠ (L[i₂.val]).fst ∧ x ≠ (L[i₂.val]).snd)
    (hx3 : x ≠ (L[i₃.val]).fst ∧ x ≠ (L[i₃.val]).snd) :
    x ∉ (L[i₁.val]).walk.support ∨
    x ∉ (L[i₂.val]).walk.support ∨
    x ∉ (L[i₃.val]).walk.support := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨hm1, hm2, hm3⟩ := hnot
  let inc (P : PathPiece H) : Finset (Sym2 V) := P.walk.edges.toFinset.filter (fun e => x ∈ e)
  have hinc_sub : ∀ (i : Fin L.length), inc (L[i.val]) ⊆ H.incidenceFinset x := by
    intro i e he
    simp only [inc, Finset.mem_filter, List.mem_toFinset] at he
    rw [mem_incidenceFinset]
    exact ⟨Walk.edges_subset_edgeSet _ he.1, he.2⟩
  have hinc_disj : ∀ {a b : Fin L.length}, a ≠ b → Disjoint (inc (L[a.val])) (inc (L[b.val])) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro e hea heb
    simp only [inc, Finset.mem_filter, List.mem_toFinset] at hea heb
    have hdisj : Disjoint (L[a.val]).walk.toSubgraph.edgeSet (L[b.val]).walk.toSubgraph.edgeSet := by
      rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpd a.val b.val a.isLt b.isLt hlt
      · exact (List.pairwise_iff_getElem.mp hpd b.val a.val b.isLt a.isLt hgt).symm
    exact Set.disjoint_left.mp hdisj ((Walk.mem_edges_toSubgraph _).mpr hea.1)
      ((Walk.mem_edges_toSubgraph _).mpr heb.1)
  have hinc_ge2 : ∀ (P : PathPiece H), x ∈ P.walk.support → x ≠ P.fst → x ≠ P.snd →
      2 ≤ (inc P).card := by
    intro P hxP hx1' hx2'
    have hsp := splitPathAtInternal_spec P hxP hx1' hx2'
    let A := (splitPathAtInternal P hxP hx1' hx2').1
    let B := (splitPathAtInternal P hxP hx1' hx2').2
    obtain ⟨e1, he1, hxe1⟩ := exists_inc_edge_of_mem_support A (Walk.end_mem_support A.walk)
    obtain ⟨e2, he2, hxe2⟩ := exists_inc_edge_of_mem_support B (Walk.start_mem_support B.walk)
    have he1_ne_e2 : e1 ≠ e2 := fun heq => by
      subst heq
      exact Set.disjoint_left.mp hsp.2.2.2.2.1
        ((Walk.mem_edges_toSubgraph _).mpr he1) ((Walk.mem_edges_toSubgraph _).mpr he2)
    have hmemP : ∀ {e}, e ∈ A.walk.edges ∨ e ∈ B.walk.edges → e ∈ P.walk.edges := by
      intro e he
      have h1 : e ∈ A.walk.toSubgraph.edgeSet ∪ B.walk.toSubgraph.edgeSet := by
        rcases he with h | h
        · exact Or.inl ((Walk.mem_edges_toSubgraph _).mpr h)
        · exact Or.inr ((Walk.mem_edges_toSubgraph _).mpr h)
      rw [hsp.2.2.2.2.2.1, Walk.mem_edges_toSubgraph] at h1
      exact h1
    have hsub2 : ({e1, e2} : Finset (Sym2 V)) ⊆ inc P := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      simp only [inc, Finset.mem_filter, List.mem_toFinset]
      rcases he with rfl | rfl
      · exact ⟨hmemP (Or.inl he1), hxe1⟩
      · exact ⟨hmemP (Or.inr he2), hxe2⟩
    have hc2 : ({e1, e2} : Finset (Sym2 V)).card = 2 := Finset.card_pair he1_ne_e2
    have := Finset.card_le_card hsub2; omega
  have h1_ge2 : 2 ≤ (inc (L[i₁.val])).card := hinc_ge2 _ hm1 hx1.1 hx1.2
  have h2_ge2 : 2 ≤ (inc (L[i₂.val])).card := hinc_ge2 _ hm2 hx2.1 hx2.2
  have h3_ge2 : 2 ≤ (inc (L[i₃.val])).card := hinc_ge2 _ hm3 hx3.1 hx3.2
  have h4_ge1 : 1 ≤ (inc (L[i₄.val])).card := by
    have hm4 : x ∈ (L[i₄.val]).walk.support := by
      rcases hx4 with h | h <;> rw [h]
      · exact Walk.start_mem_support _
      · exact Walk.end_mem_support _
    obtain ⟨e, he, hxe⟩ := exists_inc_edge_of_mem_support _ hm4
    exact Finset.card_pos.mpr ⟨e, by simp [inc, he, hxe]⟩
  have hU_sub : inc (L[i₁.val]) ∪ inc (L[i₂.val]) ∪ inc (L[i₃.val]) ∪ inc (L[i₄.val]) ⊆
      H.incidenceFinset x := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
    · exact hinc_sub i₁
    · exact hinc_sub i₂
    · exact hinc_sub i₃
    · exact hinc_sub i₄
  have hd12 : Disjoint (inc (L[i₁.val])) (inc (L[i₂.val])) := hinc_disj h12
  have hd12_3 : Disjoint (inc (L[i₁.val]) ∪ inc (L[i₂.val])) (inc (L[i₃.val])) :=
    Finset.disjoint_union_left.mpr ⟨hinc_disj h13, hinc_disj h23⟩
  have hd123_4 : Disjoint (inc (L[i₁.val]) ∪ inc (L[i₂.val]) ∪ inc (L[i₃.val])) (inc (L[i₄.val])) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hinc_disj h14, hinc_disj h24⟩, hinc_disj h34⟩
  have hcard_U := Finset.card_le_card hU_sub
  rw [Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
    Finset.card_union_of_disjoint hd12, H.card_incidenceFinset_eq_degree] at hcard_U
  omega

/- ### The 5 Vertex-`v` Lift Lemmas -/

private lemma edgeUnion_cons {V : Type*} {G : SimpleGraph V}
    (Q : PathPiece G) (L : List (PathPiece G)) :
    edgeUnion (Q :: L) = Q.walk.toSubgraph.edgeSet ∪ edgeUnion L := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, Set.mem_union, exists_prop]
  constructor
  · rintro ⟨P, rfl | hPL, he⟩
    · exact Or.inl he
    · exact Or.inr ⟨P, hPL, he⟩
  · rintro (he | ⟨P, hPL, he⟩)
    · exact ⟨Q, Or.inl rfl, he⟩
    · exact ⟨P, Or.inr hPL, he⟩

private lemma not_mem_edgeSet_of_mem_v {V : Type*} {G : SimpleGraph V} {v : V}
    {L₀ : List (PathPiece G)} (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    {P : PathPiece G} (hP : P ∈ L₀) {e : Sym2 V} (hev : v ∈ e) :
    e ∉ P.walk.toSubgraph.edgeSet := by
  intro he
  have h1 : e ∈ edgeUnion L₀ := Set.mem_iUnion₂.mpr ⟨P, hP, he⟩
  rw [hu₀] at h1
  exact h1.2 hev

private lemma endCount_set_extendPiece1 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (i : Fin L.length) {w v : V}
    (hw : w = (L[i.val]).fst ∨ w = (L[i.val]).snd)
    (hwv : G.Adj w v) (hv : v ∉ (L[i.val]).walk.support) (z : V) :
    endCount (L.set i.val (extendPiece1 (L[i.val]) hw hwv hv)) z + (if z = w then 1 else 0) =
      endCount L z + (if z = v then 1 else 0) := by
  have hset := endCount_set L i (extendPiece1 (L[i.val]) hw hwv hv) z
  have hends := extendPiece1_ends (L[i.val]) hw hwv hv
  rw [hends.1, hends.2] at hset
  have hiff := mem_ends_iff_eq_or_otherEnd (L[i.val]) hw z
  simp only [hiff] at hset
  have hne1 : otherEnd (L[i.val]) w ≠ w := otherEnd_ne (L[i.val]) hw
  have hne2 : otherEnd (L[i.val]) w ≠ v := fun h => hv (h ▸ otherEnd_mem_support (L[i.val]) w)
  by_cases hz : z = otherEnd (L[i.val]) w
  · rw [hz] at hset ⊢; simp [hne1, hne2] at hset ⊢; omega
  · simp [hz] at hset ⊢; omega

private lemma endCount_set_extendPiece2 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (i : Fin L.length) {w v x : V}
    (hw : w = (L[i.val]).fst ∨ w = (L[i.val]).snd)
    (hwv : G.Adj w v) (hvx : G.Adj v x)
    (hv : v ∉ (L[i.val]).walk.support) (hx : x ∉ (L[i.val]).walk.support) (z : V) :
    endCount (L.set i.val (extendPiece2 (L[i.val]) hw hwv hvx hv hx)) z + (if z = w then 1 else 0) =
      endCount L z + (if z = x then 1 else 0) := by
  have hset := endCount_set L i (extendPiece2 (L[i.val]) hw hwv hvx hv hx) z
  have hends := extendPiece2_ends (L[i.val]) hw hwv hvx hv hx
  rw [hends.1, hends.2] at hset
  have hiff := mem_ends_iff_eq_or_otherEnd (L[i.val]) hw z
  simp only [hiff] at hset
  have hne1 : otherEnd (L[i.val]) w ≠ w := otherEnd_ne (L[i.val]) hw
  have hne2 : otherEnd (L[i.val]) w ≠ x := fun h => hx (h ▸ otherEnd_mem_support (L[i.val]) w)
  by_cases hz : z = otherEnd (L[i.val]) w
  · rw [hz] at hset ⊢; simp [hne1, hne2] at hset ⊢; omega
  · simp [hz] at hset ⊢; omega

/-- Helper: decomposing `G.edgeSet` into `G.edgeSet \ {e | v ∈ e}` plus the 6 edges incident to `v`. -/
private lemma edgeSet_eq_union_six_inc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w₁ w₂ w₃ w₄ w₅ w₆ : V}
    (hN : G.neighborFinset v = {w₁, w₂, w₃, w₄, w₅, w₆}) :
    G.edgeSet =
      {s(v, w₁), s(v, w₂), s(v, w₃), s(v, w₄), s(v, w₅), s(v, w₆)} ∪
      (G.edgeSet \ {e | v ∈ e}) := by
  have hadj : ∀ x ∈ ({w₁, w₂, w₃, w₄, w₅, w₆} : Finset V), G.Adj v x := fun x hx =>
    (mem_neighborFinset G v x).mp (hN ▸ hx)
  ext e
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff,
    Set.mem_ofPred_eq]
  constructor
  · intro he
    by_cases hv : v ∈ e
    · left
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · have hm : b ∈ G.neighborFinset v := (mem_neighborFinset G v b).mpr he
          rw [hN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · have hm : a ∈ G.neighborFinset v := (mem_neighborFinset G v a).mpr he.symm
          rw [hN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · exact Or.inr ⟨he, hv⟩
  · rintro ((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨he, _⟩)
    · exact hadj w₁ (by simp)
    · exact hadj w₂ (by simp)
    · exact hadj w₃ (by simp)
    · exact hadj w₄ (by simp)
    · exact hadj w₅ (by simp)
    · exact hadj w₆ (by simp)
    · exact he

/-- Helper: `s(v, a) = s(v, b) ↔ a = b`. -/
private lemma sym2_eq_self_iff {V : Type*} {v a b : V} : s(v, a) = s(v, b) ↔ a = b := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  · rintro rfl; exact Or.inl ⟨rfl, rfl⟩


/- ### Opaque List-Surgery Primitives (Zero `let`-Unfolding / Zero `whnf` Overhead) -/

private lemma cons_piece_step {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} (hpd : PairwiseEdgeDisj L) (Q : PathPiece G)
    (hdisj : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion L)) :
    PairwiseEdgeDisj (Q :: L) ∧
    edgeUnion (Q :: L) = Q.walk.toSubgraph.edgeSet ∪ edgeUnion L ∧
    ∀ z : V, endCount (Q :: L) z = endCount L z + (if z = Q.fst ∨ z = Q.snd then 1 else 0) := by
  refine ⟨?_, edgeUnion_cons Q L, fun z => by rw [endCount_cons]; omega⟩
  rw [PairwiseEdgeDisj, List.pairwise_cons]
  refine ⟨fun P hPL => Set.disjoint_left.mpr (fun e heQ heP =>
    Set.disjoint_left.mp hdisj heQ (Set.mem_iUnion₂.mpr ⟨P, hPL, heP⟩)), hpd⟩

private lemma set_extend1_step {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hpd : PairwiseEdgeDisj L)
    (i : Fin L.length) {w v : V}
    (hw : w = (L[i.val]).fst ∨ w = (L[i.val]).snd)
    (hwv : G.Adj w v) (hv : v ∉ (L[i.val]).walk.support)
    (hnot : s(v, w) ∉ edgeUnion L) :
    ∃ (L' : List (PathPiece G)) (hlen : L'.length = L.length),
      (∀ (j : ℕ) (hj : j < L.length), j ≠ i.val → L'[j]'(hlen ▸ hj) = L[j]) ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(v, w) (edgeUnion L) ∧
      ∀ z : V, endCount L' z + (if z = w then 1 else 0) =
        endCount L z + (if z = v then 1 else 0) := by
  let Q := extendPiece1 (L[i.val]) hw hwv hv
  have hQe : Q.walk.toSubgraph.edgeSet = insert s(v, w) (L[i.val]).walk.toSubgraph.edgeSet :=
    extendPiece1_edgeSet _ hw hwv hv
  refine ⟨L.set i.val Q, List.length_set, ?_, ?_, ?_, fun z => endCount_set_extendPiece1 L i hw hwv hv z⟩
  · intro j hj hji
    exact List.getElem_set_ne (Ne.symm hji) _
  · refine pairwiseEdgeDisj_set hpd i Q (fun j hji => ?_)
    rw [hQe, Set.disjoint_insert_left]
    refine ⟨fun hm => hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩), ?_⟩
    rcases lt_or_gt_of_ne (fun h => hji (Fin.ext h)) with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hpd j.val i.val j.isLt i.isLt hlt).symm
    · exact List.pairwise_iff_getElem.mp hpd i.val j.val i.isLt j.isLt hgt
  · rw [edgeUnion_set L i Q hpd, hQe]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff]
    constructor
    · rintro ((rfl | heP) | ⟨he, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨L[i.val], List.getElem_mem _, heP⟩)
      · exact Or.inr he
    · rintro (rfl | he)
      · exact Or.inl (Or.inl rfl)
      · by_cases hm : e ∈ (L[i.val]).walk.toSubgraph.edgeSet
        · exact Or.inl (Or.inr hm)
        · exact Or.inr ⟨he, hm⟩

private lemma set_extend2_step {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hpd : PairwiseEdgeDisj L)
    (i : Fin L.length) {w v x : V}
    (hw : w = (L[i.val]).fst ∨ w = (L[i.val]).snd)
    (hwv : G.Adj w v) (hvx : G.Adj v x)
    (hv : v ∉ (L[i.val]).walk.support) (hx : x ∉ (L[i.val]).walk.support)
    (hnot1 : s(v, w) ∉ edgeUnion L) (hnot2 : s(v, x) ∉ edgeUnion L) :
    ∃ (L' : List (PathPiece G)) (hlen : L'.length = L.length),
      (∀ (j : ℕ) (hj : j < L.length), j ≠ i.val → L'[j]'(hlen ▸ hj) = L[j]) ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(v, x) (insert s(v, w) (edgeUnion L)) ∧
      ∀ z : V, endCount L' z + (if z = w then 1 else 0) =
        endCount L z + (if z = x then 1 else 0) := by
  let Q := extendPiece2 (L[i.val]) hw hwv hvx hv hx
  have hQe : Q.walk.toSubgraph.edgeSet = insert s(v, x) (insert s(v, w) (L[i.val]).walk.toSubgraph.edgeSet) :=
    extendPiece2_edgeSet _ hw hwv hvx hv hx
  refine ⟨L.set i.val Q, List.length_set, ?_, ?_, ?_, fun z => endCount_set_extendPiece2 L i hw hwv hvx hv hx z⟩
  · intro j hj hji
    exact List.getElem_set_ne (Ne.symm hji) _
  · refine pairwiseEdgeDisj_set hpd i Q (fun j hji => ?_)
    rw [hQe, Set.disjoint_insert_left, Set.disjoint_insert_left]
    refine ⟨fun hm => hnot2 (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩),
      fun hm => hnot1 (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩), ?_⟩
    rcases lt_or_gt_of_ne (fun h => hji (Fin.ext h)) with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hpd j.val i.val j.isLt i.isLt hlt).symm
    · exact List.pairwise_iff_getElem.mp hpd i.val j.val i.isLt j.isLt hgt
  · rw [edgeUnion_set L i Q hpd, hQe]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff]
    constructor
    · rintro ((rfl | rfl | heP) | ⟨he, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨L[i.val], List.getElem_mem _, heP⟩))
      · exact Or.inr (Or.inr he)
    · rintro (rfl | rfl | he)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · by_cases hm : e ∈ (L[i.val]).walk.toSubgraph.edgeSet
        · exact Or.inl (Or.inr (Or.inr hm))
        · exact Or.inr ⟨he, hm⟩

/-- Replace `L[i]` (`u₁..x₁`) by two extended split halves `Q₁ = A ++ (u₁,v,qA)` and
`Q₂ = B ++ (x₁,v,qB)`! -/
private lemma set_split_step {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hpd : PairwiseEdgeDisj L)
    (i : Fin L.length) {v u₁ x₁ u₂ qA qB : V}
    (hP_ends : (L[i.val]).fst = u₁ ∧ (L[i.val]).snd = x₁)
    (hu₁_ne_x₁ : u₁ ≠ x₁) (hu₂_ne_u₁ : u₂ ≠ u₁) (hu₂_ne_x₁ : u₂ ≠ x₁)
    (hu₁_ne_qB : u₁ ≠ qB)
    (hx₁_ne_qA : x₁ ≠ qA) (hqA_ne_qB : qA ≠ qB)
    (hu₁v : G.Adj u₁ v) (hx₁v : G.Adj x₁ v) (hvqA : G.Adj v qA) (hvqB : G.Adj v qB)
    (hv_not : v ∉ (L[i.val]).walk.support)
    (hu₂_in : u₂ ∈ (L[i.val]).walk.support)
    (hqA_notA : qA ∉ (splitPathAtInternal (L[i.val]) hu₂_in
      (by rw [hP_ends.1]; exact hu₂_ne_u₁) (by rw [hP_ends.2]; exact hu₂_ne_x₁)).1.walk.support)
    (hqB_notB : qB ∉ (splitPathAtInternal (L[i.val]) hu₂_in
      (by rw [hP_ends.1]; exact hu₂_ne_u₁) (by rw [hP_ends.2]; exact hu₂_ne_x₁)).2.walk.support)
    (hnot_u1 : s(v, u₁) ∉ edgeUnion L) (hnot_x1 : s(v, x₁) ∉ edgeUnion L)
    (hnot_qA : s(v, qA) ∉ edgeUnion L) (hnot_qB : s(v, qB) ∉ edgeUnion L) :
    ∃ (L' : List (PathPiece G)) (hlen : L'.length = L.length + 1),
      (∀ (j : ℕ) (hj : j < L.length), j ≠ i.val → L'[j + 1]'(by omega) = L[j]) ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(v, qB) (insert s(v, x₁) (insert s(v, qA) (insert s(v, u₁) (edgeUnion L)))) ∧
      ∀ z : V, endCount L' z + (if z = u₁ ∨ z = x₁ then 1 else 0) =
        endCount L z + (if z = qA ∨ z = u₂ then 1 else 0) + (if z = qB ∨ z = u₂ then 1 else 0) := by
  have hu₂_ne1 : u₂ ≠ (L[i.val]).fst := by rw [hP_ends.1]; exact hu₂_ne_u₁
  have hu₂_ne2 : u₂ ≠ (L[i.val]).snd := by rw [hP_ends.2]; exact hu₂_ne_x₁
  have hsp := splitPathAtInternal_spec (L[i.val]) hu₂_in hu₂_ne1 hu₂_ne2
  let A := (splitPathAtInternal (L[i.val]) hu₂_in hu₂_ne1 hu₂_ne2).1
  let B := (splitPathAtInternal (L[i.val]) hu₂_in hu₂_ne1 hu₂_ne2).2
  have hvA : v ∉ A.walk.support := fun hm => hv_not (hsp.2.2.2.2.2.2.1 v hm)
  have hvB : v ∉ B.walk.support := fun hm => hv_not (hsp.2.2.2.2.2.2.2.1 v hm)
  have hu₁A : u₁ = A.fst ∨ u₁ = A.snd := Or.inl hP_ends.1.symm
  have hx₁B : x₁ = B.fst ∨ x₁ = B.snd := Or.inr hP_ends.2.symm
  let Q1 := extendPiece2 A hu₁A hu₁v hvqA hvA hqA_notA
  let Q2 := extendPiece2 B hx₁B hx₁v hvqB hvB hqB_notB
  have hQ1e : Q1.walk.toSubgraph.edgeSet = insert s(v, qA) (insert s(v, u₁) A.walk.toSubgraph.edgeSet) :=
    extendPiece2_edgeSet A hu₁A hu₁v hvqA hvA hqA_notA
  have hQ2e : Q2.walk.toSubgraph.edgeSet = insert s(v, qB) (insert s(v, x₁) B.walk.toSubgraph.edgeSet) :=
    extendPiece2_edgeSet B hx₁B hx₁v hvqB hvB hqB_notB
  have hA_sub : A.walk.toSubgraph.edgeSet ⊆ (L[i.val]).walk.toSubgraph.edgeSet := by
    rw [← hsp.2.2.2.2.2.1]; exact Set.subset_union_left
  have hB_sub : B.walk.toSubgraph.edgeSet ⊆ (L[i.val]).walk.toSubgraph.edgeSet := by
    rw [← hsp.2.2.2.2.2.1]; exact Set.subset_union_right
  have hL1_pd : PairwiseEdgeDisj (L.set i.val Q1) := by
    refine pairwiseEdgeDisj_set hpd i Q1 (fun j hji => ?_)
    rw [hQ1e, Set.disjoint_insert_left, Set.disjoint_insert_left]
    refine ⟨fun hm => hnot_qA (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩),
      fun hm => hnot_u1 (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩), ?_⟩
    have hd : Disjoint (L[i.val]).walk.toSubgraph.edgeSet (L[j.val]).walk.toSubgraph.edgeSet := by
      rcases lt_or_gt_of_ne (fun h => hji (Fin.ext h)) with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hpd j.val i.val j.isLt i.isLt hlt).symm
      · exact List.pairwise_iff_getElem.mp hpd i.val j.val i.isLt j.isLt hgt
    exact hd.mono_left hA_sub
  have hL1_union : edgeUnion (L.set i.val Q1) =
      insert s(v, qA) (insert s(v, u₁) (A.walk.toSubgraph.edgeSet ∪ (edgeUnion L \ (L[i.val]).walk.toSubgraph.edgeSet))) := by
    rw [edgeUnion_set L i Q1 hpd, hQ1e, Set.insert_union, Set.insert_union]
  have hQ2_disj : Disjoint Q2.walk.toSubgraph.edgeSet (edgeUnion (L.set i.val Q1)) := by
    rw [hQ2e, hL1_union, Set.disjoint_left]
    rintro e (rfl | rfl | heB) (heq | heq | heA | ⟨heL, hnotPi⟩)
    · exact hqA_ne_qB (sym2_eq_self_iff.mp heq).symm
    · exact hu₁_ne_qB (sym2_eq_self_iff.mp heq).symm
    · exact hnot_qB (Set.mem_iUnion₂.mpr ⟨L[i.val], List.getElem_mem _, hA_sub heA⟩)
    · exact hnot_qB heL
    · exact hx₁_ne_qA (sym2_eq_self_iff.mp heq)
    · exact hu₁_ne_x₁ (sym2_eq_self_iff.mp heq).symm
    · exact hnot_x1 (Set.mem_iUnion₂.mpr ⟨L[i.val], List.getElem_mem _, hA_sub heA⟩)
    · exact hnot_x1 heL
    · exact hnot_qA (heq ▸ Set.mem_iUnion₂.mpr ⟨L[i.val], List.getElem_mem _, hB_sub heB⟩)
    · exact hnot_u1 (heq ▸ Set.mem_iUnion₂.mpr ⟨L[i.val], List.getElem_mem _, hB_sub heB⟩)
    · exact Set.disjoint_left.mp hsp.2.2.2.2.1 heA heB
    · exact hnotPi (hB_sub heB)
  obtain ⟨hpd', hu', hec'⟩ := cons_piece_step hL1_pd Q2 hQ2_disj
  refine ⟨Q2 :: L.set i.val Q1, by simp, ?_, hpd', ?_, ?_⟩
  · intro j hj hji
    simp only [List.getElem_cons_succ]
    exact List.getElem_set_ne (Ne.symm hji) _
  · rw [hu', hQ2e, hL1_union]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff]
    constructor
    · rintro ((rfl | rfl | heB) | (rfl | rfl | heA | ⟨heL, _⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨L[i.val], List.getElem_mem _, hB_sub heB⟩))))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨L[i.val], List.getElem_mem _, hA_sub heA⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr heL)))
    · rintro (rfl | rfl | rfl | rfl | heL)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · by_cases hm : e ∈ (L[i.val]).walk.toSubgraph.edgeSet
        · rw [← hsp.2.2.2.2.2.1] at hm
          rcases hm with heA | heB
          · exact Or.inr (Or.inr (Or.inr (Or.inl heA)))
          · exact Or.inl (Or.inr (Or.inr heB))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨heL, hm⟩)))
  · intro z
    rw [hec' z]
    have hset := endCount_set L i Q1 z
    have hQ1_ends : Q1.fst = qA ∧ Q1.snd = u₂ := by
      have h := extendPiece2_ends A hu₁A hu₁v hvqA hvA hqA_notA
      refine ⟨h.1, h.2.trans ?_⟩
      simp [otherEnd, A, splitPathAtInternal, hP_ends.1]
    have hQ2_ends : Q2.fst = qB ∧ Q2.snd = u₂ := by
      have h := extendPiece2_ends B hx₁B hx₁v hvqB hvB hqB_notB
      refine ⟨h.1, h.2.trans ?_⟩
      simp [otherEnd, B, splitPathAtInternal, hP_ends.2]
    rw [hP_ends.1, hP_ends.2, hQ1_ends.1, hQ1_ends.2] at hset
    rw [hQ2_ends.1, hQ2_ends.2]
    omega

/-- Lift 1 (`r = 0`): add three 2-edge paths through `v` pairing the 6 neighbors. -/
private lemma lift_r0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w₁ w₂ w₃ w₄ w₅ w₆ : V}
    (hN : G.neighborFinset v = {w₁, w₂, w₃, w₄, w₅, w₆})
    (hnd : ([w₁, w₂, w₃, w₄, w₅, w₆] : List V).Nodup)
    {L₀ : List (PathPiece G)}
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e}) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      ∀ z : V, endCount L z =
        endCount L₀ z + (if z ∈ ({w₁, w₂, w₃, w₄, w₅, w₆} : Finset V) then 1 else 0) := by
  have hadj : ∀ x ∈ ({w₁, w₂, w₃, w₄, w₅, w₆} : Finset V), G.Adj v x := fun x hx =>
    (mem_neighborFinset G v x).mp (hN ▸ hx)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := hnd
  let Q1 := twoEdgePiece (hadj w₁ (by simp)).symm (hadj w₂ (by simp)) h12
  let Q2 := twoEdgePiece (hadj w₃ (by simp)).symm (hadj w₄ (by simp)) h34
  let Q3 := twoEdgePiece (hadj w₅ (by simp)).symm (hadj w₆ (by simp)) h56
  have hQ1e : Q1.walk.toSubgraph.edgeSet = {s(v, w₁), s(v, w₂)} := by
    simpa [Q1, Sym2.eq_swap] using twoEdgePiece_edgeSet (hadj w₁ (by simp)).symm (hadj w₂ (by simp)) h12
  have hQ2e : Q2.walk.toSubgraph.edgeSet = {s(v, w₃), s(v, w₄)} := by
    simpa [Q2, Sym2.eq_swap] using twoEdgePiece_edgeSet (hadj w₃ (by simp)).symm (hadj w₄ (by simp)) h34
  have hQ3e : Q3.walk.toSubgraph.edgeSet = {s(v, w₅), s(v, w₆)} := by
    simpa [Q3, Sym2.eq_swap] using twoEdgePiece_edgeSet (hadj w₅ (by simp)).symm (hadj w₆ (by simp)) h56
  obtain ⟨hpd1, hu1, hec1⟩ := cons_piece_step hpd₀ Q3 (by
    rw [hQ3e, hu₀, Set.disjoint_left]; rintro e (rfl | rfl) ⟨_, hnv⟩ <;> exact hnv (by simp))
  obtain ⟨hpd2, hu2, hec2⟩ := cons_piece_step hpd1 Q2 (by
    rw [hQ2e, hu1, hQ3e, hu₀, Set.disjoint_left]
    rintro e (rfl | rfl) ((heq | heq) | ⟨_, hnv⟩)
    · exact h35 (sym2_eq_self_iff.mp heq)
    · exact h36 (sym2_eq_self_iff.mp heq)
    · exact hnv (by simp)
    · exact h45 (sym2_eq_self_iff.mp heq)
    · exact h46 (sym2_eq_self_iff.mp heq)
    · exact hnv (by simp))
  obtain ⟨hpd3, hu3, hec3⟩ := cons_piece_step hpd2 Q1 (by
    rw [hQ1e, hu2, hu1, hQ2e, hQ3e, hu₀, Set.disjoint_left]
    rintro e (rfl | rfl) ((heq | heq) | ((heq | heq) | ⟨_, hnv⟩))
    · exact h13 (sym2_eq_self_iff.mp heq)
    · exact h14 (sym2_eq_self_iff.mp heq)
    · exact h15 (sym2_eq_self_iff.mp heq)
    · exact h16 (sym2_eq_self_iff.mp heq)
    · exact hnv (by simp)
    · exact h23 (sym2_eq_self_iff.mp heq)
    · exact h24 (sym2_eq_self_iff.mp heq)
    · exact h25 (sym2_eq_self_iff.mp heq)
    · exact h26 (sym2_eq_self_iff.mp heq)
    · exact hnv (by simp))
  refine ⟨Q1 :: Q2 :: Q3 :: L₀, ⟨hpd3, ?_⟩, fun z => ?_⟩
  · rw [edgeSet_eq_union_six_inc hN, ← hu₀, hu3, hu2, hu1, hQ1e, hQ2e, hQ3e]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · rw [hec3 z, hec2 z, hec1 z]
    change endCount L₀ z + (if z = w₅ ∨ z = w₆ then 1 else 0) + (if z = w₃ ∨ z = w₄ then 1 else 0) +
      (if z = w₁ ∨ z = w₂ then 1 else 0) =
      endCount L₀ z + (if z ∈ ({w₁, w₂, w₃, w₄, w₅, w₆} : Finset V) then 1 else 0)
    by_cases h1 : z = w₁
    · subst h1; simp [h12, h13, h14, h15, h16]
    by_cases h2 : z = w₂
    · subst h2; simp [Ne.symm h12, h23, h24, h25, h26]
    by_cases h3 : z = w₃
    · subst h3; simp [Ne.symm h13, Ne.symm h23, h34, h35, h36]
    by_cases h4 : z = w₄
    · subst h4; simp [Ne.symm h14, Ne.symm h24, Ne.symm h34, h45, h46]
    by_cases h5 : z = w₅
    · subst h5; simp [Ne.symm h15, Ne.symm h25, Ne.symm h35, Ne.symm h45, h56]
    by_cases h6 : z = w₆
    · subst h6; simp [Ne.symm h16, Ne.symm h26, Ne.symm h36, Ne.symm h46, Ne.symm h56]
    simp [h1, h2, h3, h4, h5, h6]

/-- Lift 2 (`r ∈ {1, 2}`): extend 1 path at `w₁` to `v`, add two 2-edge paths and one 1-edge path. -/
private lemma lift_r12 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w₁ w₂ w₃ w₄ w₅ w₆ : V}
    (hN : G.neighborFinset v = {w₁, w₂, w₃, w₄, w₅, w₆})
    (hnd : ([w₁, w₂, w₃, w₄, w₅, w₆] : List V).Nodup)
    {L₀ : List (PathPiece G)}
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv₀ : ∀ P ∈ L₀, v ∉ P.walk.support)
    (i₁ : Fin L₀.length) (hw₁ : w₁ = (L₀[i₁.val]).fst ∨ w₁ = (L₀[i₁.val]).snd) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      ∀ z : V, endCount L z + (if z = w₁ then 1 else 0) =
        endCount L₀ z + (if z ∈ ({w₂, w₃, w₄, w₅, w₆} : Finset V) then 1 else 0) +
          (if z = v then 2 else 0) := by
  have hadj : ∀ x ∈ ({w₁, w₂, w₃, w₄, w₅, w₆} : Finset V), G.Adj v x := fun x hx =>
    (mem_neighborFinset G v x).mp (hN ▸ hx)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := hnd
  have hv₁ : v ∉ (L₀[i₁.val]).walk.support := hv₀ _ (List.getElem_mem i₁.isLt)
  obtain ⟨L₁, _, _, hpd₁, hu₁, hec₁⟩ := set_extend1_step L₀ hpd₀ i₁ hw₁ (hadj w₁ (by simp)).symm hv₁
    (by rw [hu₀]; simp)
  let Q1 := twoEdgePiece (hadj w₂ (by simp)).symm (hadj w₃ (by simp)) h23
  let Q2 := twoEdgePiece (hadj w₄ (by simp)).symm (hadj w₅ (by simp)) h45
  let Q3 := singleEdgePiece (hadj w₆ (by simp))
  have hQ1e : Q1.walk.toSubgraph.edgeSet = {s(v, w₂), s(v, w₃)} := by
    simpa [Q1, Sym2.eq_swap] using twoEdgePiece_edgeSet (hadj w₂ (by simp)).symm (hadj w₃ (by simp)) h23
  have hQ2e : Q2.walk.toSubgraph.edgeSet = {s(v, w₄), s(v, w₅)} := by
    simpa [Q2, Sym2.eq_swap] using twoEdgePiece_edgeSet (hadj w₄ (by simp)).symm (hadj w₅ (by simp)) h45
  have hQ3e : Q3.walk.toSubgraph.edgeSet = {s(v, w₆)} := singleEdgePiece_edgeSet (hadj w₆ (by simp))
  obtain ⟨hpd2, hu2, hec2⟩ := cons_piece_step hpd₁ Q3 (by
    rw [hQ3e, hu₁, hu₀, Set.disjoint_left]
    rintro e rfl (heq | ⟨_, hnv⟩)
    · exact h16 (sym2_eq_self_iff.mp heq).symm
    · exact hnv (by simp))
  obtain ⟨hpd3, hu3, hec3⟩ := cons_piece_step hpd2 Q2 (by
    rw [hQ2e, hu2, hQ3e, hu₁, hu₀, Set.disjoint_left]
    rintro e (rfl | rfl) (heq | (heq | ⟨_, hnv⟩))
    · exact h46 (sym2_eq_self_iff.mp heq)
    · exact h14 (sym2_eq_self_iff.mp heq).symm
    · exact hnv (by simp)
    · exact h56 (sym2_eq_self_iff.mp heq)
    · exact h15 (sym2_eq_self_iff.mp heq).symm
    · exact hnv (by simp))
  obtain ⟨hpd4, hu4, hec4⟩ := cons_piece_step hpd3 Q1 (by
    rw [hQ1e, hu3, hu2, hQ2e, hQ3e, hu₁, hu₀, Set.disjoint_left]
    rintro e (rfl | rfl) ((heq | heq) | (heq | (heq | ⟨_, hnv⟩)))
    · exact h24 (sym2_eq_self_iff.mp heq)
    · exact h25 (sym2_eq_self_iff.mp heq)
    · exact h26 (sym2_eq_self_iff.mp heq)
    · exact h12 (sym2_eq_self_iff.mp heq).symm
    · exact hnv (by simp)
    · exact h34 (sym2_eq_self_iff.mp heq)
    · exact h35 (sym2_eq_self_iff.mp heq)
    · exact h36 (sym2_eq_self_iff.mp heq)
    · exact h13 (sym2_eq_self_iff.mp heq).symm
    · exact hnv (by simp))
  refine ⟨Q1 :: Q2 :: Q3 :: L₁, ⟨hpd4, ?_⟩, fun z => ?_⟩
  · rw [edgeSet_eq_union_six_inc hN, ← hu₀, hu4, hu3, hu2, hu₁, hQ1e, hQ2e, hQ3e]
    simp only [Set.insert_union, Set.singleton_union]
    ext e; simp only [Set.mem_insert_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | h) <;>
        first | simp only [true_or, or_true] | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | h) <;>
        first | simp only [true_or, or_true] | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · rw [hec4 z, hec3 z, hec2 z]
    have hL1 := hec₁ z
    have hv1 : v ≠ w₁ := (hadj w₁ (by simp)).ne
    have hv2 : v ≠ w₂ := (hadj w₂ (by simp)).ne
    have hv3 : v ≠ w₃ := (hadj w₃ (by simp)).ne
    have hv4 : v ≠ w₄ := (hadj w₄ (by simp)).ne
    have hv5 : v ≠ w₅ := (hadj w₅ (by simp)).ne
    have hv6 : v ≠ w₆ := (hadj w₆ (by simp)).ne
    change endCount L₁ z + (if z = v ∨ z = w₆ then 1 else 0) + (if z = w₄ ∨ z = w₅ then 1 else 0) +
      (if z = w₂ ∨ z = w₃ then 1 else 0) + (if z = w₁ then 1 else 0) =
      endCount L₀ z + (if z ∈ ({w₂, w₃, w₄, w₅, w₆} : Finset V) then 1 else 0) + (if z = v then 2 else 0)
    by_cases hzv : z = v
    · subst hzv; simp [hv1, hv2, hv3, hv4, hv5, hv6] at hL1 ⊢; omega
    by_cases hz1 : z = w₁
    · subst hz1; simp [Ne.symm hv1, h12, h13, h14, h15, h16] at hL1 ⊢; omega
    by_cases hz2 : z = w₂
    · subst hz2; simp [Ne.symm hv2, Ne.symm h12, h23, h24, h25, h26] at hL1 ⊢; omega
    by_cases hz3 : z = w₃
    · subst hz3; simp [Ne.symm hv3, Ne.symm h13, Ne.symm h23, h34, h35, h36] at hL1 ⊢; omega
    by_cases hz4 : z = w₄
    · subst hz4; simp [Ne.symm hv4, Ne.symm h14, Ne.symm h24, Ne.symm h34, h45, h46] at hL1 ⊢; omega
    by_cases hz5 : z = w₅
    · subst hz5; simp [Ne.symm hv5, Ne.symm h15, Ne.symm h25, Ne.symm h35, Ne.symm h45, h56] at hL1 ⊢; omega
    by_cases hz6 : z = w₆
    · subst hz6; simp [Ne.symm hv6, Ne.symm h16, Ne.symm h26, Ne.symm h36, Ne.symm h46, Ne.symm h56] at hL1 ⊢; omega
    simp [hzv, hz1, hz2, hz3, hz4, hz5, hz6] at hL1 ⊢; omega

/-- Lift 3 (`r ∈ {3, 4}`): extend 2 distinct paths at `w₁, w₂` to `v`, add two 2-edge paths. -/
private lemma lift_r34 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w₁ w₂ w₃ w₄ w₅ w₆ : V}
    (hN : G.neighborFinset v = {w₁, w₂, w₃, w₄, w₅, w₆})
    (hnd : ([w₁, w₂, w₃, w₄, w₅, w₆] : List V).Nodup)
    {L₀ : List (PathPiece G)}
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv₀ : ∀ P ∈ L₀, v ∉ P.walk.support)
    (i₁ i₂ : Fin L₀.length) (hi12 : i₁ ≠ i₂)
    (hw₁ : w₁ = (L₀[i₁.val]).fst ∨ w₁ = (L₀[i₁.val]).snd)
    (hw₂ : w₂ = (L₀[i₂.val]).fst ∨ w₂ = (L₀[i₂.val]).snd) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      ∀ z : V, endCount L z + (if z ∈ ({w₁, w₂} : Finset V) then 1 else 0) =
        endCount L₀ z + (if z ∈ ({w₃, w₄, w₅, w₆} : Finset V) then 1 else 0) +
          (if z = v then 2 else 0) := by
  have hadj : ∀ x ∈ ({w₁, w₂, w₃, w₄, w₅, w₆} : Finset V), G.Adj v x := fun x hx =>
    (mem_neighborFinset G v x).mp (hN ▸ hx)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := hnd
  obtain ⟨L₁, hlen₁, hget₁, hpd₁, hu₁, hec₁⟩ :=
    set_extend1_step L₀ hpd₀ i₁ hw₁ (hadj w₁ (by simp)).symm (hv₀ _ (List.getElem_mem i₁.isLt))
      (by rw [hu₀]; simp)
  have h12_val : i₂.val ≠ i₁.val := fun h => hi12 (Fin.ext h.symm)
  have hL1_i2 : L₁[i₂.val]'(by omega) = L₀[i₂.val] := hget₁ i₂.val i₂.isLt h12_val
  obtain ⟨L₂, _, _, hpd₂, hu₂, hec₂⟩ :=
    set_extend1_step L₁ hpd₁ ⟨i₂.val, by omega⟩ (by rwa [hL1_i2]) (hadj w₂ (by simp)).symm
      (by rw [hL1_i2]; exact hv₀ _ (List.getElem_mem i₂.isLt))
      (by
        rw [hu₁, hu₀]; rintro (heq | ⟨_, hnv⟩)
        · exact h12 (sym2_eq_self_iff.mp heq).symm
        · exact hnv (by simp))
  let Q1 := twoEdgePiece (hadj w₃ (by simp)).symm (hadj w₄ (by simp)) h34
  let Q2 := twoEdgePiece (hadj w₅ (by simp)).symm (hadj w₆ (by simp)) h56
  have hQ1e : Q1.walk.toSubgraph.edgeSet = {s(v, w₃), s(v, w₄)} := by
    simpa [Q1, Sym2.eq_swap] using twoEdgePiece_edgeSet (hadj w₃ (by simp)).symm (hadj w₄ (by simp)) h34
  have hQ2e : Q2.walk.toSubgraph.edgeSet = {s(v, w₅), s(v, w₆)} := by
    simpa [Q2, Sym2.eq_swap] using twoEdgePiece_edgeSet (hadj w₅ (by simp)).symm (hadj w₆ (by simp)) h56
  obtain ⟨hpd3, hu3, hec3⟩ := cons_piece_step hpd₂ Q2 (by
    rw [hQ2e, hu₂, hu₁, hu₀, Set.disjoint_left]
    rintro e (rfl | rfl) (heq | heq | ⟨_, hnv⟩)
    · exact h25 (sym2_eq_self_iff.mp heq).symm
    · exact h15 (sym2_eq_self_iff.mp heq).symm
    · exact hnv (by simp)
    · exact h26 (sym2_eq_self_iff.mp heq).symm
    · exact h16 (sym2_eq_self_iff.mp heq).symm
    · exact hnv (by simp))
  obtain ⟨hpd4, hu4, hec4⟩ := cons_piece_step hpd3 Q1 (by
    rw [hQ1e, hu3, hQ2e, hu₂, hu₁, hu₀, Set.disjoint_left]
    rintro e (rfl | rfl) ((heq | heq) | (heq | heq | ⟨_, hnv⟩))
    · exact h35 (sym2_eq_self_iff.mp heq)
    · exact h36 (sym2_eq_self_iff.mp heq)
    · exact h23 (sym2_eq_self_iff.mp heq).symm
    · exact h13 (sym2_eq_self_iff.mp heq).symm
    · exact hnv (by simp)
    · exact h45 (sym2_eq_self_iff.mp heq)
    · exact h46 (sym2_eq_self_iff.mp heq)
    · exact h24 (sym2_eq_self_iff.mp heq).symm
    · exact h14 (sym2_eq_self_iff.mp heq).symm
    · exact hnv (by simp))
  refine ⟨Q1 :: Q2 :: L₂, ⟨hpd4, ?_⟩, fun z => ?_⟩
  · rw [edgeSet_eq_union_six_inc hN, ← hu₀, hu4, hu3, hu₂, hu₁, hQ1e, hQ2e]
    simp only [Set.insert_union, Set.singleton_union]
    ext e; simp only [Set.mem_insert_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | h) <;>
        first | simp only [true_or, or_true] | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | h) <;>
        first | simp only [true_or, or_true] | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · rw [hec4 z, hec3 z]
    have hL1 := hec₁ z; have hL2 := hec₂ z
    have hv1 : v ≠ w₁ := (hadj w₁ (by simp)).ne
    have hv2 : v ≠ w₂ := (hadj w₂ (by simp)).ne
    have hv3 : v ≠ w₃ := (hadj w₃ (by simp)).ne
    have hv4 : v ≠ w₄ := (hadj w₄ (by simp)).ne
    have hv5 : v ≠ w₅ := (hadj w₅ (by simp)).ne
    have hv6 : v ≠ w₆ := (hadj w₆ (by simp)).ne
    change endCount L₂ z + (if z = w₅ ∨ z = w₆ then 1 else 0) + (if z = w₃ ∨ z = w₄ then 1 else 0) +
      (if z ∈ ({w₁, w₂} : Finset V) then 1 else 0) =
      endCount L₀ z + (if z ∈ ({w₃, w₄, w₅, w₆} : Finset V) then 1 else 0) + (if z = v then 2 else 0)
    by_cases hzv : z = v
    · subst hzv; simp [hv1, hv2, hv3, hv4, hv5, hv6] at hL1 hL2 ⊢; omega
    by_cases hz1 : z = w₁
    · subst hz1; simp [Ne.symm hv1, h12, h13, h14, h15, h16] at hL1 hL2 ⊢; omega
    by_cases hz2 : z = w₂
    · subst hz2; simp [Ne.symm hv2, Ne.symm h12, h23, h24, h25, h26] at hL1 hL2 ⊢; omega
    by_cases hz3 : z = w₃
    · subst hz3; simp [Ne.symm hv3, Ne.symm h13, Ne.symm h23, h34, h35, h36] at hL1 hL2 ⊢; omega
    by_cases hz4 : z = w₄
    · subst hz4; simp [Ne.symm hv4, Ne.symm h14, Ne.symm h24, Ne.symm h34, h45, h46] at hL1 hL2 ⊢; omega
    by_cases hz5 : z = w₅
    · subst hz5; simp [Ne.symm hv5, Ne.symm h15, Ne.symm h25, Ne.symm h35, Ne.symm h45, h56] at hL1 hL2 ⊢; omega
    by_cases hz6 : z = w₆
    · subst hz6; simp [Ne.symm hv6, Ne.symm h16, Ne.symm h26, Ne.symm h36, Ne.symm h46, Ne.symm h56] at hL1 hL2 ⊢; omega
    simp [hzv, hz1, hz2, hz3, hz4, hz5, hz6] at hL1 hL2 ⊢; omega

/-- Lift 4 (`K ≥ 4` and `K3-1`): extend `P₁` by `(u₁, v, x₁)` (given `x₁ ∉ V(P₁)`),
`P₂` by `(u₂, v)`, `P₃` by `(u₃, v)`, and add the 2-edge path `(y₁ - v - y₂)`. -/
private lemma lift_three_one_cont {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u₁ u₂ u₃ x₁ y₁ y₂ : V}
    (hN : G.neighborFinset v = {u₁, u₂, u₃, x₁, y₁, y₂})
    (hnd : ([u₁, u₂, u₃, x₁, y₁, y₂] : List V).Nodup)
    {L₀ : List (PathPiece G)}
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv₀ : ∀ P ∈ L₀, v ∉ P.walk.support)
    (i₁ i₂ i₃ : Fin L₀.length) (hi12 : i₁ ≠ i₂) (hi13 : i₁ ≠ i₃) (hi23 : i₂ ≠ i₃)
    (hu₁ : u₁ = (L₀[i₁.val]).fst ∨ u₁ = (L₀[i₁.val]).snd)
    (hu₂ : u₂ = (L₀[i₂.val]).fst ∨ u₂ = (L₀[i₂.val]).snd)
    (hu₃ : u₃ = (L₀[i₃.val]).fst ∨ u₃ = (L₀[i₃.val]).snd)
    (hx₁_avoid : x₁ ∉ (L₀[i₁.val]).walk.support) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      ∀ z : V, endCount L z + (if z ∈ ({u₁, u₂, u₃} : Finset V) then 1 else 0) =
        endCount L₀ z + (if z ∈ ({x₁, y₁, y₂} : Finset V) then 1 else 0) +
          (if z = v then 2 else 0) := by
  have hadj : ∀ x ∈ ({u₁, u₂, u₃, x₁, y₁, y₂} : Finset V), G.Adj v x := fun x hx =>
    (mem_neighborFinset G v x).mp (hN ▸ hx)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := hnd
  obtain ⟨L₁, hlen₁, hget₁, hpd₁, hu₁', hec₁⟩ :=
    set_extend2_step L₀ hpd₀ i₁ hu₁ (hadj u₁ (by simp)).symm (hadj x₁ (by simp))
      (hv₀ _ (List.getElem_mem i₁.isLt)) hx₁_avoid (by rw [hu₀]; simp) (by rw [hu₀]; simp)
  have h21_val : i₂.val ≠ i₁.val := fun h => hi12 (Fin.ext h.symm)
  have h31_val : i₃.val ≠ i₁.val := fun h => hi13 (Fin.ext h.symm)
  have h32_val : i₃.val ≠ i₂.val := fun h => hi23 (Fin.ext h.symm)
  have hL1_i2 : L₁[i₂.val]'(by omega) = L₀[i₂.val] := hget₁ i₂.val i₂.isLt h21_val
  have hL1_i3 : L₁[i₃.val]'(by omega) = L₀[i₃.val] := hget₁ i₃.val i₃.isLt h31_val
  obtain ⟨L₂, hlen₂, hget₂, hpd₂, hu₂', hec₂⟩ :=
    set_extend1_step L₁ hpd₁ ⟨i₂.val, by omega⟩ (by rwa [hL1_i2]) (hadj u₂ (by simp)).symm
      (by rw [hL1_i2]; exact hv₀ _ (List.getElem_mem i₂.isLt))
      (by
        rw [hu₁', hu₀]; rintro (heq | heq | ⟨_, hnv⟩)
        · exact h24 (sym2_eq_self_iff.mp heq)
        · exact h12 (sym2_eq_self_iff.mp heq).symm
        · exact hnv (by simp))
  have hL2_i3 : L₂[i₃.val]'(by omega) = L₀[i₃.val] := (hget₂ i₃.val (by omega) h32_val).trans hL1_i3
  obtain ⟨L₃, _, _, hpd₃, hu₃', hec₃⟩ :=
    set_extend1_step L₂ hpd₂ ⟨i₃.val, by omega⟩ (by rwa [hL2_i3]) (hadj u₃ (by simp)).symm
      (by rw [hL2_i3]; exact hv₀ _ (List.getElem_mem i₃.isLt))
      (by
        rw [hu₂', hu₁', hu₀]; rintro (heq | heq | heq | ⟨_, hnv⟩)
        · exact h23 (sym2_eq_self_iff.mp heq).symm
        · exact h34 (sym2_eq_self_iff.mp heq)
        · exact h13 (sym2_eq_self_iff.mp heq).symm
        · exact hnv (by simp))
  let Q := twoEdgePiece (hadj y₁ (by simp)).symm (hadj y₂ (by simp)) h56
  have hQe : Q.walk.toSubgraph.edgeSet = {s(v, y₁), s(v, y₂)} := by
    simpa [Q, Sym2.eq_swap] using twoEdgePiece_edgeSet (hadj y₁ (by simp)).symm (hadj y₂ (by simp)) h56
  obtain ⟨hpd4, hu4, hec4⟩ := cons_piece_step hpd₃ Q (by
    rw [hQe, hu₃', hu₂', hu₁', hu₀, Set.disjoint_left]
    rintro e (rfl | rfl) (heq | heq | heq | heq | ⟨_, hnv⟩)
    · exact h35 (sym2_eq_self_iff.mp heq).symm
    · exact h25 (sym2_eq_self_iff.mp heq).symm
    · exact h45 (sym2_eq_self_iff.mp heq).symm
    · exact h15 (sym2_eq_self_iff.mp heq).symm
    · exact hnv (by simp)
    · exact h36 (sym2_eq_self_iff.mp heq).symm
    · exact h26 (sym2_eq_self_iff.mp heq).symm
    · exact h46 (sym2_eq_self_iff.mp heq).symm
    · exact h16 (sym2_eq_self_iff.mp heq).symm
    · exact hnv (by simp))
  refine ⟨Q :: L₃, ⟨hpd4, ?_⟩, fun z => ?_⟩
  · rw [edgeSet_eq_union_six_inc hN, ← hu₀, hu4, hu₃', hu₂', hu₁', hQe]
    simp only [Set.insert_union, Set.singleton_union]
    ext e; simp only [Set.mem_insert_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | h) <;>
        first | simp only [true_or, or_true] | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | h) <;>
        first | simp only [true_or, or_true] | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · rw [hec4 z]
    have hL1 := hec₁ z; have hL2 := hec₂ z; have hL3 := hec₃ z
    have hv1 : v ≠ u₁ := (hadj u₁ (by simp)).ne
    have hv2 : v ≠ u₂ := (hadj u₂ (by simp)).ne
    have hv3 : v ≠ u₃ := (hadj u₃ (by simp)).ne
    have hv4 : v ≠ x₁ := (hadj x₁ (by simp)).ne
    have hv5 : v ≠ y₁ := (hadj y₁ (by simp)).ne
    have hv6 : v ≠ y₂ := (hadj y₂ (by simp)).ne
    change endCount L₃ z + (if z = y₁ ∨ z = y₂ then 1 else 0) +
      (if z ∈ ({u₁, u₂, u₃} : Finset V) then 1 else 0) =
      endCount L₀ z + (if z ∈ ({x₁, y₁, y₂} : Finset V) then 1 else 0) + (if z = v then 2 else 0)
    by_cases hzv : z = v
    · subst hzv; simp [hv1, hv2, hv3, hv4, hv5, hv6] at hL1 hL2 hL3 ⊢; omega
    by_cases hz1 : z = u₁
    · subst hz1; simp [Ne.symm hv1, h12, h13, h14, h15, h16] at hL1 hL2 hL3 ⊢; omega
    by_cases hz2 : z = u₂
    · subst hz2; simp [Ne.symm hv2, Ne.symm h12, h23, h24, h25, h26] at hL1 hL2 hL3 ⊢; omega
    by_cases hz3 : z = u₃
    · subst hz3; simp [Ne.symm hv3, Ne.symm h13, Ne.symm h23, h34, h35, h36] at hL1 hL2 hL3 ⊢; omega
    by_cases hz4 : z = x₁
    · subst hz4; simp [Ne.symm hv4, Ne.symm h14, Ne.symm h24, Ne.symm h34, h45, h46] at hL1 hL2 hL3 ⊢; omega
    by_cases hz5 : z = y₁
    · subst hz5; simp [Ne.symm hv5, Ne.symm h15, Ne.symm h25, Ne.symm h35, Ne.symm h45, h56] at hL1 hL2 hL3 ⊢; omega
    by_cases hz6 : z = y₂
    · subst hz6; simp [Ne.symm hv6, Ne.symm h16, Ne.symm h26, Ne.symm h36, Ne.symm h46, Ne.symm h56] at hL1 hL2 hL3 ⊢; omega
    simp [hzv, hz1, hz2, hz3, hz4, hz5, hz6] at hL1 hL2 hL3 ⊢; omega

/-- Lift 5 (Unified `K = 3` split lift for ALL of Cases K3-2, K3-3A, K3-3B!):
Split `P₁` (`u₁..x₁`) at internal vertex `u₂` into `(A, B)`, extend `A` through `v` to `qA`
(`qA ∉ V(A)`), `B` through `v` to `qB` (`qB ∉ V(B)`), `P₂` (`u₂..x₂`) at `u₂` to `v`,
and `P₃` (`q_rem..p_other`) at `q_rem` to `v`, where `{qA, qB} = {x₂, p_other}`! -/
private lemma lift_k3_split {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u₁ x₁ u₂ x₂ p_other q_rem qA qB : V}
    (hN : G.neighborFinset v = {u₁, x₁, u₂, x₂, p_other, q_rem})
    (hnd : ([u₁, x₁, u₂, x₂, p_other, q_rem] : List V).Nodup)
    (hqAB : (qA = x₂ ∧ qB = p_other) ∨ (qA = p_other ∧ qB = x₂))
    {L₀ : List (PathPiece G)}
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv₀ : ∀ P ∈ L₀, v ∉ P.walk.support)
    (i₁ i₂ i₃ : Fin L₀.length) (hi12 : i₁ ≠ i₂) (hi13 : i₁ ≠ i₃) (hi23 : i₂ ≠ i₃)
    (hP₁_ends : (L₀[i₁.val]).fst = u₁ ∧ (L₀[i₁.val]).snd = x₁)
    (hP₂_ends : u₂ = (L₀[i₂.val]).fst ∨ u₂ = (L₀[i₂.val]).snd)
    (hP₃_ends : q_rem = (L₀[i₃.val]).fst ∨ q_rem = (L₀[i₃.val]).snd)
    (hu₂_in : u₂ ∈ (L₀[i₁.val]).walk.support)
    (hqA_notA : qA ∉ (splitPathAtInternal (L₀[i₁.val]) hu₂_in
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        rw [hP₁_ends.1]; exact Ne.symm hnd.1.2.1)
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        rw [hP₁_ends.2]; exact Ne.symm hnd.2.1.1)).1.walk.support)
    (hqB_notB : qB ∉ (splitPathAtInternal (L₀[i₁.val]) hu₂_in
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        rw [hP₁_ends.1]; exact Ne.symm hnd.1.2.1)
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        rw [hP₁_ends.2]; exact Ne.symm hnd.2.1.1)).2.walk.support) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      ∀ z : V, endCount L z + (if z ∈ ({u₁, x₁, q_rem} : Finset V) then 1 else 0) =
        endCount L₀ z + (if z ∈ ({u₂, x₂, p_other} : Finset V) then 1 else 0) +
          (if z = v then 2 else 0) := by
  have hadj : ∀ x ∈ ({u₁, x₁, u₂, x₂, p_other, q_rem} : Finset V), G.Adj v x := fun x hx =>
    (mem_neighborFinset G v x).mp (hN ▸ hx)
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd'
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := hnd'
  have hqA_mem : qA ∈ ({u₁, x₁, u₂, x₂, p_other, q_rem} : Finset V) := by
    rcases hqAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hqB_mem : qB ∈ ({u₁, x₁, u₂, x₂, p_other, q_rem} : Finset V) := by
    rcases hqAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hqA_ne_qB : qA ≠ qB := by rcases hqAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h45; exact Ne.symm h45
  have h1_qB : u₁ ≠ qB := by rcases hqAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h15; exact h14
  have h2_qA : x₁ ≠ qA := by rcases hqAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h24; exact h25
  have h3_qA : u₂ ≠ qA := by rcases hqAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h34; exact h35
  have h3_qB : u₂ ≠ qB := by rcases hqAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h35; exact h34
  have hqA_6 : qA ≠ q_rem := by rcases hqAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h46; exact h56
  have hqB_6 : qB ≠ q_rem := by rcases hqAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h56; exact h46
  obtain ⟨L₁, hlen₁, hget₁, hpd₁, hu₁, hec₁⟩ :=
    set_split_step L₀ hpd₀ i₁ hP₁_ends h12 (Ne.symm h13) (Ne.symm h23) h1_qB h2_qA hqA_ne_qB
      (hadj u₁ (by simp)).symm (hadj x₁ (by simp)).symm (hadj qA hqA_mem) (hadj qB hqB_mem)
      (hv₀ _ (List.getElem_mem i₁.isLt)) hu₂_in hqA_notA hqB_notB
      (by rw [hu₀]; simp) (by rw [hu₀]; simp) (by rw [hu₀]; simp) (by rw [hu₀]; simp)
  have h21_val : i₂.val ≠ i₁.val := fun h => hi12 (Fin.ext h.symm)
  have h31_val : i₃.val ≠ i₁.val := fun h => hi13 (Fin.ext h.symm)
  have h32_val : i₃.val ≠ i₂.val := fun h => hi23 (Fin.ext h.symm)
  have hL1_i2 : L₁[i₂.val + 1]'(by omega) = L₀[i₂.val] := hget₁ i₂.val i₂.isLt h21_val
  have hL1_i3 : L₁[i₃.val + 1]'(by omega) = L₀[i₃.val] := hget₁ i₃.val i₃.isLt h31_val
  obtain ⟨L₂, hlen₂, hget₂, hpd₂, hu₂, hec₂⟩ :=
    set_extend1_step L₁ hpd₁ ⟨i₂.val + 1, by omega⟩ (by rwa [hL1_i2]) (hadj u₂ (by simp)).symm
      (by rw [hL1_i2]; exact hv₀ _ (List.getElem_mem i₂.isLt))
      (by
        rw [hu₁, hu₀]; rintro (heq | heq | heq | heq | ⟨_, hnv⟩)
        · exact h3_qB (sym2_eq_self_iff.mp heq)
        · exact h23 (sym2_eq_self_iff.mp heq).symm
        · exact h3_qA (sym2_eq_self_iff.mp heq)
        · exact h13 (sym2_eq_self_iff.mp heq).symm
        · exact hnv (by simp))
  have hL2_i3 : L₂[i₃.val + 1]'(by omega) = L₀[i₃.val] :=
    (hget₂ (i₃.val + 1) (by omega) (by dsimp only; omega)).trans hL1_i3
  obtain ⟨L₃, _, _, hpd₃, hu₃, hec₃⟩ :=
    set_extend1_step L₂ hpd₂ ⟨i₃.val + 1, by omega⟩ (by rwa [hL2_i3]) (hadj q_rem (by simp)).symm
      (by rw [hL2_i3]; exact hv₀ _ (List.getElem_mem i₃.isLt))
      (by
        rw [hu₂, hu₁, hu₀]; rintro (heq | heq | heq | heq | heq | ⟨_, hnv⟩)
        · exact h36 (sym2_eq_self_iff.mp heq).symm
        · exact hqB_6 (sym2_eq_self_iff.mp heq).symm
        · exact h26 (sym2_eq_self_iff.mp heq).symm
        · exact hqA_6 (sym2_eq_self_iff.mp heq).symm
        · exact h16 (sym2_eq_self_iff.mp heq).symm
        · exact hnv (by simp))
  refine ⟨L₃, ⟨hpd₃, ?_⟩, fun z => ?_⟩
  · rw [edgeSet_eq_union_six_inc hN, ← hu₀, hu₃, hu₂, hu₁]
    simp only [Set.insert_union, Set.singleton_union]
    rcases hqAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · ext e; simp only [Set.mem_insert_iff]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | h) <;>
          first | simp only [true_or, or_true] | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | h) <;>
          first | simp only [true_or, or_true] | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · ext e; simp only [Set.mem_insert_iff]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | h) <;>
          first | simp only [true_or, or_true] | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | h) <;>
          first | simp only [true_or, or_true] | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · have hL1 := hec₁ z; have hL2 := hec₂ z; have hL3 := hec₃ z
    have hv1 : v ≠ u₁ := (hadj u₁ (by simp)).ne
    have hv2 : v ≠ x₁ := (hadj x₁ (by simp)).ne
    have hv3 : v ≠ u₂ := (hadj u₂ (by simp)).ne
    have hv4 : v ≠ x₂ := (hadj x₂ (by simp)).ne
    have hv5 : v ≠ p_other := (hadj p_other (by simp)).ne
    have hv6 : v ≠ q_rem := (hadj q_rem (by simp)).ne
    rcases hqAB with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ <;>
    · rw [hq1, hq2] at hL1
      by_cases hzv : z = v
      · subst hzv; simp [hv1, hv2, hv3, hv4, hv5, hv6] at hL1 hL2 hL3 ⊢; omega
      by_cases hz1 : z = u₁
      · subst hz1; simp [Ne.symm hv1, h12, h13, h14, h15, h16] at hL1 hL2 hL3 ⊢; omega
      by_cases hz2 : z = x₁
      · subst hz2; simp [Ne.symm hv2, Ne.symm h12, h23, h24, h25, h26] at hL1 hL2 hL3 ⊢; omega
      by_cases hz3 : z = u₂
      · subst hz3; simp [Ne.symm hv3, Ne.symm h13, Ne.symm h23, h34, h35, h36] at hL1 hL2 hL3 ⊢; omega
      by_cases hz4 : z = x₂
      · subst hz4; simp [Ne.symm hv4, Ne.symm h14, Ne.symm h24, Ne.symm h34, h45, h46] at hL1 hL2 hL3 ⊢; omega
      by_cases hz5 : z = p_other
      · subst hz5; simp [Ne.symm hv5, Ne.symm h15, Ne.symm h25, Ne.symm h35, Ne.symm h45, h56] at hL1 hL2 hL3 ⊢; omega
      by_cases hz6 : z = q_rem
      · subst hz6; simp [Ne.symm hv6, Ne.symm h16, Ne.symm h26, Ne.symm h36, Ne.symm h46, Ne.symm h56] at hL1 hL2 hL3 ⊢; omega
      simp [hzv, hz1, hz2, hz3, hz4, hz5, hz6] at hL1 hL2 hL3 ⊢; omega

/- ### Combinatorial Helpers & Assembly of Book Proof #8 (`halfClean_deg6_allEven_notB0`) -/

/-- Extract a `Nodup` list of length `k` enumerating any `Finset` of cardinality `k`. -/
private lemma exists_list_of_card_eq {α : Type*} [DecidableEq α] {S : Finset α} {k : ℕ}
    (hk : S.card = k) : ∃ l : List α, l.length = k ∧ l.Nodup ∧ l.toFinset = S := by
  refine ⟨S.toList, ?_, S.nodup_toList, by ext x; simp⟩
  rw [Finset.length_toList, hk]

private lemma card_six_decomp {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 6) :
    ∃ a b c d e f : α, S = {a, b, c, d, e, f} ∧ ([a, b, c, d, e, f] : List α).Nodup := by
  obtain ⟨l, hlen, hnd, htf⟩ := exists_list_of_card_eq h
  match l, hlen with
  | [a, b, c, d, e, f], _ =>
    refine ⟨a, b, c, d, e, f, ?_, hnd⟩
    rw [← htf]; ext x; simp
  | [], h0 => simp at h0
  | [_], h0 => simp at h0
  | [_, _], h0 => simp at h0
  | [_, _, _], h0 => simp at h0
  | [_, _, _, _], h0 => simp at h0
  | [_, _, _, _, _], h0 => simp at h0
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h0 => simp at h0

private lemma card_five_decomp {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 5) :
    ∃ a b c d e : α, S = {a, b, c, d, e} ∧ ([a, b, c, d, e] : List α).Nodup := by
  obtain ⟨l, hlen, hnd, htf⟩ := exists_list_of_card_eq h
  match l, hlen with
  | [a, b, c, d, e], _ =>
    refine ⟨a, b, c, d, e, ?_, hnd⟩
    rw [← htf]; ext x; simp
  | [], h0 => simp at h0
  | [_], h0 => simp at h0
  | [_, _], h0 => simp at h0
  | [_, _, _], h0 => simp at h0
  | [_, _, _, _], h0 => simp at h0
  | _ :: _ :: _ :: _ :: _ :: _ :: _, h0 => simp at h0

private lemma card_four_decomp {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 4) :
    ∃ a b c d : α, S = {a, b, c, d} ∧ ([a, b, c, d] : List α).Nodup := by
  obtain ⟨l, hlen, hnd, htf⟩ := exists_list_of_card_eq h
  match l, hlen with
  | [a, b, c, d], _ =>
    refine ⟨a, b, c, d, ?_, hnd⟩
    rw [← htf]; ext x; simp
  | [], h0 => simp at h0
  | [_], h0 => simp at h0
  | [_, _], h0 => simp at h0
  | [_, _, _], h0 => simp at h0
  | _ :: _ :: _ :: _ :: _ :: _, h0 => simp at h0

private lemma card_three_decomp {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 3) :
    ∃ a b c : α, S = {a, b, c} ∧ ([a, b, c] : List α).Nodup := by
  obtain ⟨l, hlen, hnd, htf⟩ := exists_list_of_card_eq h
  match l, hlen with
  | [a, b, c], _ =>
    refine ⟨a, b, c, ?_, hnd⟩
    rw [← htf]; ext x; simp
  | [], h0 => simp at h0
  | [_], h0 => simp at h0
  | [_, _], h0 => simp at h0
  | _ :: _ :: _ :: _ :: _, h0 => simp at h0

private lemma card_two_decomp {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 2) :
    ∃ a b : α, S = {a, b} ∧ a ≠ b := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
  exact ⟨a, b, rfl, hab⟩

/-- Sort 4 distinct elements of a finset `S` by an injective key `f : α → ℕ`. -/
private lemma sort4_by_key {α : Type*} [DecidableEq α] (f : α → ℕ)
    {S : Finset α} (hcard : S.card = 4)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) :
    ∃ z₁ z₂ z₃ z₄ : α,
      S = {z₁, z₂, z₃, z₄} ∧
      f z₁ < f z₂ ∧ f z₂ < f z₃ ∧ f z₃ < f z₄ := by
  have hne1 : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z₁, hz₁, hmin1⟩ := Finset.exists_min_image S f hne1
  let S2 := S.erase z₁
  have hc2 : S2.card = 3 := by
    have := Finset.card_erase_add_one hz₁; dsimp only [S2]; omega
  obtain ⟨z₂, hz₂, hmin2⟩ := Finset.exists_min_image S2 f (Finset.card_pos.mp (by omega))
  let S3 := S2.erase z₂
  have hc3 : S3.card = 2 := by
    have := Finset.card_erase_add_one hz₂; dsimp only [S3]; omega
  obtain ⟨z₃, hz₃, hmin3⟩ := Finset.exists_min_image S3 f (Finset.card_pos.mp (by omega))
  let S4 := S3.erase z₃
  have hc4 : S4.card = 1 := by
    have := Finset.card_erase_add_one hz₃; dsimp only [S4]; omega
  obtain ⟨z₄, hS4⟩ := Finset.card_eq_one.mp hc4
  have hz₄ : z₄ ∈ S4 := by rw [hS4]; simp
  have hz₂S : z₂ ∈ S := Finset.mem_of_mem_erase hz₂
  have hz₃S2 : z₃ ∈ S2 := Finset.mem_of_mem_erase hz₃
  have hz₃S : z₃ ∈ S := Finset.mem_of_mem_erase hz₃S2
  have hz₄S3 : z₄ ∈ S3 := Finset.mem_of_mem_erase hz₄
  have hz₄S2 : z₄ ∈ S2 := Finset.mem_of_mem_erase hz₄S3
  have hz₄S : z₄ ∈ S := Finset.mem_of_mem_erase hz₄S2
  have h12 : f z₁ < f z₂ :=
    lt_of_le_of_ne (hmin1 z₂ hz₂S) (fun h => (Finset.ne_of_mem_erase hz₂) (hinj z₁ hz₁ z₂ hz₂S h).symm)
  have h23 : f z₂ < f z₃ :=
    lt_of_le_of_ne (hmin2 z₃ hz₃S2) (fun h => (Finset.ne_of_mem_erase hz₃) (hinj z₂ hz₂S z₃ hz₃S h).symm)
  have h34 : f z₃ < f z₄ :=
    lt_of_le_of_ne (hmin3 z₄ hz₄S3) (fun h => (Finset.ne_of_mem_erase hz₄) (hinj z₃ hz₃S z₄ hz₄S h).symm)
  have hSeq : S = {z₁, z₂, z₃, z₄} := by
    have h4 : S3 = insert z₃ {z₄} := by rw [← hS4]; exact (Finset.insert_erase hz₃).symm
    have h3 : S2 = insert z₂ S3 := (Finset.insert_erase hz₂).symm
    have h2 : S = insert z₁ S2 := (Finset.insert_erase hz₁).symm
    rw [h2, h3, h4]
  exact ⟨z₁, z₂, z₃, z₄, hSeq, h12, h23, h34⟩

/-- Shared clean-decomposition & `HalfClean` budget finisher for ALL 5 degree-6 lifts! -/
private lemma finish_deg6_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hdv : G.degree v = 6)
    (hall_ev : ∀ u : V, G.Adj v u → Even (G.degree u))
    {B₀ : Finset V} (hv_notB0 : v ∉ B₀)
    {L_H : List (PathPiece (deleteVertexEdges G v))}
    (hclean_H : IsCleanDecomp (deleteVertexEdges G v) L_H)
    (hhalf_H : 2 * ((B₀ \ G.neighborFinset v) ∩ evenSupport (deleteVertexEdges G v) L_H).card ≤
      (B₀ \ G.neighborFinset v).card)
    {L : List (PathPiece G)} (hdec : IsPathListDecomp G L)
    (hv_ec : endCount L v = 0 ∨ endCount L v = 2)
    (hN_ec : ∀ w ∈ G.neighborFinset v, endCount L w = 0 ∨ endCount L w = 2)
    (hout_ec : ∀ z : V, z ≠ v → z ∉ G.neighborFinset v → endCount L z = endCount L_H z)
    (hR_half : 2 * ((B₀ ∩ G.neighborFinset v) ∩ evenSupport G L).card ≤
      (B₀ ∩ G.neighborFinset v).card) :
    IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  let H := deleteVertexEdges G v
  have hv_ev : Even (G.degree v) := ⟨3, by omega⟩
  have hclean_L : IsCleanDecomp G L := by
    refine ⟨hdec, ?_, ?_⟩
    · intro z hodd_z
      have hzv : z ≠ v := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_z) hv_ev
      have hzN : z ∉ G.neighborFinset v := fun hm =>
        (Nat.not_even_iff_odd.mpr hodd_z) (hall_ev z ((mem_neighborFinset G v z).mp hm))
      have hdeg_eq : H.degree z = G.degree z :=
        deleteVertexEdges_degree_not_adj G hzv (fun hadj => hzN ((mem_neighborFinset G v z).mpr hadj))
      rw [hout_ec z hzv hzN]
      exact hclean_H.2.1 z (by rwa [hdeg_eq])
    · intro z hev_z
      by_cases hzv : z = v
      · subst hzv; exact hv_ec
      · by_cases hzN : z ∈ G.neighborFinset v
        · exact hN_ec z hzN
        · have hdeg_eq : H.degree z = G.degree z :=
            deleteVertexEdges_degree_not_adj G hzv (fun hadj => hzN ((mem_neighborFinset G v z).mpr hadj))
          rw [hout_ec z hzv hzN]
          exact hclean_H.2.2 z (by rwa [hdeg_eq])
  -- Partition `B₀ = (B₀ \ N) ∪ (B₀ ∩ N)` (disjoint)!
  have hB0_part : B₀ = (B₀ \ G.neighborFinset v) ∪ (B₀ ∩ G.neighborFinset v) :=
    (Finset.sdiff_union_inter B₀ (G.neighborFinset v)).symm
  have hdisj_B0 : Disjoint (B₀ \ G.neighborFinset v) (B₀ ∩ G.neighborFinset v) :=
    Finset.disjoint_sdiff_inter B₀ (G.neighborFinset v)
  have hB0_card : B₀.card = (B₀ \ G.neighborFinset v).card + (B₀ ∩ G.neighborFinset v).card := by
    conv_lhs => rw [hB0_part]
    exact Finset.card_union_of_disjoint hdisj_B0
  have hout_eq : (B₀ \ G.neighborFinset v) ∩ evenSupport G L =
      (B₀ \ G.neighborFinset v) ∩ evenSupport H L_H := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_sdiff, mem_evenSupport]
    constructor
    · rintro ⟨⟨hzB, hzN⟩, hev_z, hec_z⟩
      have hzv : z ≠ v := fun h => hv_notB0 (h ▸ hzB)
      have hdeg_eq : H.degree z = G.degree z :=
        deleteVertexEdges_degree_not_adj G hzv (fun hadj => hzN ((mem_neighborFinset G v z).mpr hadj))
      refine ⟨⟨hzB, hzN⟩, by rwa [hdeg_eq], ?_⟩
      rwa [← hout_ec z hzv hzN]
    · rintro ⟨⟨hzB, hzN⟩, hev_z, hec_z⟩
      have hzv : z ≠ v := fun h => hv_notB0 (h ▸ hzB)
      have hdeg_eq : H.degree z = G.degree z :=
        deleteVertexEdges_degree_not_adj G hzv (fun hadj => hzN ((mem_neighborFinset G v z).mpr hadj))
      refine ⟨⟨hzB, hzN⟩, by rwa [← hdeg_eq], ?_⟩
      rwa [hout_ec z hzv hzN]
  have hS_part : (B₀ ∩ evenSupport G L).card =
      ((B₀ \ G.neighborFinset v) ∩ evenSupport G L).card +
      ((B₀ ∩ G.neighborFinset v) ∩ evenSupport G L).card := by
    have h1 : B₀ ∩ evenSupport G L =
        ((B₀ \ G.neighborFinset v) ∩ evenSupport G L) ∪
        ((B₀ ∩ G.neighborFinset v) ∩ evenSupport G L) := by
      conv_lhs => rw [hB0_part]
      exact Finset.union_inter_distrib_right _ _ _
    rw [h1]
    exact Finset.card_union_of_disjoint (hdisj_B0.mono Finset.inter_subset_left Finset.inter_subset_left)
  rw [hout_eq] at hS_part
  dsimp only [H] at hS_part
  exact ⟨hclean_L, by omega⟩


private lemma two_le_countP_of_two_indices {α : Type*} :
    ∀ (L : List α) (p : α → Bool) (i j : Fin L.length),
      i ≠ j → p L[i.val] = true → p L[j.val] = true → 2 ≤ L.countP p
  | [], _, i, _, _, _, _ => Fin.elim0 i
  | a :: rest, p, ⟨0, _⟩, ⟨0, _⟩, hij, _, _ => absurd rfl hij
  | a :: rest, p, ⟨0, _⟩, ⟨j + 1, hj⟩, _, hi, hj_p => by
    simp only [List.getElem_cons_zero] at hi
    simp only [List.getElem_cons_succ] at hj_p
    rw [List.countP_cons, if_pos hi]
    have hpos : 0 < rest.countP p := List.countP_pos_iff.mpr ⟨rest[j]'(Nat.lt_of_succ_lt_succ hj), List.getElem_mem _, hj_p⟩
    omega
  | a :: rest, p, ⟨i + 1, hi⟩, ⟨0, _⟩, _, hi_p, hj => by
    simp only [List.getElem_cons_zero] at hj
    simp only [List.getElem_cons_succ] at hi_p
    rw [List.countP_cons, if_pos hj]
    have hpos : 0 < rest.countP p := List.countP_pos_iff.mpr ⟨rest[i]'(Nat.lt_of_succ_lt_succ hi), List.getElem_mem _, hi_p⟩
    omega
  | a :: rest, p, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hij, hi_p, hj_p => by
    simp only [List.getElem_cons_succ] at hi_p hj_p
    have hsub := two_le_countP_of_two_indices rest p
      ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))) hi_p hj_p
    rw [List.countP_cons]; omega

/-- Reusable 3-vs-3 lift wrapper: turns ANY `(d₁, d₂, d₃)` → `0` and `(a, b, c)` → `2` lift
into clean endpoints + `2 * (R ∩ evenSupport G L).card ≤ R.card` (ZERO `tauto`!). -/
private lemma wrap_three_three_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a b c d₁ d₂ d₃ : V}
    (hN' : G.neighborFinset v = {d₁, d₂, d₃, a, b, c})
    (hnd : ([d₁, d₂, d₃, a, b, c] : List V).Nodup)
    {R : Finset V} (hR_sub : R ⊆ G.neighborFinset v) (hR_card : 5 ≤ R.card)
    (hmiss : R.card = 5 → (a ∉ R ∨ b ∉ R ∨ c ∉ R))
    {L₀ L : List (PathPiece G)}
    (hN_ec1 : ∀ w ∈ G.neighborFinset v, endCount L₀ w = 1)
    (hv_ec0 : endCount L₀ v = 0)
    (hdec : IsPathListDecomp G L)
    (hec : ∀ z : V, endCount L z + (if z ∈ ({d₁, d₂, d₃} : Finset V) then 1 else 0) =
      endCount L₀ z + (if z ∈ ({a, b, c} : Finset V) then 1 else 0) + (if z = v then 2 else 0)) :
    IsPathListDecomp G L ∧
    (endCount L v = 0 ∨ endCount L v = 2) ∧
    (∀ w ∈ G.neighborFinset v, endCount L w = 0 ∨ endCount L w = 2) ∧
    (∀ z : V, z ≠ v → z ∉ G.neighborFinset v → endCount L z = endCount L₀ z) ∧
    2 * (R ∩ evenSupport G L).card ≤ R.card := by
  have hv_notN : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hd12, hd13, hd1a, hd1b, hd1c⟩, ⟨hd23, hd2a, hd2b, hd2c⟩, ⟨hd3a, hd3b, hd3c⟩, ⟨hab, hac⟩, hbc⟩ := hnd
  have hdisj_da : ∀ x ∈ ({d₁, d₂, d₃} : Finset V), x ∉ ({a, b, c} : Finset V) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · simp [hd1a, hd1b, hd1c]
    · simp [hd2a, hd2b, hd2c]
    · simp [hd3a, hd3b, hd3c]
  have hpart_N : ∀ x ∈ G.neighborFinset v, x ∈ ({d₁, d₂, d₃} : Finset V) ∨ x ∈ ({a, b, c} : Finset V) := by
    intro x hx; rw [hN'] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hsub_d : ({d₁, d₂, d₃} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx; rw [hN']; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hsub_a : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx; rw [hN']; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  refine ⟨hdec, ?_, ?_, ?_, ?_⟩
  · right
    have h := hec v
    have hv1 : v ∉ ({d₁, d₂, d₃} : Finset V) := fun hm => hv_notN (hsub_d hm)
    have hv2 : v ∉ ({a, b, c} : Finset V) := fun hm => hv_notN (hsub_a hm)
    simp [hv1, hv2, hv_ec0] at h; omega
  · intro w hw
    have hwv : w ≠ v := fun h => hv_notN (h ▸ hw)
    have h := hec w; have h1 := hN_ec1 w hw
    by_cases hd : w ∈ ({d₁, d₂, d₃} : Finset V)
    · simp [hd, hdisj_da w hd, hwv, h1] at h; left; omega
    · have ha : w ∈ ({a, b, c} : Finset V) := (hpart_N w hw).resolve_left hd
      simp [hd, ha, hwv, h1] at h; right; omega
  · intro z hzv hzN
    have h := hec z
    have h1 : z ∉ ({d₁, d₂, d₃} : Finset V) := fun hm => hzN (hsub_d hm)
    have h2 : z ∉ ({a, b, c} : Finset V) := fun hm => hzN (hsub_a hm)
    simp [h1, h2, hzv] at h; omega
  · have hsub : R ∩ evenSupport G L ⊆ R ∩ ({a, b, c} : Finset V) := by
      intro z hz
      simp only [Finset.mem_inter, mem_evenSupport] at hz ⊢
      refine ⟨hz.1, ?_⟩
      have hzN : z ∈ G.neighborFinset v := hR_sub hz.1
      have hzv : z ≠ v := fun h => hv_notN (h ▸ hzN)
      have h := hec z; have h1 := hN_ec1 z hzN
      by_contra hna
      have hd : z ∈ ({d₁, d₂, d₃} : Finset V) := (hpart_N z hzN).resolve_right hna
      simp [hd, hna, hzv, h1] at h; omega
    have hle := Finset.card_le_card hsub
    have hN_card : (G.neighborFinset v).card = 6 := by
      rw [hN', Finset.card_insert_of_notMem (by simp [hd12, hd13, hd1a, hd1b, hd1c]),
        Finset.card_insert_of_notMem (by simp [hd23, hd2a, hd2b, hd2c]),
        Finset.card_insert_of_notMem (by simp [hd3a, hd3b, hd3c]),
        Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_pair hbc]
    have hR_le6 : R.card ≤ 6 := (Finset.card_le_card hR_sub).trans_eq hN_card
    by_cases h5 : R.card = 5
    · rcases hmiss h5 with ha | hb | hc
      · have hsub2 : R ∩ ({a, b, c} : Finset V) ⊆ {b, c} := by
          intro z hz; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz.2 with rfl | rfl | rfl
          · exact absurd hz.1 ha
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hle2 := Finset.card_le_card hsub2
        have hc2 : ({b, c} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        omega
      · have hsub2 : R ∩ ({a, b, c} : Finset V) ⊆ {a, c} := by
          intro z hz; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz.2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hz.1 hb
          · exact Or.inr rfl
        have hle2 := Finset.card_le_card hsub2
        have hc2 : ({a, c} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        omega
      · have hsub2 : R ∩ ({a, b, c} : Finset V) ⊆ {a, b} := by
          intro z hz; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz.2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hz.1 hc
        have hle2 := Finset.card_le_card hsub2
        have hc2 : ({a, b} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        omega
    · have hle3 : (R ∩ ({a, b, c} : Finset V)).card ≤ 3 := by
        have h1 := Finset.card_le_card (Finset.inter_subset_right (s₁ := R) (s₂ := {a, b, c}))
        have h2 := Finset.card_insert_le a ({b, c} : Finset V)
        have h3 := Finset.card_insert_le b ({c} : Finset V)
        simp at h3; omega
      omega

/-- Helper: permute `{u₁, x₁, a, b, c, d}` into `{u₁, x₁, d, a, b, c}` for `wrap_three_three_lift`. -/
private lemma perm_six_set_3 {α : Type*} [DecidableEq α] {u₁ x₁ a b c d : α} :
    ({u₁, x₁, a, b, c, d} : Finset α) = {u₁, x₁, d, a, b, c} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

private lemma perm_six_nodup_3 {α : Type*} {u₁ x₁ a b c d : α}
    (h : ([u₁, x₁, a, b, c, d] : List α).Nodup) :
    ([u₁, x₁, d, a, b, c] : List α).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at h ⊢
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := h
  exact ⟨⟨h12, h16, h13, h14, h15⟩, ⟨h26, h23, h24, h25⟩, ⟨Ne.symm h36, Ne.symm h46, Ne.symm h56⟩,
    ⟨h34, h35⟩, h45⟩

private lemma perm_six_swap56_set {α : Type*} [DecidableEq α] {u₁ x₁ a b c d : α} :
    ({u₁, x₁, a, b, c, d} : Finset α) = {u₁, x₁, a, b, d, c} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

private lemma perm_six_swap56_nodup {α : Type*} {u₁ x₁ a b c d : α}
    (h : ([u₁, x₁, a, b, c, d] : List α).Nodup) :
    ([u₁, x₁, a, b, d, c] : List α).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at h ⊢
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := h
  exact ⟨⟨h12, h13, h14, h16, h15⟩, ⟨h23, h24, h26, h25⟩, ⟨h34, h36, h35⟩, ⟨h46, h45⟩, Ne.symm h56⟩

/-- Modular Case K3-3 split dispatcher (given split point `s_pt` on `j₂`, partner `s_part`,
other path `j₃` with endpoints `o₁, o₂`, and `z_short` on the short side of `s_pt`). -/
private lemma k3_split_dispatch {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v u₁ x₁ s_pt s_part o₁ o₂ z_short z_long1 z_long2 : V}
    {R : Finset V} (hR_sub : R ⊆ G.neighborFinset v) (hR_card : 5 ≤ R.card)
    {L₀ : List (PathPiece G)}
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv₀ : ∀ P ∈ L₀, v ∉ P.walk.support)
    (hN_ec1 : ∀ w ∈ G.neighborFinset v, endCount L₀ w = 1) (hv_ec0 : endCount L₀ v = 0)
    (i₁ j₂ j₃ : Fin L₀.length) (hij2 : i₁ ≠ j₂) (hij3 : i₁ ≠ j₃) (hj23 : j₂ ≠ j₃)
    (hP₁_ends : (L₀[i₁.val]).fst = u₁ ∧ (L₀[i₁.val]).snd = x₁)
    (hs_end : s_pt = (L₀[j₂.val]).fst ∨ s_pt = (L₀[j₂.val]).snd)
    (ho1_end : o₁ = (L₀[j₃.val]).fst ∨ o₁ = (L₀[j₃.val]).snd)
    (ho2_end : o₂ = (L₀[j₃.val]).fst ∨ o₂ = (L₀[j₃.val]).snd)
    (hN_d : G.neighborFinset v = {u₁, x₁, s_pt, s_part, o₁, o₂})
    (hnd_d : ([u₁, x₁, s_pt, s_part, o₁, o₂] : List V).Nodup)
    (hset3 : ({s_part, o₁, o₂} : Finset V) = {z_short, z_long1, z_long2})
    (hs_in : s_pt ∈ (L₀[i₁.val]).walk.support)
    (hzs_in : z_short ∈ (L₀[i₁.val]).walk.support)
    (hzl1_in : z_long1 ∈ (L₀[i₁.val]).walk.support)
    (hzl2_in : z_long2 ∈ (L₀[i₁.val]).walk.support)
    (hord : ((L₀[i₁.val]).walk.support.idxOf z_short < (L₀[i₁.val]).walk.support.idxOf s_pt ∧
             (L₀[i₁.val]).walk.support.idxOf s_pt < (L₀[i₁.val]).walk.support.idxOf z_long1 ∧
             (L₀[i₁.val]).walk.support.idxOf s_pt < (L₀[i₁.val]).walk.support.idxOf z_long2) ∨
            ((L₀[i₁.val]).walk.support.idxOf s_pt < (L₀[i₁.val]).walk.support.idxOf z_short ∧
             (L₀[i₁.val]).walk.support.idxOf z_long1 < (L₀[i₁.val]).walk.support.idxOf s_pt ∧
             (L₀[i₁.val]).walk.support.idxOf z_long2 < (L₀[i₁.val]).walk.support.idxOf s_pt))
    (hmiss_s : R.card = 5 → s_pt ∉ R ∨ z_short ∉ R) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      (endCount L v = 0 ∨ endCount L v = 2) ∧
      (∀ w ∈ G.neighborFinset v, endCount L w = 0 ∨ endCount L w = 2) ∧
      (∀ z : V, z ≠ v → z ∉ G.neighborFinset v → endCount L z = endCount L₀ z) ∧
      2 * (R ∩ evenSupport G L).card ≤ R.card := by
  let P₁ := L₀[i₁.val]
  have hnd_d' := hnd_d
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd_d'
  have hs_ne1 : s_pt ≠ P₁.fst := by rw [hP₁_ends.1]; exact Ne.symm hnd_d'.1.2.1
  have hs_ne2 : s_pt ≠ P₁.snd := by rw [hP₁_ends.2]; exact Ne.symm hnd_d'.2.1.1
  have hsp := splitPathAtInternal_spec P₁ hs_in hs_ne1 hs_ne2
  have hzs_mem : z_short ∈ ({s_part, o₁, o₂} : Finset V) := by rw [hset3]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzs_mem
  rcases hzs_mem with hzs_sp | hzs_o1 | hzs_o2
  · have ho1_long : o₁ = z_long1 ∨ o₁ = z_long2 := by
      have hm : o₁ ∈ ({z_short, z_long1, z_long2} : Finset V) := by rw [← hset3]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact absurd (h.trans hzs_sp) (Ne.symm hnd_d'.2.2.2.1.1)
      · exact Or.inl h
      · exact Or.inr h
    have hmiss3 : R.card = 5 → s_pt ∉ R ∨ s_part ∉ R ∨ o₁ ∉ R := fun h5 => by
      rcases hmiss_s h5 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hzs_sp ▸ h))
    rcases hord with ⟨hlt_s, hlt_l1, hlt_l2⟩ | ⟨hgt_s, hgt_l1, hgt_l2⟩
    · have hnotA : o₁ ∉ (splitPathAtInternal P₁ hs_in hs_ne1 hs_ne2).1.walk.support := by
        rcases ho1_long with rfl | rfl
        · exact hsp.2.2.2.2.2.2.2.2.2.2.2 _ hzl1_in hlt_l1
        · exact hsp.2.2.2.2.2.2.2.2.2.2.2 _ hzl2_in hlt_l2
      have hnotB : s_part ∉ (splitPathAtInternal P₁ hs_in hs_ne1 hs_ne2).2.walk.support :=
        hzs_sp ▸ hsp.2.2.2.2.2.2.2.2.2.2.1 _ hzs_in hlt_s
      obtain ⟨L, hdec, hec⟩ :=
        lift_k3_split hN_d hnd_d (Or.inr ⟨rfl, rfl⟩) hpd₀ hu₀ hv₀ i₁ j₂ j₃ hij2 hij3 hj23
          hP₁_ends hs_end ho2_end hs_in hnotA hnotB
      exact ⟨L, wrap_three_three_lift (hN_d.trans perm_six_set_3) (perm_six_nodup_3 hnd_d)
        hR_sub hR_card hmiss3 hN_ec1 hv_ec0 hdec hec⟩
    · have hnotA : s_part ∉ (splitPathAtInternal P₁ hs_in hs_ne1 hs_ne2).1.walk.support :=
        hzs_sp ▸ hsp.2.2.2.2.2.2.2.2.2.2.2 _ hzs_in hgt_s
      have hnotB : o₁ ∉ (splitPathAtInternal P₁ hs_in hs_ne1 hs_ne2).2.walk.support := by
        rcases ho1_long with rfl | rfl
        · exact hsp.2.2.2.2.2.2.2.2.2.2.1 _ hzl1_in hgt_l1
        · exact hsp.2.2.2.2.2.2.2.2.2.2.1 _ hzl2_in hgt_l2
      obtain ⟨L, hdec, hec⟩ :=
        lift_k3_split hN_d hnd_d (Or.inl ⟨rfl, rfl⟩) hpd₀ hu₀ hv₀ i₁ j₂ j₃ hij2 hij3 hj23
          hP₁_ends hs_end ho2_end hs_in hnotA hnotB
      exact ⟨L, wrap_three_three_lift (hN_d.trans perm_six_set_3) (perm_six_nodup_3 hnd_d)
        hR_sub hR_card hmiss3 hN_ec1 hv_ec0 hdec hec⟩
  · have hsp_long : s_part = z_long1 ∨ s_part = z_long2 := by
      have hm : s_part ∈ ({z_short, z_long1, z_long2} : Finset V) := by rw [← hset3]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact absurd (h.trans hzs_o1) hnd_d'.2.2.2.1.1
      · exact Or.inl h
      · exact Or.inr h
    have hmiss3 : R.card = 5 → s_pt ∉ R ∨ s_part ∉ R ∨ o₁ ∉ R := fun h5 => by
      rcases hmiss_s h5 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (hzs_o1 ▸ h))
    rcases hord with ⟨hlt_s, hlt_l1, hlt_l2⟩ | ⟨hgt_s, hgt_l1, hgt_l2⟩
    · have hnotA : s_part ∉ (splitPathAtInternal P₁ hs_in hs_ne1 hs_ne2).1.walk.support := by
        rcases hsp_long with rfl | rfl
        · exact hsp.2.2.2.2.2.2.2.2.2.2.2 _ hzl1_in hlt_l1
        · exact hsp.2.2.2.2.2.2.2.2.2.2.2 _ hzl2_in hlt_l2
      have hnotB : o₁ ∉ (splitPathAtInternal P₁ hs_in hs_ne1 hs_ne2).2.walk.support :=
        hzs_o1 ▸ hsp.2.2.2.2.2.2.2.2.2.2.1 _ hzs_in hlt_s
      obtain ⟨L, hdec, hec⟩ :=
        lift_k3_split hN_d hnd_d (Or.inl ⟨rfl, rfl⟩) hpd₀ hu₀ hv₀ i₁ j₂ j₃ hij2 hij3 hj23
          hP₁_ends hs_end ho2_end hs_in hnotA hnotB
      exact ⟨L, wrap_three_three_lift (hN_d.trans perm_six_set_3) (perm_six_nodup_3 hnd_d)
        hR_sub hR_card hmiss3 hN_ec1 hv_ec0 hdec hec⟩
    · have hnotA : o₁ ∉ (splitPathAtInternal P₁ hs_in hs_ne1 hs_ne2).1.walk.support :=
        hzs_o1 ▸ hsp.2.2.2.2.2.2.2.2.2.2.2 _ hzs_in hgt_s
      have hnotB : s_part ∉ (splitPathAtInternal P₁ hs_in hs_ne1 hs_ne2).2.walk.support := by
        rcases hsp_long with rfl | rfl
        · exact hsp.2.2.2.2.2.2.2.2.2.2.1 _ hzl1_in hgt_l1
        · exact hsp.2.2.2.2.2.2.2.2.2.2.1 _ hzl2_in hgt_l2
      obtain ⟨L, hdec, hec⟩ :=
        lift_k3_split hN_d hnd_d (Or.inr ⟨rfl, rfl⟩) hpd₀ hu₀ hv₀ i₁ j₂ j₃ hij2 hij3 hj23
          hP₁_ends hs_end ho2_end hs_in hnotA hnotB
      exact ⟨L, wrap_three_three_lift (hN_d.trans perm_six_set_3) (perm_six_nodup_3 hnd_d)
        hR_sub hR_card hmiss3 hN_ec1 hv_ec0 hdec hec⟩
  · have hsp_long : s_part = z_long1 ∨ s_part = z_long2 := by
      have hm : s_part ∈ ({z_short, z_long1, z_long2} : Finset V) := by rw [← hset3]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact absurd (h.trans hzs_o2) hnd_d'.2.2.2.1.2
      · exact Or.inl h
      · exact Or.inr h
    have hN_d2 : G.neighborFinset v = {u₁, x₁, s_pt, s_part, o₂, o₁} := hN_d.trans perm_six_swap56_set
    have hnd_d2 : ([u₁, x₁, s_pt, s_part, o₂, o₁] : List V).Nodup := perm_six_swap56_nodup hnd_d
    have hmiss3 : R.card = 5 → s_pt ∉ R ∨ s_part ∉ R ∨ o₂ ∉ R := fun h5 => by
      rcases hmiss_s h5 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (hzs_o2 ▸ h))
    rcases hord with ⟨hlt_s, hlt_l1, hlt_l2⟩ | ⟨hgt_s, hgt_l1, hgt_l2⟩
    · have hnotA : s_part ∉ (splitPathAtInternal P₁ hs_in hs_ne1 hs_ne2).1.walk.support := by
        rcases hsp_long with rfl | rfl
        · exact hsp.2.2.2.2.2.2.2.2.2.2.2 _ hzl1_in hlt_l1
        · exact hsp.2.2.2.2.2.2.2.2.2.2.2 _ hzl2_in hlt_l2
      have hnotB : o₂ ∉ (splitPathAtInternal P₁ hs_in hs_ne1 hs_ne2).2.walk.support :=
        hzs_o2 ▸ hsp.2.2.2.2.2.2.2.2.2.2.1 _ hzs_in hlt_s
      obtain ⟨L, hdec, hec⟩ :=
        lift_k3_split hN_d2 hnd_d2 (Or.inl ⟨rfl, rfl⟩) hpd₀ hu₀ hv₀ i₁ j₂ j₃ hij2 hij3 hj23
          hP₁_ends hs_end ho1_end hs_in hnotA hnotB
      exact ⟨L, wrap_three_three_lift (hN_d2.trans perm_six_set_3) (perm_six_nodup_3 hnd_d2)
        hR_sub hR_card hmiss3 hN_ec1 hv_ec0 hdec hec⟩
    · have hnotA : o₂ ∉ (splitPathAtInternal P₁ hs_in hs_ne1 hs_ne2).1.walk.support :=
        hzs_o2 ▸ hsp.2.2.2.2.2.2.2.2.2.2.2 _ hzs_in hgt_s
      have hnotB : s_part ∉ (splitPathAtInternal P₁ hs_in hs_ne1 hs_ne2).2.walk.support := by
        rcases hsp_long with rfl | rfl
        · exact hsp.2.2.2.2.2.2.2.2.2.2.1 _ hzl1_in hgt_l1
        · exact hsp.2.2.2.2.2.2.2.2.2.2.1 _ hzl2_in hgt_l2
      obtain ⟨L, hdec, hec⟩ :=
        lift_k3_split hN_d2 hnd_d2 (Or.inr ⟨rfl, rfl⟩) hpd₀ hu₀ hv₀ i₁ j₂ j₃ hij2 hij3 hj23
          hP₁_ends hs_end ho1_end hs_in hnotA hnotB
      exact ⟨L, wrap_three_three_lift (hN_d2.trans perm_six_set_3) (perm_six_nodup_3 hnd_d2)
        hR_sub hR_card hmiss3 hN_ec1 hv_ec0 hdec hec⟩

/-- Helper for Case `K = 3` when all 4 endpoints `{u₂, x₂, u₃, x₃}` of `P₂, P₃` lie on `P₁`! -/
private lemma k3_all_four_on_P1_case {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v u₁ x₁ u₂ x₂ u₃ x₃ : V}
    (hN : G.neighborFinset v = {u₁, x₁, u₂, x₂, u₃, x₃})
    (hnd : ([u₁, x₁, u₂, x₂, u₃, x₃] : List V).Nodup)
    {R : Finset V} (hR_sub : R ⊆ G.neighborFinset v) (hR_card : 5 ≤ R.card)
    (hu₁R : u₁ ∈ R) (hx₁R : x₁ ∈ R)
    {L₀ : List (PathPiece G)}
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv₀ : ∀ P ∈ L₀, v ∉ P.walk.support)
    (hN_ec1 : ∀ w ∈ G.neighborFinset v, endCount L₀ w = 1)
    (hv_ec0 : endCount L₀ v = 0)
    (i₁ i₂ i₃ : Fin L₀.length) (hi12 : i₁ ≠ i₂) (hi13 : i₁ ≠ i₃) (hi23 : i₂ ≠ i₃)
    (hP₁_ends : (L₀[i₁.val]).fst = u₁ ∧ (L₀[i₁.val]).snd = x₁)
    (hP₂_ends : (L₀[i₂.val]).fst = u₂ ∧ (L₀[i₂.val]).snd = x₂)
    (hP₃_ends : (L₀[i₃.val]).fst = u₃ ∧ (L₀[i₃.val]).snd = x₃)
    (hu₂_in : u₂ ∈ (L₀[i₁.val]).walk.support)
    (hx₂_in : x₂ ∈ (L₀[i₁.val]).walk.support)
    (hu₃_in : u₃ ∈ (L₀[i₁.val]).walk.support)
    (hx₃_in : x₃ ∈ (L₀[i₁.val]).walk.support) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      (endCount L v = 0 ∨ endCount L v = 2) ∧
      (∀ w ∈ G.neighborFinset v, endCount L w = 0 ∨ endCount L w = 2) ∧
      (∀ z : V, z ≠ v → z ∉ G.neighborFinset v → endCount L z = endCount L₀ z) ∧
      2 * (R ∩ evenSupport G L).card ≤ R.card := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd'
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := hnd'
  let P₁ := L₀[i₁.val]
  let S4 : Finset V := {u₂, x₂, u₃, x₃}
  have hS4_card : S4.card = 4 := by
    simp only [S4]
    rw [Finset.card_insert_of_notMem (by simp [h34, h35, h36]),
      Finset.card_insert_of_notMem (by simp [h45, h46]), Finset.card_pair h56]
  have hS4_supp : ∀ y ∈ S4, y ∈ P₁.walk.support := by
    intro y hy; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hu₂_in
    · exact hx₂_in
    · exact hu₃_in
    · exact hx₃_in
  have hidx_inj : ∀ x ∈ S4, ∀ y ∈ S4, P₁.walk.support.idxOf x = P₁.walk.support.idxOf y → x = y := by
    intro x hx y hy hidx
    have hx_lt := List.idxOf_lt_length_of_mem (hS4_supp x hx)
    have hy_lt := List.idxOf_lt_length_of_mem (hS4_supp y hy)
    calc x = P₁.walk.support[P₁.walk.support.idxOf x]'hx_lt := (List.getElem_idxOf hx_lt).symm
      _ = P₁.walk.support[P₁.walk.support.idxOf y]'hy_lt := by congr 1
      _ = y := List.getElem_idxOf hy_lt
  obtain ⟨z₁, z₂, z₃, z₄, hS4_eq, hlt12, hlt23, hlt34⟩ :=
    sort4_by_key (fun y => P₁.walk.support.idxOf y) hS4_card hidx_inj
  have hz1_S4 : z₁ ∈ S4 := by rw [hS4_eq]; simp
  have hz2_S4 : z₂ ∈ S4 := by rw [hS4_eq]; simp
  have hz3_S4 : z₃ ∈ S4 := by rw [hS4_eq]; simp
  have hz4_S4 : z₄ ∈ S4 := by rw [hS4_eq]; simp
  have hdisj_z : z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₁ ≠ z₄ ∧ z₂ ≠ z₃ ∧ z₂ ≠ z₄ ∧ z₃ ≠ z₄ :=
    ⟨fun h => by subst h; omega, fun h => by subst h; omega, fun h => by subst h; omega,
     fun h => by subst h; omega, fun h => by subst h; omega, fun h => by subst h; omega⟩
  have hcall_split : ∀ {s_pt z_short z_long1 z_long2 : V},
      s_pt ∈ S4 → S4.erase s_pt = {z_short, z_long1, z_long2} →
      z_short ∈ S4 → z_long1 ∈ S4 → z_long2 ∈ S4 →
      ((P₁.walk.support.idxOf z_short < P₁.walk.support.idxOf s_pt ∧
        P₁.walk.support.idxOf s_pt < P₁.walk.support.idxOf z_long1 ∧
        P₁.walk.support.idxOf s_pt < P₁.walk.support.idxOf z_long2) ∨
       (P₁.walk.support.idxOf s_pt < P₁.walk.support.idxOf z_short ∧
        P₁.walk.support.idxOf z_long1 < P₁.walk.support.idxOf s_pt ∧
        P₁.walk.support.idxOf z_long2 < P₁.walk.support.idxOf s_pt)) →
      (R.card = 5 → s_pt ∉ R ∨ z_short ∉ R) →
      ∃ L : List (PathPiece G),
        IsPathListDecomp G L ∧
        (endCount L v = 0 ∨ endCount L v = 2) ∧
        (∀ w ∈ G.neighborFinset v, endCount L w = 0 ∨ endCount L w = 2) ∧
        (∀ z : V, z ≠ v → z ∉ G.neighborFinset v → endCount L z = endCount L₀ z) ∧
        2 * (R ∩ evenSupport G L).card ≤ R.card := by
    intro s_pt z_short z_long1 z_long2 hs_S4 her hzs hzl1 hzl2 hord hmiss_s
    have hs_mem := hs_S4
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hs_mem
    rcases hs_mem with rfl | rfl | rfl | rfl
    · refine k3_split_dispatch hR_sub hR_card hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 i₁ i₂ i₃ hi12 hi13 hi23
        hP₁_ends (Or.inl hP₂_ends.1.symm) (Or.inl hP₃_ends.1.symm) (Or.inr hP₃_ends.2.symm)
        hN hnd
        (by rw [← her]; ext z; simp only [S4, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl)
              · exact ⟨Ne.symm h34, Or.inr (Or.inl rfl)⟩
              · exact ⟨Ne.symm h35, Or.inr (Or.inr (Or.inl rfl))⟩
              · exact ⟨Ne.symm h36, Or.inr (Or.inr (Or.inr rfl))⟩
            · rintro ⟨hne, rfl | h⟩
              · exact absurd rfl hne
              · exact h)
        (hS4_supp _ hs_S4) (hS4_supp _ hzs) (hS4_supp _ hzl1) (hS4_supp _ hzl2) hord hmiss_s
    · refine k3_split_dispatch (s_part := u₂) hR_sub hR_card hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 i₁ i₂ i₃ hi12 hi13 hi23
        hP₁_ends (Or.inr hP₂_ends.2.symm) (Or.inl hP₃_ends.1.symm) (Or.inr hP₃_ends.2.symm)
        (by rw [hN]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
        (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨h12, h14, h13, h15, h16⟩, ⟨h24, h23, h25, h26⟩, ⟨Ne.symm h34, h45, h46⟩, ⟨h35, h36⟩, h56⟩)
        (by rw [← her]; ext z; simp only [S4, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl)
              · exact ⟨h34, Or.inl rfl⟩
              · exact ⟨Ne.symm h45, Or.inr (Or.inr (Or.inl rfl))⟩
              · exact ⟨Ne.symm h46, Or.inr (Or.inr (Or.inr rfl))⟩
            · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
              · exact Or.inl rfl
              · exact absurd rfl hne
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl))
        (hS4_supp _ hs_S4) (hS4_supp _ hzs) (hS4_supp _ hzl1) (hS4_supp _ hzl2) hord hmiss_s
    · refine k3_split_dispatch (s_part := x₃) hR_sub hR_card hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 i₁ i₃ i₂ hi13 hi12 hi23.symm
        hP₁_ends (Or.inl hP₃_ends.1.symm) (Or.inl hP₂_ends.1.symm) (Or.inr hP₂_ends.2.symm)
        (by rw [hN]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
        (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨h12, h15, h16, h13, h14⟩, ⟨h25, h26, h23, h24⟩, ⟨h56, Ne.symm h35, Ne.symm h45⟩,
              ⟨Ne.symm h36, Ne.symm h46⟩, h34⟩)
        (by rw [← her]; ext z; simp only [S4, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl)
              · exact ⟨Ne.symm h56, Or.inr (Or.inr (Or.inr rfl))⟩
              · exact ⟨h35, Or.inl rfl⟩
              · exact ⟨h45, Or.inr (Or.inl rfl)⟩
            · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact absurd rfl hne
              · exact Or.inl rfl)
        (hS4_supp _ hs_S4) (hS4_supp _ hzs) (hS4_supp _ hzl1) (hS4_supp _ hzl2) hord hmiss_s
    · refine k3_split_dispatch (s_part := u₃) hR_sub hR_card hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 i₁ i₃ i₂ hi13 hi12 hi23.symm
        hP₁_ends (Or.inr hP₃_ends.2.symm) (Or.inl hP₂_ends.1.symm) (Or.inr hP₂_ends.2.symm)
        (by rw [hN]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
        (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨h12, h16, h15, h13, h14⟩, ⟨h26, h25, h23, h24⟩, ⟨Ne.symm h56, Ne.symm h36, Ne.symm h46⟩,
              ⟨Ne.symm h35, Ne.symm h45⟩, h34⟩)
        (by rw [← her]; ext z; simp only [S4, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl)
              · exact ⟨h56, Or.inr (Or.inr (Or.inl rfl))⟩
              · exact ⟨h36, Or.inl rfl⟩
              · exact ⟨h46, Or.inr (Or.inl rfl)⟩
            · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl rfl
              · exact absurd rfl hne)
        (hS4_supp _ hs_S4) (hS4_supp _ hzs) (hS4_supp _ hzl1) (hS4_supp _ hzl2) hord hmiss_s
  by_cases h34R : z₃ ∈ R ∧ z₄ ∈ R
  · have her2 : S4.erase z₂ = {z₁, z₃, z₄} := by
      rw [hS4_eq]; ext y; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact absurd rfl hy
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hdisj_z.1, Or.inl rfl⟩
        · exact ⟨Ne.symm hdisj_z.2.2.2.1, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨Ne.symm hdisj_z.2.2.2.2.1, Or.inr (Or.inr (Or.inr rfl))⟩
    refine hcall_split hz2_S4 her2 hz1_S4 hz3_S4 hz4_S4 (Or.inl ⟨hlt12, hlt23, lt_trans hlt23 hlt34⟩) ?_
    intro h5; by_contra hboth; push Not at hboth
    have hsub6 : G.neighborFinset v ⊆ R := by
      intro w hw; rw [hN] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | hrest
      · exact hu₁R
      · exact hx₁R
      · have hwS4 : w ∈ S4 := by simp only [S4, Finset.mem_insert, Finset.mem_singleton]; exact hrest
        rw [hS4_eq] at hwS4; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS4
        rcases hwS4 with rfl | rfl | rfl | rfl
        · exact hboth.2
        · exact hboth.1
        · exact h34R.1
        · exact h34R.2
    have hN_card : (G.neighborFinset v).card = 6 := by
      rw [hN, Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15, h16]),
        Finset.card_insert_of_notMem (by simp [h23, h24, h25, h26]),
        Finset.card_insert_of_notMem (by simp [h34, h35, h36]),
        Finset.card_insert_of_notMem (by simp [h45, h46]), Finset.card_pair h56]
    have := Finset.card_le_card hsub6; omega
  · have her3 : S4.erase z₃ = {z₄, z₁, z₂} := by
      rw [hS4_eq]; ext y; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, rfl | rfl | rfl | rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hy
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl)
        · exact ⟨Ne.symm hdisj_z.2.2.2.2.2, Or.inr (Or.inr (Or.inr rfl))⟩
        · exact ⟨hdisj_z.2.1, Or.inl rfl⟩
        · exact ⟨hdisj_z.2.2.2.1, Or.inr (Or.inl rfl)⟩
    refine hcall_split hz3_S4 her3 hz4_S4 hz1_S4 hz2_S4 (Or.inr ⟨hlt34, lt_trans hlt12 hlt23, hlt23⟩) ?_
    intro _; by_contra hboth; push Not at hboth; exact h34R hboth

/-- Standalone helper: given `u₁, u₂, u₃ ∈ R` on 3 distinct paths and `x₁ ∈ N \ {u₁, u₂, u₃}`
avoiding `L₀[idx u₁]`, construct the lifted decomposition `L`! -/
private lemma deg6_lift3_done {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (hN_card : (G.neighborFinset v).card = 6)
    {R : Finset V} (hR_sub : R ⊆ G.neighborFinset v) (hR_ge5 : 5 ≤ R.card)
    {L₀ : List (PathPiece G)}
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv₀ : ∀ P ∈ L₀, v ∉ P.walk.support)
    (hN_ec1 : ∀ w ∈ G.neighborFinset v, endCount L₀ w = 1) (hv_ec0 : endCount L₀ v = 0)
    (idx : V → Fin L₀.length)
    (hidx_end : ∀ w ∈ G.neighborFinset v, w = (L₀[(idx w).val]).fst ∨ w = (L₀[(idx w).val]).snd)
    {u₁ u₂ u₃ x₁ : V}
    (hu₁R : u₁ ∈ R) (hu₂R : u₂ ∈ R) (hu₃R : u₃ ∈ R) (hx₁N : x₁ ∈ G.neighborFinset v)
    (h12i : idx u₁ ≠ idx u₂) (h13i : idx u₁ ≠ idx u₃) (h23i : idx u₂ ≠ idx u₃)
    (hx1 : x₁ ≠ u₁) (hx2 : x₁ ≠ u₂) (hx3 : x₁ ≠ u₃)
    (havoid : x₁ ∉ (L₀[(idx u₁).val]).walk.support) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      (endCount L v = 0 ∨ endCount L v = 2) ∧
      (∀ w ∈ G.neighborFinset v, endCount L w = 0 ∨ endCount L w = 2) ∧
      (∀ z : V, z ≠ v → z ∉ G.neighborFinset v → endCount L z = endCount L₀ z) ∧
      2 * (R ∩ evenSupport G L).card ≤ R.card := by
  let N := G.neighborFinset v
  change N.card = 6 at hN_card
  have hu₁N : u₁ ∈ N := hR_sub hu₁R
  have hu₂N : u₂ ∈ N := hR_sub hu₂R
  have hu₃N : u₃ ∈ N := hR_sub hu₃R
  have hu12 : u₁ ≠ u₂ := fun h => h12i (congrArg idx h)
  have hu13 : u₁ ≠ u₃ := fun h => h13i (congrArg idx h)
  have hu23 : u₂ ≠ u₃ := fun h => h23i (congrArg idx h)
  let rem2 := (((N.erase u₁).erase u₂).erase u₃).erase x₁
  have hc2 : rem2.card = 2 := by
    have c1 := Finset.card_erase_add_one hu₁N
    have c2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hu12.symm, hu₂N⟩)
    have c3 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hu23.symm, Finset.mem_erase.mpr ⟨hu13.symm, hu₃N⟩⟩)
    have c4 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hx3, Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hx₁N⟩⟩⟩)
    dsimp only [rem2, N] at *; omega
  obtain ⟨y₁, y₂, hrem2, hy12⟩ := card_two_decomp hc2
  have hnot_rem : ∀ w ∈ ({u₁, u₂, u₃, x₁} : Finset V), w ∉ ({y₁, y₂} : Finset V) := by
    intro w hw hm
    have hm' : w ∈ rem2 := hrem2 ▸ hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [rem2, Finset.mem_erase] at hm'
    rcases hw with rfl | rfl | rfl | rfl
    · exact hm'.2.2.2.1 rfl
    · exact hm'.2.2.1 rfl
    · exact hm'.2.1 rfl
    · exact hm'.1 rfl
  have hN6 : N = {u₁, u₂, u₃, x₁, y₁, y₂} := by
    rw [← Finset.insert_erase hu₁N,
      ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hu12.symm, hu₂N⟩),
      ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hu23.symm, Finset.mem_erase.mpr ⟨hu13.symm, hu₃N⟩⟩),
      ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hx3, Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hx₁N⟩⟩⟩)]
    change insert u₁ (insert u₂ (insert u₃ (insert x₁ rem2))) = _
    rw [hrem2]
  have hnd6 : ([u₁, u₂, u₃, x₁, y₁, y₂] : List V).Nodup := by
    have hy1 : u₁ ≠ y₁ ∧ u₁ ≠ y₂ := by have h := hnot_rem u₁ (by simp); simp at h; exact h
    have hy2 : u₂ ≠ y₁ ∧ u₂ ≠ y₂ := by have h := hnot_rem u₂ (by simp); simp at h; exact h
    have hy3 : u₃ ≠ y₁ ∧ u₃ ≠ y₂ := by have h := hnot_rem u₃ (by simp); simp at h; exact h
    have hy4 : x₁ ≠ y₁ ∧ x₁ ≠ y₂ := by have h := hnot_rem x₁ (by simp); simp at h; exact h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hu12, hu13, hx1.symm, hy1.1, hy1.2⟩, ⟨hu23, hx2.symm, hy2.1, hy2.2⟩,
      ⟨hx3.symm, hy3.1, hy3.2⟩, ⟨hy4.1, hy4.2⟩, hy12⟩
  obtain ⟨L, hdec, hec⟩ :=
    lift_three_one_cont hN6 hnd6 hpd₀ hu₀ hv₀ (idx u₁) (idx u₂) (idx u₃) h12i h13i h23i
      (hidx_end u₁ hu₁N) (hidx_end u₂ hu₂N) (hidx_end u₃ hu₃N) havoid
  have hmiss : R.card = 5 → (x₁ ∉ R ∨ y₁ ∉ R ∨ y₂ ∉ R) := by
    intro h5; by_contra hall; push Not at hall
    have hsub : N ⊆ R := by
      intro w hw; rw [hN6] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hu₁R
      · exact hu₂R
      · exact hu₃R
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2
    have := Finset.card_le_card hsub; omega
  exact ⟨L, wrap_three_three_lift hN6 hnd6 hR_sub hR_ge5 hmiss hN_ec1 hv_ec0 hdec hec⟩

/-- Standalone helper for Subcase `K = 3` when some endpoint `y` of `j₂` avoids `P₁` (Cases K3-1 & K3-2). -/
private lemma deg6_k3_avoid_P1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u₁ x₁ z y o₁ o₂ : V}
    (hN_card : (G.neighborFinset v).card = 6)
    {R : Finset V} (hR_sub : R ⊆ G.neighborFinset v) (hR_ge5 : 5 ≤ R.card)
    (hu₁R : u₁ ∈ R)
    {L₀ : List (PathPiece G)}
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv₀ : ∀ P ∈ L₀, v ∉ P.walk.support)
    (hN_ec1 : ∀ w ∈ G.neighborFinset v, endCount L₀ w = 1) (hv_ec0 : endCount L₀ v = 0)
    (idx : V → Fin L₀.length)
    (hidx_end : ∀ w ∈ G.neighborFinset v, w = (L₀[(idx w).val]).fst ∨ w = (L₀[(idx w).val]).snd)
    (i₁ j₂ j₃ : Fin L₀.length) (hij2 : i₁ ≠ j₂) (hij3 : i₁ ≠ j₃) (hj23 : j₂ ≠ j₃)
    (hP₁_ends : (L₀[i₁.val]).fst = u₁ ∧ (L₀[i₁.val]).snd = x₁)
    (hu₁i : idx u₁ = i₁)
    (hzN : z ∈ G.neighborFinset v) (hyN : y ∈ G.neighborFinset v)
    (ho1N : o₁ ∈ G.neighborFinset v) (ho2N : o₂ ∈ G.neighborFinset v)
    (hzi : idx z = j₂) (hyi : idx y = j₂) (ho1i : idx o₁ = j₃) (ho2i : idx o₂ = j₃)
    (hzy : z ≠ y) (ho12 : o₁ ≠ o₂)
    (hN_a : G.neighborFinset v = {u₁, x₁, z, y, o₁, o₂})
    (hnd_a : ([u₁, x₁, z, y, o₁, o₂] : List V).Nodup)
    (hy_av : y ∉ (L₀[i₁.val]).walk.support) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      (endCount L v = 0 ∨ endCount L v = 2) ∧
      (∀ w ∈ G.neighborFinset v, endCount L w = 0 ∨ endCount L w = 2) ∧
      (∀ w : V, w ≠ v → w ∉ G.neighborFinset v → endCount L w = endCount L₀ w) ∧
      2 * (R ∩ evenSupport G L).card ≤ R.card := by
  let N := G.neighborFinset v
  have hPeq : L₀[(idx u₁).val] = L₀[i₁.val] :=
    congrArg (fun k : Fin L₀.length => L₀[k.val]) hu₁i
  have ho_inR : o₁ ∈ R ∨ o₂ ∈ R := by
    by_contra hnot; push Not at hnot
    have hsub : ({o₁, o₂} : Finset V) ⊆ N \ R := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨ho1N, hnot.1⟩
      · exact Finset.mem_sdiff.mpr ⟨ho2N, hnot.2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_pair ho12, Finset.card_sdiff_of_subset hR_sub] at h1; omega
  by_cases hzR : z ∈ R
  · rcases ho_inR with ho1R | ho2R
    · exact deg6_lift3_done hN_card hR_sub hR_ge5 hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 idx hidx_end
        hu₁R hzR ho1R hyN (by rw [hu₁i, hzi]; exact hij2)
        (by rw [hu₁i, ho1i]; exact hij3) (by rw [hzi, ho1i]; exact hj23)
        (fun h => hij2 (by rw [← hu₁i, ← hyi, h])) hzy.symm
        (fun h => hj23 (by rw [← hyi, ← ho1i, h])) (by rw [hPeq]; exact hy_av)
    · exact deg6_lift3_done hN_card hR_sub hR_ge5 hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 idx hidx_end
        hu₁R hzR ho2R hyN (by rw [hu₁i, hzi]; exact hij2)
        (by rw [hu₁i, ho2i]; exact hij3) (by rw [hzi, ho2i]; exact hj23)
        (fun h => hij2 (by rw [← hu₁i, ← hyi, h])) hzy.symm
        (fun h => hj23 (by rw [← hyi, ← ho2i, h])) (by rw [hPeq]; exact hy_av)
  · have hyR : y ∈ R := by
      by_contra hnot
      have hsub : ({z, y} : Finset V) ⊆ N \ R := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨hzN, hzR⟩
        · exact Finset.mem_sdiff.mpr ⟨hyN, hnot⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_pair hzy, Finset.card_sdiff_of_subset hR_sub] at h1; omega
    have ho1R : o₁ ∈ R := by
      by_contra hnot
      have hsub : ({z, o₁} : Finset V) ⊆ N \ R := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨hzN, hzR⟩
        · exact Finset.mem_sdiff.mpr ⟨ho1N, hnot⟩
      have hne : z ≠ o₁ := fun h => hj23 (by rw [← hzi, ← ho1i, h])
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_pair hne, Finset.card_sdiff_of_subset hR_sub] at h1; omega
    by_cases hz_av : z ∉ (L₀[i₁.val]).walk.support
    · exact deg6_lift3_done hN_card hR_sub hR_ge5 hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 idx hidx_end
        hu₁R hyR ho1R hzN (by rw [hu₁i, hyi]; exact hij2)
        (by rw [hu₁i, ho1i]; exact hij3) (by rw [hyi, ho1i]; exact hj23)
        (fun h => hij2 (by rw [← hu₁i, ← hzi, h])) hzy
        (fun h => hj23 (by rw [← hzi, ← ho1i, h])) (by rw [hPeq]; exact hz_av)
    · push Not at hz_av
      have hnd_a' := hnd_a
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnd_a'
      have hz_ne1 : z ≠ (L₀[i₁.val]).fst := by rw [hP₁_ends.1]; exact Ne.symm hnd_a'.1.2.1
      have hz_ne2 : z ≠ (L₀[i₁.val]).snd := by rw [hP₁_ends.2]; exact Ne.symm hnd_a'.2.1.1
      have hsp := splitPathAtInternal_spec (L₀[i₁.val]) hz_av hz_ne1 hz_ne2
      have hy_notA : y ∉ (splitPathAtInternal (L₀[i₁.val]) hz_av hz_ne1 hz_ne2).1.walk.support :=
        fun hm => hy_av (hsp.2.2.2.2.2.2.1 y hm)
      have hy_notB : y ∉ (splitPathAtInternal (L₀[i₁.val]) hz_av hz_ne1 hz_ne2).2.walk.support :=
        fun hm => hy_av (hsp.2.2.2.2.2.2.2.1 y hm)
      have ho1_ne_z : o₁ ≠ z := Ne.symm hnd_a'.2.2.1.2.1
      have ho1_avoid : o₁ ∉ (splitPathAtInternal (L₀[i₁.val]) hz_av hz_ne1 hz_ne2).2.walk.support ∨
          o₁ ∉ (splitPathAtInternal (L₀[i₁.val]) hz_av hz_ne1 hz_ne2).1.walk.support := by
        by_contra hboth; push Not at hboth
        exact ho1_ne_z (hsp.2.2.2.2.2.2.2.2.1 o₁ hboth.2 hboth.1)
      have hmiss : R.card = 5 → z ∉ R ∨ y ∉ R ∨ o₁ ∉ R := fun _ => Or.inl hzR
      rcases ho1_avoid with ho1_notB | ho1_notA
      · obtain ⟨L, hdec, hec⟩ :=
          lift_k3_split hN_a hnd_a (Or.inl ⟨rfl, rfl⟩) hpd₀ hu₀ hv₀ i₁ j₂ j₃ hij2 hij3 hj23
            hP₁_ends (by rw [← hzi]; exact hidx_end z hzN)
            (by rw [← ho2i]; exact hidx_end o₂ ho2N) hz_av hy_notA ho1_notB
        exact ⟨L, wrap_three_three_lift (hN_a.trans perm_six_set_3) (perm_six_nodup_3 hnd_a)
          hR_sub hR_ge5 hmiss hN_ec1 hv_ec0 hdec hec⟩
      · obtain ⟨L, hdec, hec⟩ :=
          lift_k3_split hN_a hnd_a (Or.inr ⟨rfl, rfl⟩) hpd₀ hu₀ hv₀ i₁ j₂ j₃ hij2 hij3 hj23
            hP₁_ends (by rw [← hzi]; exact hidx_end z hzN)
            (by rw [← ho2i]; exact hidx_end o₂ ho2N) hz_av ho1_notA hy_notB
        exact ⟨L, wrap_three_three_lift (hN_a.trans perm_six_set_3) (perm_six_nodup_3 hnd_a)
          hR_sub hR_ge5 hmiss hN_ec1 hv_ec0 hdec hec⟩

/-- Free-variable dispatcher for `deg6_case_K3` (avoids `let` unfolding in 4-way `by_cases`). -/
private lemma deg6_case_K3_dispatch {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u₁ x₁ u₂ x₂ u₃ x₃ : V}
    (hN_card : (G.neighborFinset v).card = 6)
    (hN_six : G.neighborFinset v = {u₁, x₁, u₂, x₂, u₃, x₃})
    (hnd_six : ([u₁, x₁, u₂, x₂, u₃, x₃] : List V).Nodup)
    {R : Finset V} (hR_sub : R ⊆ G.neighborFinset v) (hR_ge5 : 5 ≤ R.card)
    (hu₁R : u₁ ∈ R) (hx₁R : x₁ ∈ R)
    {L₀ : List (PathPiece G)}
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv₀ : ∀ P ∈ L₀, v ∉ P.walk.support)
    (hN_ec1 : ∀ w ∈ G.neighborFinset v, endCount L₀ w = 1) (hv_ec0 : endCount L₀ v = 0)
    (idx : V → Fin L₀.length)
    (hidx_end : ∀ w ∈ G.neighborFinset v, w = (L₀[(idx w).val]).fst ∨ w = (L₀[(idx w).val]).snd)
    (i₁ i₂ i₃ : Fin L₀.length) (hi12 : i₁ ≠ i₂) (hi13 : i₁ ≠ i₃) (hi23 : i₂ ≠ i₃)
    (hP₁_ends : (L₀[i₁.val]).fst = u₁ ∧ (L₀[i₁.val]).snd = x₁)
    (hP₂_ends : (L₀[i₂.val]).fst = u₂ ∧ (L₀[i₂.val]).snd = x₂)
    (hP₃_ends : (L₀[i₃.val]).fst = u₃ ∧ (L₀[i₃.val]).snd = x₃)
    (hu₁i : idx u₁ = i₁)
    (hu₂N : u₂ ∈ G.neighborFinset v) (hx₂N : x₂ ∈ G.neighborFinset v)
    (hu₃N : u₃ ∈ G.neighborFinset v) (hx₃N : x₃ ∈ G.neighborFinset v)
    (hu₂i : idx u₂ = i₂) (hx₂i : idx x₂ = i₂) (hu₃i : idx u₃ = i₃) (hx₃i : idx x₃ = i₃) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      (endCount L v = 0 ∨ endCount L v = 2) ∧
      (∀ w ∈ G.neighborFinset v, endCount L w = 0 ∨ endCount L w = 2) ∧
      (∀ z : V, z ≠ v → z ∉ G.neighborFinset v → endCount L z = endCount L₀ z) ∧
      2 * (R ∩ evenSupport G L).card ≤ R.card := by
  have hnd' := hnd_six
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd'
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := hnd'
  by_cases hu₂_in : u₂ ∈ (L₀[i₁.val]).walk.support
  · by_cases hx₂_in : x₂ ∈ (L₀[i₁.val]).walk.support
    · by_cases hu₃_in : u₃ ∈ (L₀[i₁.val]).walk.support
      · by_cases hx₃_in : x₃ ∈ (L₀[i₁.val]).walk.support
        · exact k3_all_four_on_P1_case hN_six hnd_six hR_sub hR_ge5 hu₁R hx₁R
            hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 i₁ i₂ i₃ hi12 hi13 hi23
            hP₁_ends hP₂_ends hP₃_ends hu₂_in hx₂_in hu₃_in hx₃_in
        · have hN_p : G.neighborFinset v = {u₁, x₁, u₃, x₃, u₂, x₂} := by
            rw [hN_six]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
          exact deg6_k3_avoid_P1 hN_card hR_sub hR_ge5 hu₁R hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 idx hidx_end
            i₁ i₃ i₂ hi13 hi12 hi23.symm hP₁_ends hu₁i hu₃N hx₃N hu₂N hx₂N
            hu₃i hx₃i hu₂i hx₂i h56 h34 hN_p
            (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, not_false_eq_true, and_true]
                exact ⟨⟨h12, h15, h16, h13, h14⟩, ⟨h25, h26, h23, h24⟩, ⟨h56, Ne.symm h35, Ne.symm h45⟩,
                  ⟨Ne.symm h36, Ne.symm h46⟩, h34⟩)
            hx₃_in
      · have hN_p : G.neighborFinset v = {u₁, x₁, x₃, u₃, u₂, x₂} := by
          rw [hN_six]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
        exact deg6_k3_avoid_P1 hN_card hR_sub hR_ge5 hu₁R hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 idx hidx_end
          i₁ i₃ i₂ hi13 hi12 hi23.symm hP₁_ends hu₁i hx₃N hu₃N hu₂N hx₂N
          hx₃i hu₃i hu₂i hx₂i (Ne.symm h56) h34 hN_p
          (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true]
              exact ⟨⟨h12, h16, h15, h13, h14⟩, ⟨h26, h25, h23, h24⟩, ⟨Ne.symm h56, Ne.symm h36, Ne.symm h46⟩,
                ⟨Ne.symm h35, Ne.symm h45⟩, h34⟩)
          hu₃_in
    · exact deg6_k3_avoid_P1 hN_card hR_sub hR_ge5 hu₁R hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 idx hidx_end
        i₁ i₂ i₃ hi12 hi13 hi23 hP₁_ends hu₁i hu₂N hx₂N hu₃N hx₃N
        hu₂i hx₂i hu₃i hx₃i h34 h56 hN_six hnd_six hx₂_in
  · have hN_p : G.neighborFinset v = {u₁, x₁, x₂, u₂, u₃, x₃} := by
      rw [hN_six]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
    exact deg6_k3_avoid_P1 hN_card hR_sub hR_ge5 hu₁R hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 idx hidx_end
      i₁ i₂ i₃ hi12 hi13 hi23 hP₁_ends hu₁i hx₂N hu₂N hu₃N hx₃N
      hx₂i hu₂i hu₃i hx₃i (Ne.symm h34) h56 hN_p
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨h12, h14, h13, h15, h16⟩, ⟨h24, h23, h25, h26⟩, ⟨Ne.symm h34, h45, h46⟩, ⟨h35, h36⟩, h56⟩)
      hu₂_in

/-- Standalone helper for Case `R.card ∈ {5, 6}` and `img.card = 3`! -/
private lemma deg6_case_K3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (hN_card : (G.neighborFinset v).card = 6)
    {R : Finset V} (hR_sub : R ⊆ G.neighborFinset v) (hR_ge5 : 5 ≤ R.card)
    {L₀ : List (PathPiece G)}
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv₀ : ∀ P ∈ L₀, v ∉ P.walk.support)
    (hN_ec1 : ∀ w ∈ G.neighborFinset v, endCount L₀ w = 1) (hv_ec0 : endCount L₀ v = 0)
    (idx : V → Fin L₀.length)
    (hidx_end : ∀ w ∈ G.neighborFinset v, w = (L₀[(idx w).val]).fst ∨ w = (L₀[(idx w).val]).snd)
    (hfiber_le2 : ∀ i : Fin L₀.length, ((G.neighborFinset v).filter (fun w => idx w = i)).card ≤ 2)
    (himg3 : ((G.neighborFinset v).image idx).card = 3) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      (endCount L v = 0 ∨ endCount L v = 2) ∧
      (∀ w ∈ G.neighborFinset v, endCount L w = 0 ∨ endCount L w = 2) ∧
      (∀ z : V, z ≠ v → z ∉ G.neighborFinset v → endCount L z = endCount L₀ z) ∧
      2 * (R ∩ evenSupport G L).card ≤ R.card := by
  let N := G.neighborFinset v
  change N.card = 6 at hN_card
  let img := N.image idx
  obtain ⟨j₁, j₂, j₃, himg_eq, hnd_j⟩ := card_three_decomp himg3
  change img = {j₁, j₂, j₃} at himg_eq
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd_j
  obtain ⟨⟨hj12, hj13⟩, hj23⟩ := hnd_j
  have hfib_eq2 : ∀ j ∈ img, (N.filter (fun w => idx w = j)).card = 2 := by
    have hsum : N.card = ∑ i ∈ img, (N.filter (fun w => idx w = i)).card := by
      simpa [img] using Finset.card_eq_sum_card_fiberwise (f := idx) (s := N) (t := img)
        (fun w hw => Finset.mem_image_of_mem idx hw)
    rw [himg_eq, Finset.sum_insert (by simp [hj12, hj13]), Finset.sum_insert (by simp [hj23]),
      Finset.sum_singleton] at hsum
    have f1 := hfiber_le2 j₁; have f2 := hfiber_le2 j₂; have f3 := hfiber_le2 j₃
    dsimp only [N] at hsum hN_card
    intro j hj; rw [himg_eq] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    dsimp only [N]; rcases hj with rfl | rfl | rfl <;> omega
  have hfib_ends : ∀ j ∈ img,
      (L₀[j.val]).fst ∈ N ∧ (L₀[j.val]).snd ∈ N ∧
      idx (L₀[j.val]).fst = j ∧ idx (L₀[j.val]).snd = j := by
    intro j hj
    have hsub : N.filter (fun w => idx w = j) ⊆ {(L₀[j.val]).fst, (L₀[j.val]).snd} := by
      intro w hw; simp only [Finset.mem_filter] at hw
      have he := hidx_end w hw.1; simp only [hw.2] at he; simp [he]
    have hcard_eq : (N.filter (fun w => idx w = j)).card = ({(L₀[j.val]).fst, (L₀[j.val]).snd} : Finset V).card := by
      rw [hfib_eq2 j hj, Finset.card_pair (L₀[j.val]).ne_ends]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have h1 : (L₀[j.val]).fst ∈ N.filter (fun w => idx w = j) := by rw [heq]; simp
    have h2 : (L₀[j.val]).snd ∈ N.filter (fun w => idx w = j) := by rw [heq]; simp
    simp only [Finset.mem_filter] at h1 h2
    exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  have hex_full_pair : ∃ i₁ i₂ i₃ : Fin L₀.length,
      i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ img = {i₁, i₂, i₃} ∧
      (L₀[i₁.val]).fst ∈ R ∧ (L₀[i₁.val]).snd ∈ R := by
    have h1 := hfib_ends j₁ (by rw [himg_eq]; simp)
    have h2 := hfib_ends j₂ (by rw [himg_eq]; simp)
    by_cases hp1 : (L₀[j₁.val]).fst ∈ R ∧ (L₀[j₁.val]).snd ∈ R
    · exact ⟨j₁, j₂, j₃, hj12, hj13, hj23, himg_eq, hp1.1, hp1.2⟩
    · by_cases hp2 : (L₀[j₂.val]).fst ∈ R ∧ (L₀[j₂.val]).snd ∈ R
      · refine ⟨j₂, j₁, j₃, Ne.symm hj12, hj23, hj13, ?_, hp2.1, hp2.2⟩
        rw [himg_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl) <;> simp only [true_or, or_true])
      · have hnot1 : ∃ a ∈ N \ R, idx a = j₁ := by
          by_cases ha : (L₀[j₁.val]).fst ∈ R
          · exact ⟨(L₀[j₁.val]).snd, Finset.mem_sdiff.mpr ⟨h1.2.1, fun hb => hp1 ⟨ha, hb⟩⟩, h1.2.2.2⟩
          · exact ⟨(L₀[j₁.val]).fst, Finset.mem_sdiff.mpr ⟨h1.1, ha⟩, h1.2.2.1⟩
        have hnot2 : ∃ b ∈ N \ R, idx b = j₂ := by
          by_cases ha : (L₀[j₂.val]).fst ∈ R
          · exact ⟨(L₀[j₂.val]).snd, Finset.mem_sdiff.mpr ⟨h2.2.1, fun hb => hp2 ⟨ha, hb⟩⟩, h2.2.2.2⟩
          · exact ⟨(L₀[j₂.val]).fst, Finset.mem_sdiff.mpr ⟨h2.1, ha⟩, h2.2.2.1⟩
        rcases hnot1 with ⟨a, ha, hai⟩
        rcases hnot2 with ⟨b, hb, hbi⟩
        have hab : a ≠ b := fun h => hj12 (by rw [← hai, ← hbi, h])
        have hsub : ({a, b} : Finset V) ⊆ N \ R := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact ha
          · exact hb
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hab, Finset.card_sdiff_of_subset hR_sub] at hle
        dsimp only [N] at hN_card; omega
  obtain ⟨i₁, i₂, i₃, hi12, hi13, hi23, himg_i, hu₁R, hx₁R⟩ := hex_full_pair
  let u₁ := (L₀[i₁.val]).fst; let x₁ := (L₀[i₁.val]).snd
  let u₂ := (L₀[i₂.val]).fst; let x₂ := (L₀[i₂.val]).snd
  let u₃ := (L₀[i₃.val]).fst; let x₃ := (L₀[i₃.val]).snd
  have hf1 := hfib_ends i₁ (by rw [himg_i]; simp)
  have hf2 := hfib_ends i₂ (by rw [himg_i]; simp)
  have hf3 := hfib_ends i₃ (by rw [himg_i]; simp)
  have hN_six : N = {u₁, x₁, u₂, x₂, u₃, x₃} := by
    ext w; constructor
    · intro hw
      have hiw : idx w ∈ img := Finset.mem_image_of_mem idx hw
      rw [himg_i] at hiw; simp only [Finset.mem_insert, Finset.mem_singleton] at hiw
      have he := hidx_end w hw
      rcases hiw with h | h | h <;> simp only [h] at he <;>
        (simp only [Finset.mem_insert, Finset.mem_singleton]; rcases he with h1 | h1 <;> rw [h1] <;> simp [u₁, x₁, u₂, x₂, u₃, x₃])
    · intro hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hf1.1
      · exact hf1.2.1
      · exact hf2.1
      · exact hf2.2.1
      · exact hf3.1
      · exact hf3.2.1
  have h12 : u₁ ≠ x₁ := (L₀[i₁.val]).ne_ends
  have h34 : u₂ ≠ x₂ := (L₀[i₂.val]).ne_ends
  have h56 : u₃ ≠ x₃ := (L₀[i₃.val]).ne_ends
  have hdif : ∀ {a b : V}, idx a ≠ idx b → a ≠ b := fun h heq => h (congrArg idx heq)
  have h13 : u₁ ≠ u₂ := hdif (by rw [hf1.2.2.1, hf2.2.2.1]; exact hi12)
  have h14 : u₁ ≠ x₂ := hdif (by rw [hf1.2.2.1, hf2.2.2.2]; exact hi12)
  have h15 : u₁ ≠ u₃ := hdif (by rw [hf1.2.2.1, hf3.2.2.1]; exact hi13)
  have h16 : u₁ ≠ x₃ := hdif (by rw [hf1.2.2.1, hf3.2.2.2]; exact hi13)
  have h23 : x₁ ≠ u₂ := hdif (by rw [hf1.2.2.2, hf2.2.2.1]; exact hi12)
  have h24 : x₁ ≠ x₂ := hdif (by rw [hf1.2.2.2, hf2.2.2.2]; exact hi12)
  have h25 : x₁ ≠ u₃ := hdif (by rw [hf1.2.2.2, hf3.2.2.1]; exact hi13)
  have h26 : x₁ ≠ x₃ := hdif (by rw [hf1.2.2.2, hf3.2.2.2]; exact hi13)
  have h35 : u₂ ≠ u₃ := hdif (by rw [hf2.2.2.1, hf3.2.2.1]; exact hi23)
  have h36 : u₂ ≠ x₃ := hdif (by rw [hf2.2.2.1, hf3.2.2.2]; exact hi23)
  have h45 : x₂ ≠ u₃ := hdif (by rw [hf2.2.2.2, hf3.2.2.1]; exact hi23)
  have h46 : x₂ ≠ x₃ := hdif (by rw [hf2.2.2.2, hf3.2.2.2]; exact hi23)
  have hnd_six : ([u₁, x₁, u₂, x₂, u₃, x₃] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩
  exact deg6_case_K3_dispatch hN_card hN_six hnd_six hR_sub hR_ge5 hu₁R hx₁R
    hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 idx hidx_end i₁ i₂ i₃ hi12 hi13 hi23
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hf1.2.2.1 hf2.1 hf2.2.1 hf3.1 hf3.2.1
    hf2.2.2.1 hf2.2.2.2 hf3.2.2.1 hf3.2.2.2

/-- Standalone helper for Case `R.card ∈ {5, 6}` and `4 ≤ img.card`! -/
private lemma deg6_case_Kge4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (hN_card : (G.neighborFinset v).card = 6)
    {R : Finset V} (hR_sub : R ⊆ G.neighborFinset v) (hR_ge5 : 5 ≤ R.card)
    {L_H : List (PathPiece (deleteVertexEdges G v))}
    (hpd_H : PairwiseEdgeDisj L_H)
    (hN_deg_le5 : ∀ w ∈ G.neighborFinset v, (deleteVertexEdges G v).degree w ≤ 5)
    {L₀ : List (PathPiece G)}
    (hL0_len : L₀.length = L_H.length)
    (hL0_get : ∀ i : Fin L₀.length,
      (L₀[i.val]).fst = (L_H[i.val]'(hL0_len ▸ i.isLt)).fst ∧
      (L₀[i.val]).snd = (L_H[i.val]'(hL0_len ▸ i.isLt)).snd ∧
      (L₀[i.val]).walk.support = (L_H[i.val]'(hL0_len ▸ i.isLt)).walk.support)
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv₀ : ∀ P ∈ L₀, v ∉ P.walk.support)
    (hN_ec1 : ∀ w ∈ G.neighborFinset v, endCount L₀ w = 1) (hv_ec0 : endCount L₀ v = 0)
    (idx : V → Fin L₀.length)
    (hidx_end : ∀ w ∈ G.neighborFinset v, w = (L₀[(idx w).val]).fst ∨ w = (L₀[(idx w).val]).snd)
    (hidx_uniq : ∀ w ∈ G.neighborFinset v, ∀ j : Fin L₀.length, j ≠ idx w →
      w ≠ (L₀[j.val]).fst ∧ w ≠ (L₀[j.val]).snd)
    (himg4 : 4 ≤ ((G.neighborFinset v).image idx).card) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      (endCount L v = 0 ∨ endCount L v = 2) ∧
      (∀ w ∈ G.neighborFinset v, endCount L w = 0 ∨ endCount L w = 2) ∧
      (∀ z : V, z ≠ v → z ∉ G.neighborFinset v → endCount L z = endCount L₀ z) ∧
      2 * (R ∩ evenSupport G L).card ≤ R.card := by
  let N := G.neighborFinset v
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq himg4
  obtain ⟨j₁, j₂, j₃, j₄, hT4, hndT⟩ := card_four_decomp hT_card
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hndT
  obtain ⟨⟨hj12, hj13, hj14⟩, ⟨hj23, hj24⟩, hj34⟩ := hndT
  have hrep : ∀ j ∈ T, ∃ w ∈ N, idx w = j := fun j hj => Finset.mem_image.mp (hT_sub hj)
  obtain ⟨a₁, ha₁N, ha₁i⟩ := hrep j₁ (by rw [hT4]; simp)
  obtain ⟨a₂, ha₂N, ha₂i⟩ := hrep j₂ (by rw [hT4]; simp)
  obtain ⟨a₃, ha₃N, ha₃i⟩ := hrep j₃ (by rw [hT4]; simp)
  obtain ⟨a₄, ha₄N, ha₄i⟩ := hrep j₄ (by rw [hT4]; simp)
  have hpair : ∀ {x y : V}, x ∈ N → y ∈ N → idx x ≠ idx y → ¬ (x ∉ R ∧ y ∉ R) := by
    intro x y hxN hyN hixy ⟨hxR, hyR⟩
    have hxy : x ≠ y := fun h => hixy (congrArg idx h)
    have hsub : ({x, y} : Finset V) ⊆ N \ R := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨‹_›, ‹_›⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_pair hxy, Finset.card_sdiff_of_subset hR_sub] at h1; omega
  have hex_3R1N : ∃ u₁ u₂ u₃ x₁ : V,
      u₁ ∈ R ∧ u₂ ∈ R ∧ u₃ ∈ R ∧ x₁ ∈ N ∧
      idx u₁ ≠ idx u₂ ∧ idx u₁ ≠ idx u₃ ∧ idx u₁ ≠ idx x₁ ∧
      idx u₂ ≠ idx u₃ ∧ idx u₂ ≠ idx x₁ ∧ idx u₃ ≠ idx x₁ := by
    by_cases h1 : a₁ ∈ R
    · by_cases h2 : a₂ ∈ R
      · by_cases h3 : a₃ ∈ R
        · exact ⟨a₁, a₂, a₃, a₄, h1, h2, h3, ha₄N, by rw [ha₁i, ha₂i]; exact hj12,
            by rw [ha₁i, ha₃i]; exact hj13, by rw [ha₁i, ha₄i]; exact hj14,
            by rw [ha₂i, ha₃i]; exact hj23, by rw [ha₂i, ha₄i]; exact hj24,
            by rw [ha₃i, ha₄i]; exact hj34⟩
        · have h4 : a₄ ∈ R := by by_contra h4; exact hpair ha₃N ha₄N (by rw [ha₃i, ha₄i]; exact hj34) ⟨h3, h4⟩
          exact ⟨a₁, a₂, a₄, a₃, h1, h2, h4, ha₃N, by rw [ha₁i, ha₂i]; exact hj12,
            by rw [ha₁i, ha₄i]; exact hj14, by rw [ha₁i, ha₃i]; exact hj13,
            by rw [ha₂i, ha₄i]; exact hj24, by rw [ha₂i, ha₃i]; exact hj23,
            by rw [ha₄i, ha₃i]; exact Ne.symm hj34⟩
      · have h3 : a₃ ∈ R := by by_contra h3; exact hpair ha₂N ha₃N (by rw [ha₂i, ha₃i]; exact hj23) ⟨h2, h3⟩
        have h4 : a₄ ∈ R := by by_contra h4; exact hpair ha₂N ha₄N (by rw [ha₂i, ha₄i]; exact hj24) ⟨h2, h4⟩
        exact ⟨a₁, a₃, a₄, a₂, h1, h3, h4, ha₂N, by rw [ha₁i, ha₃i]; exact hj13,
          by rw [ha₁i, ha₄i]; exact hj14, by rw [ha₁i, ha₂i]; exact hj12,
          by rw [ha₃i, ha₄i]; exact hj34, by rw [ha₃i, ha₂i]; exact Ne.symm hj23,
          by rw [ha₄i, ha₂i]; exact Ne.symm hj24⟩
    · have h2 : a₂ ∈ R := by by_contra h2; exact hpair ha₁N ha₂N (by rw [ha₁i, ha₂i]; exact hj12) ⟨h1, h2⟩
      have h3 : a₃ ∈ R := by by_contra h3; exact hpair ha₁N ha₃N (by rw [ha₁i, ha₃i]; exact hj13) ⟨h1, h3⟩
      have h4 : a₄ ∈ R := by by_contra h4; exact hpair ha₁N ha₄N (by rw [ha₁i, ha₄i]; exact hj14) ⟨h1, h4⟩
      exact ⟨a₂, a₃, a₄, a₁, h2, h3, h4, ha₁N, by rw [ha₂i, ha₃i]; exact hj23,
        by rw [ha₂i, ha₄i]; exact hj24, by rw [ha₂i, ha₁i]; exact Ne.symm hj12,
        by rw [ha₃i, ha₄i]; exact hj34, by rw [ha₃i, ha₁i]; exact Ne.symm hj13,
        by rw [ha₄i, ha₁i]; exact Ne.symm hj14⟩
  obtain ⟨u₁, u₂, u₃, x₁, hu₁R, hu₂R, hu₃R, hx₁N, h12i, h13i, h14i, h23i, h24i, h34i⟩ := hex_3R1N
  let k₁ : Fin L_H.length := ⟨(idx u₁).val, hL0_len ▸ (idx u₁).isLt⟩
  let k₂ : Fin L_H.length := ⟨(idx u₂).val, hL0_len ▸ (idx u₂).isLt⟩
  let k₃ : Fin L_H.length := ⟨(idx u₃).val, hL0_len ▸ (idx u₃).isLt⟩
  let k₄ : Fin L_H.length := ⟨(idx x₁).val, hL0_len ▸ (idx x₁).isLt⟩
  have hx4_H : x₁ = (L_H[k₄.val]).fst ∨ x₁ = (L_H[k₄.val]).snd := by
    have hg := hL0_get (idx x₁); rw [← hg.1, ← hg.2.1]; exact hidx_end x₁ hx₁N
  have hx1_H : x₁ ≠ (L_H[k₁.val]).fst ∧ x₁ ≠ (L_H[k₁.val]).snd := by
    have hg := hL0_get (idx u₁); rw [← hg.1, ← hg.2.1]; exact hidx_uniq x₁ hx₁N (idx u₁) h14i
  have hx2_H : x₁ ≠ (L_H[k₂.val]).fst ∧ x₁ ≠ (L_H[k₂.val]).snd := by
    have hg := hL0_get (idx u₂); rw [← hg.1, ← hg.2.1]; exact hidx_uniq x₁ hx₁N (idx u₂) h24i
  have hx3_H : x₁ ≠ (L_H[k₃.val]).fst ∧ x₁ ≠ (L_H[k₃.val]).snd := by
    have hg := hL0_get (idx u₃); rw [← hg.1, ← hg.2.1]; exact hidx_uniq x₁ hx₁N (idx u₃) h34i
  have hav := exists_avoiding_of_deg_le_five hpd_H
    (fun h => h12i (Fin.ext (by simpa [k₁, k₂] using congrArg Fin.val h)))
    (fun h => h13i (Fin.ext (by simpa [k₁, k₃] using congrArg Fin.val h)))
    (fun h => h14i (Fin.ext (by simpa [k₁, k₄] using congrArg Fin.val h)))
    (fun h => h23i (Fin.ext (by simpa [k₂, k₃] using congrArg Fin.val h)))
    (fun h => h24i (Fin.ext (by simpa [k₂, k₄] using congrArg Fin.val h)))
    (fun h => h34i (Fin.ext (by simpa [k₃, k₄] using congrArg Fin.val h)))
    (hN_deg_le5 x₁ hx₁N) hx4_H hx1_H hx2_H hx3_H
  have hx1_ne : x₁ ≠ u₁ ∧ x₁ ≠ u₂ ∧ x₁ ≠ u₃ :=
    ⟨fun h => h14i (congrArg idx h.symm), fun h => h24i (congrArg idx h.symm),
      fun h => h34i (congrArg idx h.symm)⟩
  rcases hav with hav1 | hav2 | hav3
  · exact deg6_lift3_done hN_card hR_sub hR_ge5 hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 idx hidx_end
      hu₁R hu₂R hu₃R hx₁N h12i h13i h23i hx1_ne.1 hx1_ne.2.1 hx1_ne.2.2
      (by rw [(hL0_get (idx u₁)).2.2]; exact hav1)
  · exact deg6_lift3_done hN_card hR_sub hR_ge5 hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 idx hidx_end
      hu₂R hu₁R hu₃R hx₁N h12i.symm h23i h13i hx1_ne.2.1 hx1_ne.1 hx1_ne.2.2
      (by rw [(hL0_get (idx u₂)).2.2]; exact hav2)
  · exact deg6_lift3_done hN_card hR_sub hR_ge5 hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 idx hidx_end
      hu₃R hu₁R hu₂R hx₁N h13i.symm h23i.symm h12i hx1_ne.2.2 hx1_ne.1 hx1_ne.2.1
      (by rw [(hL0_get (idx u₃)).2.2]; exact hav3)

/-- **Book Proof #8 (`halfClean_deg6_allEven_notB0` — Breakthrough `Δ = 6` `HalfClean` Lift!):**
Let `G` have `Δ(G) ≤ 6`, `v : V` with `G.degree v = 6`, all 6 neighbors of `v` of even degree
in `G`, and `B₀ ⊆ evenVerts G` with `v ∉ B₀`.
Then ANY clean decomposition of `deleteVertexEdges G v` satisfying the `HalfClean` bound on
`B₀ \ G.neighborFinset v` **UNCONDITIONALLY** lifts to a clean decomposition of `G` satisfying
`2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card` (ZERO exceptions)! -/
theorem halfClean_deg6_allEven_notB0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : ∀ w : V, G.degree w ≤ 6)
    {v : V} (hdv : G.degree v = 6)
    (hall_ev : ∀ u : V, G.Adj v u → Even (G.degree u))
    {B₀ : Finset V} (hv_notB0 : v ∉ B₀)
    (hH : ∃ L_H : List (PathPiece (deleteVertexEdges G v)),
      IsCleanDecomp (deleteVertexEdges G v) L_H ∧
      2 * ((B₀ \ G.neighborFinset v) ∩ evenSupport (deleteVertexEdges G v) L_H).card ≤
        (B₀ \ G.neighborFinset v).card) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  classical
  obtain ⟨L_H, hclean_H, hhalf_H⟩ := hH
  let H := deleteVertexEdges G v
  have hle : H ≤ G := deleteVertexEdges_le G v
  let L₀ : List (PathPiece G) := L_H.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hpd₀ : PairwiseEdgeDisj L₀ := hclean_H.1.1.map _ _
  have hend₀ : ∀ z : V, endCount L₀ z = endCount L_H z :=
    fun z => endCount_map_apply (homLe hle) (homLe_injective hle) L_H z
  have hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e} := by
    rw [edgeUnion_map, hclean_H.1.2, deleteVertexEdges, delEdges_edgeSet]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      have heq : Sym2.map (homLe hle) e₀ = e₀ := by
        induction e₀ using Sym2.ind with | _ a b => rfl
      rwa [heq]
    · intro he
      exact ⟨e, he, by induction e using Sym2.ind with | _ a b => rfl⟩
  have hv₀ : ∀ P ∈ L₀, v ∉ P.walk.support := by
    intro P hP
    rw [List.mem_map] at hP
    rcases hP with ⟨Q, _, rfl⟩
    have hns := not_mem_support_of_deleteVertexEdges Q
    simpa [PathPiece.map, Walk.support_map, homLe] using hns
  have hL0_len : L₀.length = L_H.length := List.length_map _
  have hL0_get : ∀ (i : Fin L₀.length),
      (L₀[i.val]).fst = (L_H[i.val]'(hL0_len ▸ i.isLt)).fst ∧
      (L₀[i.val]).snd = (L_H[i.val]'(hL0_len ▸ i.isLt)).snd ∧
      (L₀[i.val]).walk.support = (L_H[i.val]'(hL0_len ▸ i.isLt)).walk.support := by
    intro i
    have hg : L₀[i.val] = (L_H[i.val]'(hL0_len ▸ i.isLt)).map (homLe hle) (homLe_injective hle) :=
      List.getElem_map (f := PathPiece.map (homLe hle) (homLe_injective hle))
    rw [hg]
    refine ⟨rfl, rfl, ?_⟩
    change ((L_H[i.val]'(hL0_len ▸ i.isLt)).walk.map (homLe hle)).support = _
    rw [Walk.support_map]
    simp [homLe]
  let N := G.neighborFinset v
  have hN_card : N.card = 6 := by rw [G.card_neighborFinset_eq_degree]; exact hdv
  have hv_notN : v ∉ N := G.notMem_neighborFinset_self v
  have hv_ec0 : endCount L₀ v = 0 := by
    rw [endCount, List.countP_eq_zero]
    intro P hP; simp only [decide_eq_true_eq, not_or]
    have hvP := hv₀ P hP
    exact ⟨fun h => hvP (h ▸ Walk.start_mem_support P.walk),
      fun h => hvP (h ▸ Walk.end_mem_support P.walk)⟩
  have hN_deg_le5 : ∀ w ∈ N, H.degree w ≤ 5 := by
    intro w hw
    have hadj := (mem_neighborFinset G v w).mp hw
    have hd := deleteVertexEdges_degree_adj G hadj
    have h6 := hΔ w
    change H.degree w + 1 = G.degree w at hd; omega
  have hN_ec1 : ∀ w ∈ N, endCount L₀ w = 1 := by
    intro w hw
    have hadj := (mem_neighborFinset G v w).mp hw
    have hd := deleteVertexEdges_degree_adj G hadj
    change H.degree w + 1 = G.degree w at hd
    have hodd : Odd (H.degree w) := by rcases hall_ev w hadj with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    rw [hend₀ w]; exact hclean_H.2.1 w hodd
  have hex_idx : ∀ w : V, w ∈ N → ∃ i : Fin L₀.length,
      (w = (L₀[i.val]).fst ∨ w = (L₀[i.val]).snd) ∧
      ∀ j : Fin L₀.length, j ≠ i → w ≠ (L₀[j.val]).fst ∧ w ≠ (L₀[j.val]).snd := by
    intro w hw
    have he1 := hN_ec1 w hw
    have hpos : 0 < L₀.countP (fun P => decide (w = P.fst ∨ w = P.snd)) := by
      unfold endCount at he1; omega
    obtain ⟨P, hPL, hPw⟩ := List.countP_pos_iff.mp hpos
    rw [List.mem_iff_getElem] at hPL
    rcases hPL with ⟨i, hi, rfl⟩
    refine ⟨⟨i, hi⟩, of_decide_eq_true hPw, fun j hji => ?_⟩
    by_contra hnot; push Not at hnot
    have hj_or : w = (L₀[j.val]).fst ∨ w = (L₀[j.val]).snd := by
      by_cases h1 : w = (L₀[j.val]).fst; exact Or.inl h1; exact Or.inr (hnot h1)
    have hge2 := two_le_countP_of_two_indices L₀ (fun Q => decide (w = Q.fst ∨ w = Q.snd))
      ⟨i, hi⟩ j (Ne.symm hji) hPw (decide_eq_true hj_or)
    unfold endCount at he1; omega
  have hL0_pos : 0 < L₀.length := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < N.card by omega)
    obtain ⟨i, _⟩ := hex_idx w hw
    exact Nat.pos_of_ne_zero (fun h0 => by have := i.isLt; omega)
  let idx : V → Fin L₀.length := fun w =>
    if hw : w ∈ N then (hex_idx w hw).choose else ⟨0, hL0_pos⟩
  have hidx_end : ∀ w ∈ N, w = (L₀[(idx w).val]).fst ∨ w = (L₀[(idx w).val]).snd := by
    intro w hw; simp only [idx, dif_pos hw]; exact (hex_idx w hw).choose_spec.1
  have hidx_uniq : ∀ w ∈ N, ∀ j : Fin L₀.length, j ≠ idx w →
      w ≠ (L₀[j.val]).fst ∧ w ≠ (L₀[j.val]).snd := by
    intro w hw; simp only [idx, dif_pos hw]; exact (hex_idx w hw).choose_spec.2
  have hfiber_le2 : ∀ i : Fin L₀.length, (N.filter (fun w => idx w = i)).card ≤ 2 := by
    intro i
    have hsub : N.filter (fun w => idx w = i) ⊆ {(L₀[i.val]).fst, (L₀[i.val]).snd} := by
      intro w hw; simp only [Finset.mem_filter] at hw
      have he := hidx_end w hw.1; simp only [hw.2] at he; simp [he]
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  let R := B₀ ∩ N
  have hR_sub : R ⊆ N := Finset.inter_subset_right
  have hdone : ∀ (L : List (PathPiece G)),
      IsPathListDecomp G L →
      (endCount L v = 0 ∨ endCount L v = 2) →
      (∀ w ∈ N, endCount L w = 0 ∨ endCount L w = 2) →
      (∀ z : V, z ≠ v → z ∉ N → endCount L z = endCount L₀ z) →
      2 * (R ∩ evenSupport G L).card ≤ R.card →
      ∃ L' : List (PathPiece G), IsCleanDecomp G L' ∧ 2 * (B₀ ∩ evenSupport G L').card ≤ B₀.card :=
    fun L hdec hv_ec hN_ec hout_ec hR_half =>
      ⟨L, finish_deg6_lift hdv hall_ev hv_notB0 hclean_H hhalf_H hdec hv_ec hN_ec
        (fun z hzv hzN => (hout_ec z hzv hzN).trans (hend₀ z)) hR_half⟩
  -- Case 1: `R.card = 0`!
  by_cases hR0 : R.card = 0
  · obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, hN6, hnd6⟩ := card_six_decomp hN_card
    obtain ⟨L, hdec, hec⟩ := lift_r0 hN6 hnd6 hpd₀ hu₀
    refine hdone L hdec ?_ ?_ ?_ ?_
    · left; have := hec v; rw [← hN6] at this; simp [hv_notN, hv_ec0] at this; omega
    · intro w hw; right; have := hec w; rw [← hN6] at this; simp [hw, hN_ec1 w hw] at this; omega
    · intro z _ hzN; have := hec z; rw [← hN6] at this; simp [hzN] at this; omega
    · have hRe : R = ∅ := Finset.card_eq_zero.mp hR0; simp [hRe]
  -- Case 2: `R.card ∈ {1, 2}`!
  by_cases hR12 : R.card ≤ 2
  · obtain ⟨w₁, hw₁R⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
    have hw₁N : w₁ ∈ N := hR_sub hw₁R
    have hc5 : (N.erase w₁).card = 5 := by have := Finset.card_erase_add_one hw₁N; omega
    obtain ⟨w₂, w₃, w₄, w₅, w₆, hN5, hnd5⟩ := card_five_decomp hc5
    have hw₁_not : w₁ ∉ ([w₂, w₃, w₄, w₅, w₆] : List V) := fun hm =>
      (Finset.notMem_erase w₁ N) (by rw [hN5]; simpa using hm)
    have hN6 : N = {w₁, w₂, w₃, w₄, w₅, w₆} := by rw [← Finset.insert_erase hw₁N, hN5]
    have hnd6 : ([w₁, w₂, w₃, w₄, w₅, w₆] : List V).Nodup := List.nodup_cons.mpr ⟨hw₁_not, hnd5⟩
    obtain ⟨L, hdec, hec⟩ := lift_r12 hN6 hnd6 hpd₀ hu₀ hv₀ (idx w₁) (hidx_end w₁ hw₁N)
    refine hdone L hdec ?_ ?_ ?_ ?_
    · right; have h := hec v
      have hv1 : v ≠ w₁ := fun heq => hv_notN (heq ▸ hw₁N)
      have hv5 : v ∉ ({w₂, w₃, w₄, w₅, w₆} : Finset V) := fun hm => hv_notN (Finset.mem_of_mem_erase (hN5 ▸ hm))
      simp [hv1, hv5, hv_ec0] at h; omega
    · intro w hw
      have hwv : w ≠ v := fun heq => hv_notN (heq ▸ hw)
      have h := hec w; have h1 := hN_ec1 w hw
      by_cases hww1 : w = w₁
      · rw [hww1] at hwv h ⊢
        have hnot5 : w₁ ∉ ({w₂, w₃, w₄, w₅, w₆} : Finset V) := fun hm =>
          (Finset.notMem_erase w₁ N) (hN5 ▸ hm)
        simp [hnot5, hwv, hN_ec1 w₁ hw₁N] at h; left; omega
      · have h5 : w ∈ ({w₂, w₃, w₄, w₅, w₆} : Finset V) := hN5 ▸ Finset.mem_erase.mpr ⟨hww1, hw⟩
        simp [hww1, h5, hwv, h1] at h; right; omega
    · intro z hzv hzN; have h := hec z
      have hz1 : z ≠ w₁ := fun heq => hzN (heq ▸ hw₁N)
      have hz5 : z ∉ ({w₂, w₃, w₄, w₅, w₆} : Finset V) := fun hm => hzN (Finset.mem_of_mem_erase (hN5 ▸ hm))
      simp [hz1, hz5, hzv] at h; omega
    · have hw₁_notS : w₁ ∉ evenSupport G L := by
        intro hm; have h2 := (mem_evenSupport.mp hm).2; have h := hec w₁
        have hwv : w₁ ≠ v := fun heq => hv_notN (heq ▸ hw₁N)
        have hnot5 : w₁ ∉ ({w₂, w₃, w₄, w₅, w₆} : Finset V) := fun hm => (Finset.notMem_erase w₁ N) (hN5 ▸ hm)
        simp [hwv, hnot5, hN_ec1 w₁ hw₁N] at h; omega
      have hsub : R ∩ evenSupport G L ⊆ R.erase w₁ := fun z hz => by
        simp only [Finset.mem_inter, Finset.mem_erase] at hz ⊢
        exact ⟨fun heq => hw₁_notS (heq ▸ hz.2), hz.1⟩
      have h1 := Finset.card_le_card hsub; have h2 := Finset.card_erase_add_one hw₁R; omega
  -- Case 3: `R.card ∈ {3, 4}`!
  by_cases hR34 : R.card ≤ 4
  · have hex2 : ∃ w₁ ∈ R, ∃ w₂ ∈ R, idx w₁ ≠ idx w₂ := by
      obtain ⟨w₁, hw₁R⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
      by_contra hnot; push Not at hnot
      have hsub : R ⊆ N.filter (fun w => idx w = idx w₁) := fun w hw => by
        simp only [Finset.mem_filter]; exact ⟨hR_sub hw, (hnot w₁ hw₁R w hw).symm⟩
      have h1 := Finset.card_le_card hsub; have h2 := hfiber_le2 (idx w₁); omega
    obtain ⟨w₁, hw₁R, w₂, hw₂R, hidx12⟩ := hex2
    have hw₁N : w₁ ∈ N := hR_sub hw₁R; have hw₂N : w₂ ∈ N := hR_sub hw₂R
    have hw12 : w₁ ≠ w₂ := fun h => hidx12 (congrArg idx h)
    have hc4 : ((N.erase w₁).erase w₂).card = 4 := by
      have h1 := Finset.card_erase_add_one hw₁N
      have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hw12.symm, hw₂N⟩); omega
    obtain ⟨w₃, w₄, w₅, w₆, hN4, hnd4⟩ := card_four_decomp hc4
    have hw₂_not : w₂ ∉ ([w₃, w₄, w₅, w₆] : List V) := fun hm =>
      (Finset.notMem_erase w₂ (N.erase w₁)) (by rw [hN4]; simpa using hm)
    have hw₁_not : w₁ ∉ ([w₂, w₃, w₄, w₅, w₆] : List V) := by
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hw12 rfl
      · exact (Finset.notMem_erase w₁ N) (Finset.mem_of_mem_erase (by rw [hN4]; simpa using hm'))
    have hN6 : N = {w₁, w₂, w₃, w₄, w₅, w₆} := by
      rw [← Finset.insert_erase hw₁N, ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hw12.symm, hw₂N⟩), hN4]
    have hnd6 : ([w₁, w₂, w₃, w₄, w₅, w₆] : List V).Nodup :=
      List.nodup_cons.mpr ⟨hw₁_not, List.nodup_cons.mpr ⟨hw₂_not, hnd4⟩⟩
    obtain ⟨L, hdec, hec⟩ :=
      lift_r34 hN6 hnd6 hpd₀ hu₀ hv₀ (idx w₁) (idx w₂) hidx12 (hidx_end w₁ hw₁N) (hidx_end w₂ hw₂N)
    have hdisj24 : ∀ x ∈ ({w₁, w₂} : Finset V), x ∉ ({w₃, w₄, w₅, w₆} : Finset V) := by
      intro x hx hm; have hm' := hN4 ▸ hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Finset.notMem_erase x N) (Finset.mem_of_mem_erase hm')
      · exact (Finset.notMem_erase x (N.erase w₁)) hm'
    refine hdone L hdec ?_ ?_ ?_ ?_
    · right; have h := hec v
      have hv12 : v ∉ ({w₁, w₂} : Finset V) := fun hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> exact hv_notN ‹_›
      have hv4 : v ∉ ({w₃, w₄, w₅, w₆} : Finset V) := fun hm =>
        hv_notN (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hN4 ▸ hm)))
      simp [hv12, hv4, hv_ec0] at h; omega
    · intro w hw
      have hwv : w ≠ v := fun heq => hv_notN (heq ▸ hw)
      have h := hec w; have h1 := hN_ec1 w hw
      by_cases h12m : w ∈ ({w₁, w₂} : Finset V)
      · simp [h12m, hdisj24 w h12m, hwv, h1] at h; left; omega
      · have h4 : w ∈ ({w₃, w₄, w₅, w₆} : Finset V) := by
          rw [← hN4]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h12m
          exact Finset.mem_erase.mpr ⟨h12m.2, Finset.mem_erase.mpr ⟨h12m.1, hw⟩⟩
        simp [h12m, h4, hwv, h1] at h; right; omega
    · intro z hzv hzN; have h := hec z
      have hz12 : z ∉ ({w₁, w₂} : Finset V) := fun hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> exact hzN ‹_›
      have hz4 : z ∉ ({w₃, w₄, w₅, w₆} : Finset V) := fun hm =>
        hzN (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hN4 ▸ hm)))
      simp [hz12, hz4, hzv] at h; omega
    · have hnotS : ∀ x ∈ ({w₁, w₂} : Finset V), x ∉ evenSupport G L := by
        intro x hx hm; have h2 := (mem_evenSupport.mp hm).2; have h := hec x
        have hxN : x ∈ N := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hxv : x ≠ v := fun heq => hv_notN (heq ▸ hxN)
        simp [hx, hdisj24 x hx, hxv, hN_ec1 x hxN] at h; omega
      have hsub : R ∩ evenSupport G L ⊆ (R.erase w₁).erase w₂ := fun z hz => by
        simp only [Finset.mem_inter, Finset.mem_erase] at hz ⊢
        exact ⟨fun heq => hnotS w₂ (by simp) (heq ▸ hz.2),
          fun heq => hnotS w₁ (by simp) (heq ▸ hz.2), hz.1⟩
      have h1 := Finset.card_le_card hsub; have h2 := Finset.card_erase_add_one hw₁R
      have h3 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hw12.symm, hw₂R⟩); omega
  -- Case 4: `R.card ∈ {5, 6}`!
  have hR_ge5 : 5 ≤ R.card := by omega
  have himg_ge3 : 3 ≤ (N.image idx).card := by
    have hsum : N.card = ∑ i ∈ N.image idx, (N.filter (fun w => idx w = i)).card := by
      simpa using Finset.card_eq_sum_card_fiberwise (f := idx) (s := N) (t := N.image idx)
        (fun w hw => Finset.mem_image_of_mem idx hw)
    have hle_sum : ∑ i ∈ N.image idx, (N.filter (fun w => idx w = i)).card ≤ ∑ _i ∈ N.image idx, 2 :=
      Finset.sum_le_sum (fun i _ => hfiber_le2 i)
    simp only [Finset.sum_const, smul_eq_mul] at hle_sum; omega
  by_cases himg4 : 4 ≤ (N.image idx).card
  · obtain ⟨L, hdec, hv_ec, hN_ec, hout_ec, hR_half⟩ :=
      deg6_case_Kge4 hN_card hR_sub hR_ge5 hclean_H.1.1 hN_deg_le5 hL0_len hL0_get
        hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 idx hidx_end hidx_uniq himg4
    exact hdone L hdec hv_ec hN_ec hout_ec hR_half
  · obtain ⟨L, hdec, hv_ec, hN_ec, hout_ec, hR_half⟩ :=
      deg6_case_K3 hN_card hR_sub hR_ge5 hpd₀ hu₀ hv₀ hN_ec1 hv_ec0 idx hidx_end hfiber_le2
        (by dsimp only [N] at himg_ge3 himg4; omega)
    exact hdone L hdec hv_ec hN_ec hout_ec hR_half

/-- Induced-subgraph form of Book Proof #8: `HalfClean (G.induce {z : V | z ≠ v})` directly lifts
to a clean decomposition of `G` hitting at most half of `B₀`! -/
theorem halfClean_deg6_allEven_notB0_of_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : ∀ w : V, G.degree w ≤ 6)
    {v : V} (hdv : G.degree v = 6)
    (hall_ev : ∀ u : V, G.Adj v u → Even (G.degree u))
    {B₀ : Finset V} (hB0_ev : ∀ w ∈ B₀, Even (G.degree w)) (hv_notB0 : v ∉ B₀)
    [DecidableRel (G.induce {z : V | z ≠ v}).Adj]
    (hH : HalfClean (G.induce {z : V | z ≠ v})) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  classical
  let H := deleteVertexEdges G v
  let Gv := G.induce {z : V | z ≠ v}
  let emb : Gv →g H := {
    toFun := Subtype.val
    map_rel' := fun {x y} hxy => deleteVertexEdges_adj.mpr ⟨hxy, x.property, y.property⟩
  }
  have hemb_inj : Function.Injective emb := Subtype.val_injective
  have hdeg_eq : ∀ x : {z : V // z ≠ v}, Gv.degree x = H.degree x.val := by
    intro x
    rw [← Gv.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    have himg : (Gv.neighborFinset x).image Subtype.val = H.neighborFinset x.val := by
      ext y
      rw [Finset.mem_image, mem_neighborFinset, deleteVertexEdges_adj]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [mem_neighborFinset] at hw
        exact ⟨hw, x.property, w.property⟩
      · rintro ⟨hxy, _, hyv⟩
        exact ⟨⟨y, hyv⟩, (mem_neighborFinset Gv x ⟨y, hyv⟩).mpr hxy, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  let B₀' : Finset {z : V // z ≠ v} :=
    Finset.univ.filter (fun x : {z : V // z ≠ v} => x.val ∈ B₀ \ G.neighborFinset v)
  have hB0'_ev : ∀ x ∈ B₀', Even (Gv.degree x) := by
    intro x hx
    simp only [B₀', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hx
    rw [hdeg_eq x, deleteVertexEdges_degree_not_adj G x.property
      (fun hadj => hx.2 ((mem_neighborFinset G v x.val).mpr hadj))]
    exact hB0_ev x.val hx.1
  obtain ⟨L_v, hclean_v, hhalf_v⟩ := hH B₀' hB0'_ev
  let L_H : List (PathPiece H) := L_v.map (PathPiece.map emb hemb_inj)
  have hpd_H : PairwiseEdgeDisj L_H := hclean_v.1.1.map _ _
  have hu_H : edgeUnion L_H = H.edgeSet := by
    rw [edgeUnion_map, hclean_v.1.2]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with
      | _ x y => exact deleteVertexEdges_adj.mpr ⟨he₀, x.property, y.property⟩
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨hab, hav, hbv⟩ := deleteVertexEdges_adj.mp he
        exact ⟨s(⟨a, hav⟩, ⟨b, hbv⟩), hab, rfl⟩
  have hend_val : ∀ x : {z : V // z ≠ v}, endCount L_H x.val = endCount L_v x :=
    fun x => endCount_map_apply emb hemb_inj L_v x
  have hend_v0 : endCount L_H v = 0 := by
    rw [endCount, List.countP_eq_zero]
    intro P hP; rw [List.mem_map] at hP; rcases hP with ⟨Q, _, rfl⟩
    intro h
    rcases of_decide_eq_true h with h1 | h2
    · exact Q.fst.property h1.symm
    · exact Q.snd.property h2.symm
  have hclean_H : IsCleanDecomp H L_H := by
    refine ⟨⟨hpd_H, hu_H⟩, ?_, ?_⟩
    · intro z hodd
      have hzv : z ≠ v := fun h => by
        rw [h] at hodd
        have h0 := deleteVertexEdges_degree_self G v
        change H.degree v = 0 at h0; rw [h0] at hodd; exact Nat.not_even_iff_odd.mpr hodd ⟨0, rfl⟩
      rw [show z = (⟨z, hzv⟩ : {w : V // w ≠ v}).val from rfl, hend_val]
      exact hclean_v.2.1 ⟨z, hzv⟩ (by rw [hdeg_eq]; exact hodd)
    · intro z hev
      by_cases hzv : z = v
      · rw [hzv]; exact Or.inl hend_v0
      · rw [show z = (⟨z, hzv⟩ : {w : V // w ≠ v}).val from rfl, hend_val]
        exact hclean_v.2.2 ⟨z, hzv⟩ (by rw [hdeg_eq]; exact hev)
  have hB0'_card : B₀'.card = (B₀ \ G.neighborFinset v).card := by
    have himg : B₀'.image Subtype.val = B₀ \ G.neighborFinset v := by
      ext z; simp only [Finset.mem_image, B₀', Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · rintro ⟨hzB, hzN⟩
        exact ⟨⟨z, fun h => hv_notB0 (h ▸ hzB)⟩, ⟨hzB, hzN⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hinter_card : ((B₀ \ G.neighborFinset v) ∩ evenSupport H L_H).card =
      (B₀' ∩ evenSupport Gv L_v).card := by
    have himg : (B₀' ∩ evenSupport Gv L_v).image Subtype.val =
        (B₀ \ G.neighborFinset v) ∩ evenSupport H L_H := by
      ext z
      simp only [Finset.mem_image, Finset.mem_inter, B₀', Finset.mem_filter, Finset.mem_univ,
        true_and, mem_evenSupport]
      constructor
      · rintro ⟨x, ⟨hxB, hxev, hxec⟩, rfl⟩
        exact ⟨hxB, by rwa [← hdeg_eq x], by rw [hend_val x]; exact hxec⟩
      · rintro ⟨hzB, hzev, hzec⟩
        have hzv : z ≠ v := fun h => hv_notB0 (h ▸ (Finset.mem_sdiff.mp hzB).1)
        exact ⟨⟨z, hzv⟩, ⟨hzB, by rw [hdeg_eq]; exact hzev, by rw [← hend_val ⟨z, hzv⟩]; exact hzec⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  exact halfClean_deg6_allEven_notB0 hΔ hdv hall_ev hv_notB0
    ⟨L_H, hclean_H, by rw [hinter_card, ← hB0'_card]; exact hhalf_v⟩

/- ## Part 3: First `Δ = 6` `H2` `PTree` Blocks in Lean 4! -/

/-- **General 6-Regular `PTree` Theorem (`pTree_of_six_regular_of_del_evenForest`):**
Every 6-regular graph `B` such that deleting any vertex `y` yields an even-forest
`IsEvenForest (deleteVertexEdges B y)` satisfies **FULL `PTree B`**! -/
theorem pTree_of_six_regular_of_del_evenForest {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hreg : ∀ v : W, B.degree v = 6)
    (hfor : ∀ y : W, IsEvenForest (deleteVertexEdges B y)) :
    PTree B := by
  have hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u := by
    intro v _
    have hcard : 0 < (B.neighborFinset v).card := by
      rw [B.card_neighborFinset_eq_degree, hreg v]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard
    exact ⟨u, (mem_neighborFinset B v u).mp hu⟩
  intro y t ht
  set B₀ := (Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0) with hB0_def
  have hy_notB0 : y ∉ B₀ := by simp [B₀]
  let H := deleteVertexEdges B y
  have hB0'_ev : ∀ z ∈ B₀ \ B.neighborFinset y, Even (H.degree z) := by
    intro z hz
    simp only [Finset.mem_sdiff] at hz
    have hzy : z ≠ y := fun h => hy_notB0 (h ▸ hz.1)
    rw [deleteVertexEdges_degree_not_adj B hzy
      (fun hadj => hz.2 ((mem_neighborFinset B y z).mpr hadj)), hreg z]
    exact ⟨3, rfl⟩
  have hH := halfClean_of_evenForest H (hfor y) (B₀ \ B.neighborFinset y) hB0'_ev
  obtain ⟨L₀, hclean, hhalf⟩ :=
    halfClean_deg6_allEven_notB0 (fun w => by rw [hreg w]) (hreg y)
      (fun u _ => ⟨3, by rw [hreg u]⟩) hy_notB0 hH
  obtain ⟨L, hL, hLy, hbound⟩ := clean_split_bound_pub hpos_ev hclean y t ht
  rw [← hB0_def] at hbound
  have herase : (Finset.univ.erase y).card + 1 = Fintype.card W := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
    omega
  have hey_le2 : endCount L₀ y ≤ 2 := by
    rcases hclean.2.2 y ⟨3, by rw [hreg y]⟩ with h0 | h2 <;> omega
  refine ⟨L, hL, ?_, ?_⟩ <;> omega

/-- **First `Δ = 6` `H2` `PTree` Family (`pTree_of_six_regular_card_le_nine`):**
EVERY 6-regular graph `B` of order `|W| ≤ 9` (covering `K_7`, ALL 6-regular `n = 8` i.e.
`K_{2,2,2,2}`, AND ALL 6-regular `n = 9` graphs!) satisfies **FULL `PTree B`**! -/
theorem pTree_of_six_regular_card_le_nine {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W ≤ 9) (hreg : ∀ v : W, B.degree v = 6) :
    PTree B := by
  refine pTree_of_six_regular_of_del_evenForest B hreg (fun y => ?_)
  intro x c hc
  let H := deleteVertexEdges B y
  have hge3 : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hlen : c.support.tail.length = c.length := by
    have := Walk.length_support c; simp [List.length_tail, this]
  have hsub : c.support.tail.toFinset ⊆ Finset.univ \ insert y (B.neighborFinset y) := by
    intro z hz
    rw [List.mem_toFinset] at hz
    have hz_supp : z ∈ c.support := List.mem_of_mem_tail hz
    let cr := c.rotate z hz_supp
    have hcr : cr.IsCycle := hc.rotate hz_supp
    cases hcr_eq : cr with
    | nil => exact absurd hcr_eq hcr.ne_nil
    | @cons _ w _ hzw _ =>
      have hzy : z ≠ y := (deleteVertexEdges_adj.mp hzw.1).2.1
      have hnotN : z ∉ B.neighborFinset y := by
        intro hmem
        have hadj := (mem_neighborFinset B y z).mp hmem
        have hd := deleteVertexEdges_degree_adj B hadj
        change H.degree z + 1 = B.degree z at hd
        have hodd : Odd (H.degree z) := ⟨2, by rw [hreg z] at hd; omega⟩
        exact (Nat.not_even_iff_odd.mpr hodd) hzw.2.1
      simp [hzy, hnotN]
  have hcard_tail : 3 ≤ c.support.tail.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, hlen]; exact hge3
  have hcard_ins : (insert y (B.neighborFinset y)).card = 7 := by
    rw [Finset.card_insert_of_notMem (B.notMem_neighborFinset_self y),
      B.card_neighborFinset_eq_degree, hreg y]
  have hcard_diff : (Finset.univ \ insert y (B.neighborFinset y)).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_ins]
    omega
  have hle := Finset.card_le_card hsub
  omega

/-- **Corollary 1 (`pTree_of_six_regular_card_eight`):**
EVERY 6-regular graph on `8` vertices (`K_{2,2,2,2}`) satisfies **FULL `PTree`**! -/
theorem pTree_of_six_regular_card_eight {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (hreg : ∀ v : W, B.degree v = 6) :
    PTree B :=
  pTree_of_six_regular_card_le_nine B (by omega) hreg

/-- **Corollary 2 (`pTree_of_six_regular_card_nine`):**
EVERY 6-regular graph on `9` vertices satisfies **FULL `PTree`**! -/
theorem pTree_of_six_regular_card_nine {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9) (hreg : ∀ v : W, B.degree v = 6) :
    PTree B :=
  pTree_of_six_regular_card_le_nine B (by omega) hreg

end Erdos583.C3H2BookProofs7And8
