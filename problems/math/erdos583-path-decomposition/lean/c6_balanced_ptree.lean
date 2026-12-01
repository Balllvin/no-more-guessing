import C6K5

/-!
# Universal Averaging Theorems, Vertex-Transitive `PTree`, and ALL Complete Bipartite Graphs `K_{a, b}` (`C6BalancedPTree`)

Proves unconditionally (0 `sorry`, 0 warnings, standard axioms only):
1. `pTree_of_near_balanced_family` & `pTree_of_balanced_family`:
   Universal Averaging Theorem — any nonempty family `F` of path decompositions with `endCount L v ≤ 2`
   and `(n - 1) * |F| ≤ n * ∑_{L ∈ F} endCount L v ≤ (n + 1) * |F|` for all `v` implies `PTree B`!
2. `pTree_of_trans_aut_gallai` & `pTree_of_trans_aut_half_decomp`:
   Every vertex-transitive graph `B` (even OR odd order `n ≥ 2`) admitting a single path
   decomposition `L` with `n - 1 ≤ 2 * L.length ≤ n + 1` and `∀ v, endCount L v ≤ 2` satisfies `PTree B`!
3. `cycle_plus_two_star_to_two_paths` & `cycle_plus_two_star_to_three_paths`:
   Reusable cycle + 2-star-edge splitting lemmas.
4. `pTree_of_completeBipartite`:
   **Unconditional `PTree (completeBipartite a b)` for ALL `2 ≤ a, 2 ≤ b`**!
-/

set_option linter.style.moduleDocstring false

namespace Erdos583.C6BalancedPTree

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction
  Erdos583.C5BlockExt Erdos583.C5K4 Erdos583.C3Deg2Inline Erdos583.C6AllOdd
  Erdos583.C6H2Complete Erdos583.C6K5

/-! ## 1. Universal Averaging Theorems (`pTree_of_near_balanced_family`, `pTree_of_balanced_family`) -/

/-- **Universal Near-Balanced Averaging Theorem (`pTree_of_near_balanced_family`):**
Let `F` be a nonempty list of valid path-list decompositions of `B` with `endCount L v ≤ 2` for all
`L ∈ F` and `v : V`. If the total endpoint count `A_v = (F.map (fun L => endCount L v)).sum` at
every vertex `v` satisfies `(n - 1) * F.length ≤ n * A_v ≤ (n + 1) * F.length` (where
`n = Fintype.card V`), then **`PTree B` holds unconditionally**! -/
theorem pTree_of_near_balanced_family {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (F : List (List (PathPiece B)))
    (hF_ne : F ≠ [])
    (hF_dec : ∀ L ∈ F, IsPathListDecomp B L)
    (hF_le2 : ∀ L ∈ F, ∀ v : V, endCount L v ≤ 2)
    (hF_lo : ∀ v : V, (Fintype.card V - 1) * F.length ≤
      Fintype.card V * (F.map (fun L => endCount L v)).sum)
    (hF_hi : ∀ v : V, Fintype.card V * (F.map (fun L => endCount L v)).sum ≤
      (Fintype.card V + 1) * F.length) :
    PTree B := by
  intro y t ht
  set n := Fintype.card V with hn_def
  set M := F.length with hM_def
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨y⟩
  have hM_pos : 0 < M := List.length_pos_of_ne_nil hF_ne
  -- Step 1: Bound `n * ∑_{L ∈ F} Nat.dist (endCount L v) (t v) ≤ (n + 1) * M` for each `v ≠ y`!
  have hvert_bound : ∀ v : V, v ≠ y →
      n * (F.map (fun L => Nat.dist (endCount L v) (t v))).sum ≤ (n + 1) * M := by
    intro v hvy
    have htv : t v ≤ 2 := ht v hvy
    have hlo : (n - 1) * M ≤ n * (F.map (fun L => endCount L v)).sum := hF_lo v
    have hhi : n * (F.map (fun L => endCount L v)).sum ≤ (n + 1) * M := hF_hi v
    have hcases : t v = 0 ∨ t v = 1 ∨ t v = 2 := by omega
    rcases hcases with ht0 | ht1 | ht2
    · have hsum_eq : (F.map (fun L => Nat.dist (endCount L v) (t v))).sum =
          (F.map (fun L => endCount L v)).sum := by
        congr 1; exact List.map_congr_left fun L _ => by rw [ht0]; unfold Nat.dist; omega
      rw [hsum_eq]; exact hhi
    · have hsum_le : (F.map (fun L => Nat.dist (endCount L v) (t v))).sum ≤ M := by
        have haux : ∀ (G : List (List (PathPiece B))),
            (∀ L ∈ G, endCount L v ≤ 2) →
            (G.map (fun L => Nat.dist (endCount L v) (t v))).sum ≤ G.length := by
          intro G hG
          induction G with
          | nil => simp
          | cons L rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 : endCount L v ≤ 2 := hG L List.mem_cons_self
            have h2 := ih (fun Q hQ => hG Q (List.mem_cons_of_mem L hQ))
            have h3 : Nat.dist (endCount L v) (t v) ≤ 1 := by rw [ht1]; unfold Nat.dist; omega
            omega
        exact haux F (fun L hL => hF_le2 L hL v)
      calc n * (F.map (fun L => Nat.dist (endCount L v) (t v))).sum
          ≤ n * M := Nat.mul_le_mul_left n hsum_le
        _ ≤ (n + 1) * M := Nat.mul_le_mul_right M (by omega)
    · have hsum_add : (F.map (fun L => Nat.dist (endCount L v) (t v))).sum +
          (F.map (fun L => endCount L v)).sum = 2 * M := by
        have haux : ∀ (G : List (List (PathPiece B))),
            (∀ L ∈ G, endCount L v ≤ 2) →
            (G.map (fun L => Nat.dist (endCount L v) (t v))).sum +
              (G.map (fun L => endCount L v)).sum = 2 * G.length := by
          intro G hG
          induction G with
          | nil => simp
          | cons L rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 : endCount L v ≤ 2 := hG L List.mem_cons_self
            have h2 := ih (fun Q hQ => hG Q (List.mem_cons_of_mem L hQ))
            have h3 : Nat.dist (endCount L v) (t v) + endCount L v = 2 := by
              rw [ht2]; unfold Nat.dist; omega
            omega
        exact haux F (fun L hL => hF_le2 L hL v)
      have hmul : n * (F.map (fun L => Nat.dist (endCount L v) (t v))).sum +
          n * (F.map (fun L => endCount L v)).sum = 2 * n * M := by
        calc n * (F.map (fun L => Nat.dist (endCount L v) (t v))).sum +
              n * (F.map (fun L => endCount L v)).sum
            = n * ((F.map (fun L => Nat.dist (endCount L v) (t v))).sum +
                (F.map (fun L => endCount L v)).sum) := (Nat.mul_add _ _ _).symm
          _ = n * (2 * M) := by rw [hsum_add]
          _ = 2 * n * M := by ring
      have h2n : (n - 1) * M + (n + 1) * M = 2 * n * M := by
        rw [← Nat.add_mul]
        congr 1; omega
      omega
  -- Step 2: Swap sums over `L ∈ F` and `v ∈ univ.erase y`!
  let Φ (L : List (PathPiece B)) : ℕ := ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)
  have hswap : (F.map Φ).sum =
      ∑ v ∈ Finset.univ.erase y, (F.map (fun L => Nat.dist (endCount L v) (t v))).sum := by
    have haux : ∀ (G : List (List (PathPiece B))),
        (G.map Φ).sum = ∑ v ∈ Finset.univ.erase y, (G.map (fun L => Nat.dist (endCount L v) (t v))).sum := by
      intro G
      induction G with
      | nil => simp
      | cons L rest ih =>
        simp only [List.map_cons, List.sum_cons, ih, Φ, Finset.sum_add_distrib]
    exact haux F
  have htotal_mul : n * (F.map Φ).sum ≤ (n - 1) * ((n + 1) * M) := by
    rw [hswap, Finset.mul_sum]
    calc ∑ v ∈ Finset.univ.erase y, n * (F.map (fun L => Nat.dist (endCount L v) (t v))).sum
        ≤ ∑ _v ∈ Finset.univ.erase y, (n + 1) * M :=
          Finset.sum_le_sum fun v hv => hvert_bound v (Finset.mem_erase.mp hv).1
      _ = (Finset.univ.erase y).card * ((n + 1) * M) := by simp
      _ = (n - 1) * ((n + 1) * M) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
  have hlt_mul : n * (F.map Φ).sum < n * (n * M) := by
    have hsq : (n - 1) * (n + 1) < n * n := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, hk⟩
      rw [hk]; change k * (k + 1 + 1) < (k + 1) * (k + 1); nlinarith
    calc n * (F.map Φ).sum
        ≤ (n - 1) * ((n + 1) * M) := htotal_mul
      _ = ((n - 1) * (n + 1)) * M := by ring
      _ < (n * n) * M := Nat.mul_lt_mul_of_pos_right hsq hM_pos
      _ = n * (n * M) := by ring
  have hlt : (F.map Φ).sum < n * M := Nat.lt_of_mul_lt_mul_left hlt_mul
  -- Step 3: Pigeonhole on `F`! There exists `L ∈ F` with `Φ L < n`, i.e., `Φ L + 1 ≤ n`!
  have hex : ∃ L ∈ F, Φ L < n := by
    by_contra hall
    push Not at hall
    have hge : n * M ≤ (F.map Φ).sum := by
      have haux : ∀ (G : List (List (PathPiece B))),
          (∀ L ∈ G, n ≤ Φ L) → n * G.length ≤ (G.map Φ).sum := by
        intro G hG
        induction G with
        | nil => simp
        | cons L rest ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := hG L List.mem_cons_self
          have h2 := ih (fun Q hQ => hG Q (List.mem_cons_of_mem L hQ))
          nlinarith
      exact haux F hall
    omega
  rcases hex with ⟨L, hLF, hΦ_lt⟩
  have hey : endCount L y ≤ 2 := hF_le2 L hLF y
  change ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) < n at hΦ_lt
  exact ⟨L, hF_dec L hLF, by omega, by omega⟩

/-- **Exact Balanced Averaging Theorem (`pTree_of_balanced_family`):**
If `F ≠ []` is a family of path-list decompositions of `B` with `endCount L v ≤ 2` everywhere and
exact average `endCount = 1` at every vertex (`(F.map (fun L => endCount L v)).sum = F.length`),
then `PTree B` holds immediately! -/
theorem pTree_of_balanced_family {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (F : List (List (PathPiece B)))
    (hF_ne : F ≠ [])
    (hF_dec : ∀ L ∈ F, IsPathListDecomp B L)
    (hF_le2 : ∀ L ∈ F, ∀ v : V, endCount L v ≤ 2)
    (hF_avg : ∀ v : V, (F.map (fun L => endCount L v)).sum = F.length) :
    PTree B :=
  pTree_of_near_balanced_family B F hF_ne hF_dec hF_le2
    (fun v => by rw [hF_avg v]; exact Nat.mul_le_mul_right _ (by omega))
    (fun v => by rw [hF_avg v]; exact Nat.mul_le_mul_right _ (by omega))

/-! ## 2. Vertex-Transitive Automorphism Averaging (`pTree_of_trans_aut_gallai`) -/

/-- **Vertex-Transitive Gallai → `PTree` Theorem (`pTree_of_trans_aut_gallai`):**
For ANY vertex-transitive finite graph `B` (EVEN or ODD order `n ≥ 1`), if `B` admits a SINGLE
path-list decomposition `L` with `n - 1 ≤ 2 * L.length ≤ n + 1` and `∀ v, endCount L v ≤ 2`,
then **`PTree B` holds unconditionally**! -/
theorem pTree_of_trans_aut_gallai {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V)
    (htrans : ∀ u v : V, ∃ σ : B ≃g B, σ u = v)
    {L : List (PathPiece B)} (hL : IsPathListDecomp B L)
    (hL_le2 : ∀ v : V, endCount L v ≤ 2)
    (hL_lo : Fintype.card V - 1 ≤ 2 * L.length)
    (hL_hi : 2 * L.length ≤ Fintype.card V + 1) :
    PTree B := by
  classical
  -- `B ≃g B` embeds injectively into `V ≃ V`, hence is finite and nonempty!
  have hfin : Finite (B ≃g B) := Finite.of_injective (fun σ : B ≃g B => σ.toEquiv)
    (fun σ₁ σ₂ h => RelIso.ext fun x => Equiv.congr_fun h x)
  let _ : Fintype (B ≃g B) := @Fintype.ofFinite (B ≃g B) hfin
  let autList : List (B ≃g B) := (Finset.univ : Finset (B ≃g B)).toList
  have haut_ne : autList ≠ [] := by
    intro h
    have hmem : RelIso.refl B.Adj ∈ autList := Finset.mem_toList.mpr (Finset.mem_univ _)
    rw [h] at hmem; exact List.not_mem_nil hmem
  let mapL (σ : B ≃g B) : List (PathPiece B) := L.map (PathPiece.map σ.toHom σ.injective)
  have hmapL_dec : ∀ σ : B ≃g B, IsPathListDecomp B (mapL σ) := by
    intro σ
    refine ⟨hL.1.map σ.toHom σ.injective, ?_⟩
    rw [show mapL σ = L.map (PathPiece.map σ.toHom σ.injective) from rfl, edgeUnion_map, hL.2]
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨e₀, he₀, heq⟩
      induction e₀ using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (σ.map_rel_iff).mpr he₀
      · exact ((σ.map_rel_iff).mpr he₀).symm
    · intro hab
      refine ⟨s(σ.symm a, σ.symm b), ?_, ?_⟩
      · exact (σ.symm.map_rel_iff).mpr hab
      · rw [Sym2.map_mk]
        change s(σ (σ.symm a), σ (σ.symm b)) = s(a, b)
        rw [σ.apply_symm_apply, σ.apply_symm_apply]
  have hmapL_end : ∀ (σ : B ≃g B) (v : V), endCount (mapL σ) v = endCount L (σ.symm v) := by
    intro σ v
    have h1 := endCount_map_apply σ.toHom σ.injective L (σ.symm v)
    change endCount (mapL σ) (σ (σ.symm v)) = endCount L (σ.symm v) at h1
    rwa [σ.apply_symm_apply] at h1
  let F : List (List (PathPiece B)) := autList.map mapL
  have hF_ne : F ≠ [] := by simp [F, haut_ne]
  have hF_len : F.length = Fintype.card (B ≃g B) := by
    simp [F, autList, Finset.length_toList]
  have hsum_aut : ∀ v : V, (F.map (fun Q => endCount Q v)).sum =
      ∑ σ : B ≃g B, endCount L (σ.symm v) := by
    intro v
    have h1 : (F.map (fun Q => endCount Q v)).sum =
        (autList.map (fun σ => endCount L (σ.symm v))).sum := by
      simp only [F, List.map_map]
      congr 1; exact List.map_congr_left fun σ _ => hmapL_end σ v
    rw [h1]
    change ((Finset.univ : Finset (B ≃g B)).toList.map (fun σ => endCount L (σ.symm v))).sum = _
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  -- Key symmetry: `∑ σ : B ≃g B, endCount L (σ.symm v)` is INDEPENDENT of `v`!
  have hconst : ∀ u v : V,
      ∑ σ : B ≃g B, endCount L (σ.symm u) = ∑ σ : B ≃g B, endCount L (σ.symm v) := by
    intro u v
    obtain ⟨τ, hτ⟩ := htrans u v
    -- Bijection `σ ↦ σ.trans τ` sends `(σ.trans τ).symm v = σ.symm (τ.symm v) = σ.symm u`!
    refine Fintype.sum_equiv (Equiv.mk (fun σ : B ≃g B => σ.trans τ)
      (fun σ : B ≃g B => σ.trans τ.symm)
      (fun σ => by ext x; simp)
      (fun σ => by ext x; simp)) _ _ fun σ => ?_
    dsimp only [Equiv.coe_fn_mk]
    have hsym : (σ.trans τ).symm v = σ.symm u := by
      change σ.symm (τ.symm v) = σ.symm u
      rw [← hτ]
      exact congrArg σ.symm (τ.symm_apply_apply u)
    rw [hsym]
  -- Double count: `n * (∑ σ, endCount L (σ.symm v)) = |Aut B| * (2 * L.length)`!
  have hdouble : ∀ v : V,
      Fintype.card V * (F.map (fun Q => endCount Q v)).sum = F.length * (2 * L.length) := by
    intro v
    rw [hsum_aut v, hF_len]
    calc Fintype.card V * ∑ σ : B ≃g B, endCount L (σ.symm v)
        = ∑ _u : V, ∑ σ : B ≃g B, endCount L (σ.symm v) := by simp
      _ = ∑ u : V, ∑ σ : B ≃g B, endCount L (σ.symm u) :=
          Finset.sum_congr rfl fun u _ => (hconst u v).symm
      _ = ∑ σ : B ≃g B, ∑ u : V, endCount L (σ.symm u) := Finset.sum_comm
      _ = ∑ σ : B ≃g B, ∑ w : V, endCount L w := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          exact Fintype.sum_equiv σ.symm.toEquiv _ _ fun _ => rfl
      _ = ∑ _σ : B ≃g B, (2 * L.length) := by
          refine Finset.sum_congr rfl fun _ _ => sum_endCount_eq_two_mul_length L
      _ = Fintype.card (B ≃g B) * (2 * L.length) := by simp
  refine pTree_of_near_balanced_family B F hF_ne ?_ ?_ ?_ ?_
  · intro Q hQ; rcases List.mem_map.mp hQ with ⟨σ, _, rfl⟩; exact hmapL_dec σ
  · intro Q hQ v; rcases List.mem_map.mp hQ with ⟨σ, _, rfl⟩
    rw [hmapL_end σ v]; exact hL_le2 (σ.symm v)
  · intro v; rw [hdouble v, Nat.mul_comm F.length]; exact Nat.mul_le_mul_right _ hL_lo
  · intro v; rw [hdouble v, Nat.mul_comm F.length]; exact Nat.mul_le_mul_right _ hL_hi

/-- Even-order specialization of `pTree_of_trans_aut_gallai` (`n = 2 * k`, `L.length = k`). -/
theorem pTree_of_trans_aut_half_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) {k : ℕ} (hcard : Fintype.card V = 2 * k)
    (htrans : ∀ u v : V, ∃ σ : B ≃g B, σ u = v)
    {L : List (PathPiece B)} (hL : IsPathListDecomp B L)
    (hlen : L.length = k) (hL_le2 : ∀ v : V, endCount L v ≤ 2) :
    PTree B :=
  pTree_of_trans_aut_gallai B htrans hL hL_le2 (by omega) (by omega)

/-! ## 3. Cycle + Two Star-Edges Splitting Lemmas -/

/-- Splitting a simple cycle `c : G.Walk v v` at any vertex `u ∈ c.support` with `u ≠ v` yields
two edge-disjoint simple paths `arc1 : G.Walk v u` and `arc2 : G.Walk u v` partitioning `E(c)`. -/
lemma cycle_split_arcs {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v u : V} (c : G.Walk v v) (hc : c.IsCycle) (hu : u ∈ c.support) (huv : u ≠ v) :
    (c.takeUntil u hu).IsPath ∧
    (c.dropUntil u hu).IsPath ∧
    Disjoint (c.takeUntil u hu).toSubgraph.edgeSet (c.dropUntil u hu).toSubgraph.edgeSet ∧
    (c.takeUntil u hu).toSubgraph.edgeSet ∪ (c.dropUntil u hu).toSubgraph.edgeSet =
      c.toSubgraph.edgeSet := by
  have happ : (c.takeUntil u hu).append (c.dropUntil u hu) = c := Walk.take_spec c hu
  have hc_nodup : c.support.tail.Nodup := hc.support_nodup
  have hlen_c : c.support = v :: c.support.tail := by
    cases c with
    | nil => exact absurd Walk.Nil.nil hc.not_nil
    | cons _ _ => rfl
  have haux : ∀ (arc1 : G.Walk v u) (arc2 : G.Walk u v),
      arc1.append arc2 = c → arc1.IsPath ∧ arc2.IsPath := by
    intro arc1 arc2 happ'
    have hsub' : c.support = arc1.support ++ arc2.support.tail := by
      rw [← happ', Walk.support_append]
    cases arc1 with
    | nil => exact absurd rfl huv
    | @cons _ w _ hadj p1 =>
      have htail_sub : p1.support ++ arc2.support.tail = c.support.tail := by
        have h2 : v :: (p1.support ++ arc2.support.tail) = v :: c.support.tail := by
          rw [← List.cons_append, ← Walk.support_cons hadj p1, ← hsub', ← hlen_c]
        exact (List.cons.inj h2).2
      have hnd_both := List.nodup_append.mp (htail_sub ▸ hc_nodup)
      constructor
      · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        refine ⟨?_, hnd_both.1⟩
        intro hv_in_p1
        have hv_in_tail : v ∈ arc2.support.tail := by
          cases arc2 with
          | nil => exact absurd rfl huv
          | cons _ p2 => rw [Walk.support_cons, List.tail_cons]; exact Walk.end_mem_support p2
        exact hnd_both.2.2 v hv_in_p1 v hv_in_tail rfl
      · cases arc2 with
        | nil => exact absurd rfl huv
        | @cons _ w2 _ hadj2 p2 =>
          rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
          have hnd_p2 : p2.support.Nodup := by
            have := hnd_both.2.1; rw [Walk.support_cons, List.tail_cons] at this; exact this
          refine ⟨?_, hnd_p2⟩
          intro hu_in_p2
          have hu_in_p1 : u ∈ p1.support := Walk.end_mem_support p1
          have hu_in_tail : u ∈ (Walk.cons hadj2 p2).support.tail := by
            rw [Walk.support_cons, List.tail_cons]; exact hu_in_p2
          exact hnd_both.2.2 u hu_in_p1 u hu_in_tail rfl
  obtain ⟨hp1, hp2⟩ := haux (c.takeUntil u hu) (c.dropUntil u hu) happ
  refine ⟨hp1, hp2, ?_, ?_⟩
  · have hnd_e := hc.isTrail.edges_nodup
    rw [← happ, Walk.edges_append, List.nodup_append] at hnd_e
    rw [Set.disjoint_left]
    intro e h1 h2
    rw [Walk.mem_edges_toSubgraph] at h1 h2
    exact hnd_e.2.2 e h1 e h2 rfl
  · rw [← Subgraph.edgeSet_sup, ← Walk.toSubgraph_append, happ]

/-- Given a simple cycle `c : G.Walk v v` containing two distinct vertices `u₁, u₂` (both `≠ v`)
and a fresh vertex `b ∉ c.support` adjacent to both `u₁` and `u₂`, the edge set
`c.toSubgraph.edgeSet ∪ {s(u₁, b), s(u₂, b)}` decomposes into TWO edge-disjoint simple paths
with `endCount = 2` at `v`, `1` at `u₁` and `u₂`, and `0` everywhere else (including `b`)! -/
lemma cycle_plus_two_star_to_two_paths {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v u₁ u₂ b : V} (c : G.Walk v v) (hc : c.IsCycle)
    (hu₁ : u₁ ∈ c.support) (hu₂ : u₂ ∈ c.support)
    (h12 : u₁ ≠ u₂) (h1v : u₁ ≠ v) (h2v : u₂ ≠ v)
    (hb : b ∉ c.support) (hb1 : G.Adj u₁ b) (hb2 : G.Adj u₂ b) :
    ∃ Q₁ Q₂ : PathPiece G,
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        c.toSubgraph.edgeSet ∪ {s(u₁, b), s(u₂, b)} ∧
      (∀ x : V, endCount [Q₁, Q₂] x =
        (if x = v then 2 else 0) + (if x = u₁ then 1 else 0) + (if x = u₂ then 1 else 0)) := by
  classical
  have horient : ∀ {u u' : V} (hu : u ∈ c.support) (huv : u ≠ v) (hu'v : u' ≠ v) (huu' : u ≠ u')
      (hbu : G.Adj u b) (hbu' : G.Adj u' b) (hnot : u' ∉ (c.takeUntil u hu).support),
      ∃ Q₁ Q₂ : PathPiece G,
        Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
        Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
          c.toSubgraph.edgeSet ∪ {s(u, b), s(u', b)} ∧
        (∀ x : V, endCount [Q₁, Q₂] x =
          (if x = v then 2 else 0) + (if x = u then 1 else 0) + (if x = u' then 1 else 0)) := by
    intro u u' hu huv hu'v huu' hbu hbu' hnot
    obtain ⟨harc1_path, harc2_path, hdisj_arcs, hunion_arcs⟩ := cycle_split_arcs c hc hu huv
    let arc1 : G.Walk v u := c.takeUntil u hu
    let arc2 : G.Walk u v := c.dropUntil u hu
    have hb_not_arc1 : b ∉ arc1.support := fun hm => hb (Walk.support_takeUntil_subset_support c hu hm)
    have hq1_mid : (arc1.concat hbu).IsPath := isPath_concat_of_notMem harc1_path hbu hb_not_arc1
    have hu'_not_mid : u' ∉ (arc1.concat hbu).support := by
      rw [Walk.support_concat, List.mem_append, List.mem_singleton]
      rintro (h | rfl)
      · exact hnot h
      · exact hbu'.ne rfl
    let q1 : G.Walk v u' := (arc1.concat hbu).concat hbu'.symm
    have hq1_path : q1.IsPath := isPath_concat_of_notMem hq1_mid hbu'.symm hu'_not_mid
    let Q₁ : PathPiece G := ⟨v, u', q1, hq1_path, hu'v.symm⟩
    let Q₂ : PathPiece G := ⟨u, v, arc2, harc2_path, huv⟩
    have hq1_edges : q1.toSubgraph.edgeSet = arc1.toSubgraph.edgeSet ∪ {s(u, b), s(u', b)} := by
      ext e
      simp only [q1, Walk.mem_edges_toSubgraph, Walk.edges_concat, List.concat_eq_append,
        List.mem_append, List.mem_singleton, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((h | rfl) | rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr Sym2.eq_swap)
      · rintro (h | rfl | rfl)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr Sym2.eq_swap
    have hb_not_arc2 : ∀ x : V, s(x, b) ∉ arc2.toSubgraph.edgeSet := by
      intro x hm
      rw [Walk.mem_edges_toSubgraph] at hm
      exact hb (Walk.support_dropUntil_subset_support c hu (Walk.snd_mem_support_of_mem_edges arc2 hm))
    refine ⟨Q₁, Q₂, ?_, ?_, ?_⟩
    · change Disjoint q1.toSubgraph.edgeSet arc2.toSubgraph.edgeSet
      rw [hq1_edges, Set.disjoint_union_left]
      refine ⟨hdisj_arcs, ?_⟩
      rw [Set.disjoint_left]
      intro e he1 he2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1
      rcases he1 with rfl | rfl
      · exact hb_not_arc2 u he2
      · exact hb_not_arc2 u' he2
    · change q1.toSubgraph.edgeSet ∪ arc2.toSubgraph.edgeSet = _
      rw [hq1_edges, ← hunion_arcs]
      ac_rfl
    · intro x
      rw [endCount_cons, endCount_cons, endCount_nil]
      simp only [Q₁, Q₂]
      by_cases hxv : x = v
      · subst hxv; simp [huv.symm, hu'v.symm]
      · by_cases hxu : x = u
        · subst hxu; simp [huv, huu']
        · by_cases hxu' : x = u'
          · subst hxu'; simp [hu'v, huu'.symm]
          · simp [hxv, hxu, hxu']
  -- Helper: `(p.takeUntil b hb').takeUntil a hab_mem = p.takeUntil a ha`!
  have htake_take : ∀ {s t a b : V} (p : G.Walk s t) (hb' : b ∈ p.support)
      (hab_mem : a ∈ (p.takeUntil b hb').support),
      (p.takeUntil b hb').takeUntil a hab_mem =
        p.takeUntil a (Walk.support_takeUntil_subset_support p hb' hab_mem) := by
    intro s t a b p
    induction p with
    | @nil s =>
      intro hb' hab_mem
      have h1 : b = s := by simpa using hb'
      subst h1
      have h2 : a = b := by simpa [Walk.takeUntil] using hab_mem
      subst h2
      simp [Walk.takeUntil]
    | @cons x y z hxy p' ih =>
      intro hb' hab_mem
      by_cases hxb : x = b
      · subst hxb
        have hxa : a = x := by simpa [Walk.takeUntil] using hab_mem
        subst hxa
        simp [Walk.takeUntil]
      · simp only [Walk.takeUntil, dif_neg hxb] at hab_mem ⊢
        by_cases hxa : x = a
        · subst hxa; simp
        · simp only [dif_neg hxa]
          exact congrArg (Walk.cons hxy) (ih _ _)
  have htake_lt : ∀ {a b : V} (ha : a ∈ c.support) (hb' : b ∈ c.support),
      a ∈ (c.takeUntil b hb').support → a ≠ b →
      (c.takeUntil a ha).length < (c.takeUntil b hb').length := by
    intro a b ha hb' hab_mem hab_ne
    have heq := htake_take c hb' hab_mem
    have hlt := Walk.length_takeUntil_lt_length hab_mem hab_ne
    rwa [heq] at hlt
  by_cases h2in1 : u₂ ∈ (c.takeUntil u₁ hu₁).support
  · have hnot1 : u₁ ∉ (c.takeUntil u₂ hu₂).support := by
      intro h1in2
      have hlt1 := htake_lt hu₁ hu₂ h1in2 h12
      have hlt2 := htake_lt hu₂ hu₁ h2in1 h12.symm
      omega
    obtain ⟨Q₁, Q₂, hd, hu, he⟩ := horient hu₂ h2v h1v h12.symm hb2 hb1 hnot1
    refine ⟨Q₁, Q₂, hd, ?_, fun x => by rw [he x]; omega⟩
    rw [hu]; congr 1; ext e; simp [or_comm]
  · exact horient hu₁ h1v h2v h12 hb1 hb2 h2in1

/-- Three-path companion to `cycle_plus_two_star_to_two_paths`:
`c.toSubgraph.edgeSet ∪ {s(u₁, b), s(u₂, b)}` ALSO decomposes into THREE edge-disjoint simple paths
with `endCount = 2` at `v`, `2` at `b`, `1` at `u₁` and `u₂`, and `0` everywhere else! -/
lemma cycle_plus_two_star_to_three_paths {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v u₁ u₂ b : V} (c : G.Walk v v) (hc : c.IsCycle)
    (hu₁ : u₁ ∈ c.support) (hu₂ : u₂ ∈ c.support)
    (h12 : u₁ ≠ u₂) (h1v : u₁ ≠ v) (h2v : u₂ ≠ v)
    (hb : b ∉ c.support) (hb1 : G.Adj u₁ b) (hb2 : G.Adj u₂ b) :
    ∃ R₁ R₂ R₃ : PathPiece G,
      PairwiseEdgeDisj [R₁, R₂, R₃] ∧
      edgeUnion [R₁, R₂, R₃] = c.toSubgraph.edgeSet ∪ {s(u₁, b), s(u₂, b)} ∧
      (∀ x : V, endCount [R₁, R₂, R₃] x =
        (if x = v then 2 else 0) + (if x = b then 2 else 0) +
        (if x = u₁ then 1 else 0) + (if x = u₂ then 1 else 0)) := by
  classical
  obtain ⟨harc1_path, harc2_path, hdisj_arcs, hunion_arcs⟩ := cycle_split_arcs c hc hu₁ h1v
  let arc1 : G.Walk v u₁ := c.takeUntil u₁ hu₁
  let arc2 : G.Walk u₁ v := c.dropUntil u₁ hu₁
  have hb_not_arc1 : b ∉ arc1.support := fun hm => hb (Walk.support_takeUntil_subset_support c hu₁ hm)
  have hvb : v ≠ b := fun h => hb (h ▸ Walk.start_mem_support c)
  let r1 : G.Walk v b := arc1.concat hb1
  have hr1_path : r1.IsPath := isPath_concat_of_notMem harc1_path hb1 hb_not_arc1
  let R₁ : PathPiece G := ⟨v, b, r1, hr1_path, hvb⟩
  let R₂ : PathPiece G := ⟨u₁, v, arc2, harc2_path, h1v⟩
  let R₃ : PathPiece G := ⟨b, u₂, Walk.cons hb2.symm Walk.nil,
    Walk.IsPath.cons Walk.IsPath.nil (by simp [hb2.ne.symm]), hb2.ne.symm⟩
  have hr1_edges : r1.toSubgraph.edgeSet = insert s(u₁, b) arc1.toSubgraph.edgeSet := by
    ext e
    simp only [r1, Walk.mem_edges_toSubgraph, Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton, Set.mem_insert_iff]
    exact or_comm
  have hr3_edges : R₃.walk.toSubgraph.edgeSet = {s(u₂, b)} := by
    ext e
    simp only [R₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_singleton, Set.mem_singleton_iff]
    rw [Sym2.eq_swap]
  have hb_not_c : ∀ x : V, s(x, b) ∉ c.toSubgraph.edgeSet := by
    intro x hm
    rw [Walk.mem_edges_toSubgraph] at hm
    exact hb (Walk.snd_mem_support_of_mem_edges c hm)
  have hne_star : s(u₁, b) ≠ s(u₂, b) := by
    intro h
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h12 h1
    · exact hb1.ne h1
  refine ⟨R₁, R₂, R₃, ?_, ?_, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_pair]
    refine ⟨?_, ?_⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · change Disjoint r1.toSubgraph.edgeSet arc2.toSubgraph.edgeSet
        rw [hr1_edges, Set.disjoint_insert_left]
        exact ⟨fun hm => hb_not_c u₁ (hunion_arcs ▸ Or.inr hm), hdisj_arcs⟩
      · rw [List.mem_singleton.mp hQ']
        change Disjoint r1.toSubgraph.edgeSet R₃.walk.toSubgraph.edgeSet
        rw [hr1_edges, hr3_edges, Set.disjoint_insert_left, Set.disjoint_singleton_right]
        exact ⟨hne_star, fun hm => hb_not_c u₂ (hunion_arcs ▸ Or.inl hm)⟩
    · rw [hr3_edges, Set.disjoint_singleton_right]
      exact fun hm => hb_not_c u₂ (hunion_arcs ▸ Or.inr hm)
  · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty]
    change r1.toSubgraph.edgeSet ∪ (arc2.toSubgraph.edgeSet ∪ R₃.walk.toSubgraph.edgeSet) = _
    rw [hr1_edges, hr3_edges, ← hunion_arcs]
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · intro x
    rw [endCount_cons, endCount_cons, endCount_cons, endCount_nil]
    simp only [R₁, R₂, R₃]
    by_cases hxv : x = v
    · subst hxv; simp [hvb, h1v.symm, h2v.symm]
    · by_cases hxb : x = b
      · subst hxb; simp [hvb.symm, hb1.ne.symm, hb2.ne.symm]
      · by_cases hx1 : x = u₁
        · subst hx1; simp [h1v, hb1.ne, h12]
        · by_cases hx2 : x = u₂
          · subst hx2; simp [h2v, hb2.ne, h12.symm]
          · simp [hxv, hxb, hx1, hx2]

/-! ## 4. Complete Bipartite Graphs `K_{a, b}` (`2 ≤ a, 2 ≤ b`): Unconditional `PTree`! -/

/-- Complete bipartite graph `K_{a, b}` on `Fin a ⊕ Fin b`. -/
def completeBipartite (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj x y := match x, y with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
  loopless := ⟨by rintro (_ | _) h <;> exact h⟩

instance (a b : ℕ) : DecidableRel (completeBipartite a b).Adj
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inl _, Sum.inr _ => isTrue trivial
  | Sum.inr _, Sum.inl _ => isTrue trivial
  | Sum.inr _, Sum.inr _ => isFalse id

lemma cb_adj_lr {a b : ℕ} (u : Fin a) (v : Fin b) :
    (completeBipartite a b).Adj (Sum.inl u) (Sum.inr v) := trivial

lemma cb_adj_rl {a b : ℕ} (v : Fin b) (u : Fin a) :
    (completeBipartite a b).Adj (Sum.inr v) (Sum.inl u) := trivial

def cbSwapIso (a b : ℕ) : completeBipartite a b ≃g completeBipartite b a where
  toEquiv := Equiv.sumComm (Fin a) (Fin b)
  map_rel_iff' := by rintro (_ | _) (_ | _) <;> simp [completeBipartite]

/-- Shifted zigzag walk in `K_{a, b}` (`0 < b`) of length `2 * d`:
`inr ((s+i)%b) - inl i - inr ((s+i+1)%b) - ... - inl (i+d-1) - inr ((s+i+d)%b)`. -/
def bipZigzag (a b : ℕ) (hb : 0 < b) (s : ℕ) :
    ∀ (d i : ℕ) (_hi : i + d ≤ a),
      (completeBipartite a b).Walk
        (Sum.inr ⟨(s + i) % b, Nat.mod_lt _ hb⟩)
        (Sum.inr ⟨(s + i + d) % b, Nat.mod_lt _ hb⟩)
  | 0, _, _ => Walk.nil
  | d + 1, i, hi =>
    Walk.cons (cb_adj_rl _ ⟨i, by omega⟩)
      (Walk.cons (cb_adj_lr ⟨i, by omega⟩ ⟨(s + i + 1) % b, Nat.mod_lt _ hb⟩)
        ((bipZigzag a b hb s d (i + 1) (by omega)).copy rfl
          (by congr 1; ext; dsimp; congr 1; omega)))

lemma mem_support_bipZigzag (a b : ℕ) (hb : 0 < b) (s : ℕ) :
    ∀ (d i : ℕ) (hi : i + d ≤ a) (x : Fin a ⊕ Fin b),
      x ∈ (bipZigzag a b hb s d i hi).support ↔
        (∃ (t : ℕ) (_ht : t < d), x = Sum.inl ⟨i + t, by omega⟩) ∨
        (∃ t : ℕ, t ≤ d ∧ x = Sum.inr ⟨(s + i + t) % b, Nat.mod_lt _ hb⟩)
  | 0, i, _, x => by
    simp only [bipZigzag, Walk.support_nil, List.mem_singleton, Nat.not_lt_zero, IsEmpty.exists_iff,
      exists_false, false_or, Nat.le_zero, exists_eq_left, add_zero]
  | d + 1, i, hi, x => by
    dsimp only [bipZigzag]
    rw [Walk.support_cons, Walk.support_cons, Walk.support_copy, List.mem_cons, List.mem_cons,
        mem_support_bipZigzag a b hb s d (i + 1) (by omega) x]
    constructor
    · rintro (rfl | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact Or.inr ⟨0, by omega, by simp⟩
      · exact Or.inl ⟨0, by omega, by simp⟩
      · exact Or.inl ⟨t + 1, by omega, by congr 1; ext; dsimp; omega⟩
      · exact Or.inr ⟨t + 1, by omega, by congr 1; ext; dsimp; congr 1; omega⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · rcases t with _ | t
        · exact Or.inr (Or.inl (by simp))
        · exact Or.inr (Or.inr (Or.inl ⟨t, by omega, by congr 1; ext; dsimp; omega⟩))
      · rcases t with _ | t
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inr (Or.inr ⟨t, by omega, by congr 1; ext; dsimp; congr 1; omega⟩))

lemma bipZigzag_isPath (a b : ℕ) (hb : 0 < b) (s : ℕ) :
    ∀ (d i : ℕ) (hi : i + d ≤ a) (_hdb : d < b),
      (bipZigzag a b hb s d i hi).IsPath
  | 0, _, _, _ => Walk.IsPath.nil
  | d + 1, i, hi, hdb => by
    dsimp only [bipZigzag]
    have ih := bipZigzag_isPath a b hb s d (i + 1) (by omega) (by omega)
    refine Walk.IsPath.cons (Walk.IsPath.cons ?_ ?_) ?_
    · rw [Walk.isPath_def, Walk.support_copy]; exact ih.support_nodup
    · rw [Walk.support_copy, mem_support_bipZigzag]
      rintro (⟨t, ht, heq⟩ | ⟨t, _, heq⟩)
      · simp only [Sum.inl.injEq, Fin.mk.injEq] at heq; omega
      · simp at heq
    · rw [Walk.support_cons, Walk.support_copy, List.mem_cons, mem_support_bipZigzag]
      rintro (heq | ⟨t, _, heq⟩ | ⟨t, ht, heq⟩)
      · simp at heq
      · simp at heq
      · simp only [Sum.inr.injEq, Fin.mk.injEq] at heq
        have hmod : (s + i) % b = (s + i + (t + 1)) % b := by
          have : s + (i + 1) + t = s + i + (t + 1) := by omega
          rwa [this] at heq
        have hdvd : b ∣ (t + 1) := by
          have h1 := (Nat.modEq_iff_dvd' (by omega : s + i ≤ s + i + (t + 1))).mp hmod
          simpa [Nat.add_sub_cancel_left] using h1
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega

lemma mem_edges_bipZigzag (a b : ℕ) (hb : 0 < b) (s : ℕ) :
    ∀ (d i : ℕ) (hi : i + d ≤ a) (e : Sym2 (Fin a ⊕ Fin b)),
      e ∈ (bipZigzag a b hb s d i hi).toSubgraph.edgeSet ↔
        ∃ t : ℕ, ∃ (ht : t < d),
          e = s(Sum.inl ⟨i + t, by omega⟩, Sum.inr ⟨(s + i + t) % b, Nat.mod_lt _ hb⟩) ∨
          e = s(Sum.inl ⟨i + t, by omega⟩, Sum.inr ⟨(s + i + t + 1) % b, Nat.mod_lt _ hb⟩)
  | 0, _, _, e => by
    simp [bipZigzag]
  | d + 1, i, hi, e => by
    dsimp only [bipZigzag]
    rw [Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_cons, Walk.edges_copy,
        List.mem_cons, List.mem_cons, ← Walk.mem_edges_toSubgraph,
        mem_edges_bipZigzag a b hb s d (i + 1) (by omega) e]
    constructor
    · rintro (rfl | rfl | ⟨t, ht, h | h⟩)
      · exact ⟨0, by omega, Or.inl (by rw [Sym2.eq_swap]; simp)⟩
      · exact ⟨0, by omega, Or.inr (by simp)⟩
      · refine ⟨t + 1, by omega, Or.inl ?_⟩
        rw [h]; congr 2
        · ext; dsimp; omega
        · ext; dsimp; congr 1; omega
      · refine ⟨t + 1, by omega, Or.inr ?_⟩
        rw [h]; congr 2
        · ext; dsimp; omega
        · ext; dsimp; congr 1; omega
    · rintro ⟨t, ht, h | h⟩
      · rcases t with _ | t
        · left; rw [h, Sym2.eq_swap]; simp
        · right; right; refine ⟨t, by omega, Or.inl ?_⟩
          rw [h]; congr 2
          · ext; dsimp; omega
          · ext; dsimp; congr 1; omega
      · rcases t with _ | t
        · right; left; rw [h]; simp
        · right; right; refine ⟨t, by omega, Or.inr ?_⟩
          rw [h]; congr 2
          · ext; dsimp; omega
          · ext; dsimp; congr 1; omega

/-- Build a `PathPiece (completeBipartite a b)` from `bipZigzag a b hb s a 0 le_rfl` (`1 ≤ a < b`). -/
def bipZigzagPiece (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (s : ℕ) :
    PathPiece (completeBipartite a b) where
  fst := Sum.inr ⟨s % b, Nat.mod_lt _ (by omega)⟩
  snd := Sum.inr ⟨(s + a) % b, Nat.mod_lt _ (by omega)⟩
  walk := (bipZigzag a b (by omega) s a 0 (by omega)).copy (by simp) (by simp)
  isPath := by
    rw [Walk.isPath_def, Walk.support_copy]
    exact (bipZigzag_isPath a b (by omega) s a 0 (by omega) hab).support_nodup
  ne_ends := by
    intro h
    simp only [Sum.inr.injEq, Fin.mk.injEq] at h
    have hdvd : b ∣ a := by
      have h1 := (Nat.modEq_iff_dvd' (by omega : s ≤ s + a)).mp h
      simpa [Nat.add_sub_cancel_left] using h1
    have := Nat.le_of_dvd (by omega) hdvd
    omega

lemma bipZigzagPiece_edges (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (s : ℕ)
    (e : Sym2 (Fin a ⊕ Fin b)) :
    e ∈ (bipZigzagPiece a b ha hab s).walk.toSubgraph.edgeSet ↔
      ∃ u : Fin a,
        e = s(Sum.inl u, Sum.inr ⟨(s + u.val) % b, Nat.mod_lt _ (by omega)⟩) ∨
        e = s(Sum.inl u, Sum.inr ⟨(s + u.val + 1) % b, Nat.mod_lt _ (by omega)⟩) := by
  dsimp only [bipZigzagPiece]
  rw [Walk.mem_edges_toSubgraph, Walk.edges_copy, ← Walk.mem_edges_toSubgraph, mem_edges_bipZigzag]
  constructor
  · rintro ⟨t, ht, h | h⟩
    · exact ⟨⟨t, ht⟩, Or.inl (by simpa using h)⟩
    · exact ⟨⟨t, ht⟩, Or.inr (by simpa using h)⟩
  · rintro ⟨u, h | h⟩
    · exact ⟨u.val, u.isLt, Or.inl (by simpa using h)⟩
    · exact ⟨u.val, u.isLt, Or.inr (by simpa using h)⟩

/-- Splitting a single zigzag piece `bipZigzagPiece a b ha hab s` at ALL `a` of its internal
`inl` vertices yields `a + 1` short paths with the EXACT SAME edge set, `endCount = 2` on ALL
`inl u`, and the EXACT SAME `endCount` on `inr v` (`1` at the two endpoints, `0` elsewhere)! -/
lemma bipZigzagPiece_split_inl (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (s : ℕ) :
    ∃ Ls : List (PathPiece (completeBipartite a b)),
      PairwiseEdgeDisj Ls ∧
      edgeUnion Ls = (bipZigzagPiece a b ha hab s).walk.toSubgraph.edgeSet ∧
      (∀ u : Fin a, endCount Ls (Sum.inl u) = 2) ∧
      (∀ v : Fin b, endCount Ls (Sum.inr v) = endCount [bipZigzagPiece a b ha hab s] (Sum.inr v)) := by
  classical
  have hb : 0 < b := by omega
  let P_first : PathPiece (completeBipartite a b) :=
    ⟨Sum.inr ⟨s % b, Nat.mod_lt _ hb⟩, Sum.inl ⟨0, ha⟩,
      Walk.cons (cb_adj_rl _ _) Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp), by simp⟩
  let P_last : PathPiece (completeBipartite a b) :=
    ⟨Sum.inl ⟨a - 1, by omega⟩, Sum.inr ⟨(s + a) % b, Nat.mod_lt _ hb⟩,
      Walk.cons (cb_adj_lr _ _) Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp), by simp⟩
  let P_mid (i : Fin (a - 1)) : PathPiece (completeBipartite a b) :=
    ⟨Sum.inl ⟨i.val, by omega⟩, Sum.inl ⟨i.val + 1, by omega⟩,
      Walk.cons (cb_adj_lr _ ⟨(s + i.val + 1) % b, Nat.mod_lt _ hb⟩)
        (Walk.cons (cb_adj_rl _ _) Walk.nil),
      Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp))
        (by simp [Fin.ext_iff]),
      by simp [Fin.ext_iff]⟩
  let Ls : List (PathPiece (completeBipartite a b)) :=
    P_first :: P_last :: (List.finRange (a - 1)).map P_mid
  have hPfirst_e : P_first.walk.toSubgraph.edgeSet =
      {s(Sum.inl ⟨0, ha⟩, Sum.inr ⟨s % b, Nat.mod_lt _ hb⟩)} := by
    ext e; simp [P_first, Sym2.eq_swap]
  have hPlast_e : P_last.walk.toSubgraph.edgeSet =
      {s(Sum.inl ⟨a - 1, by omega⟩, Sum.inr ⟨(s + a) % b, Nat.mod_lt _ hb⟩)} := by
    ext e; simp [P_last]
  have hPmid_e : ∀ i : Fin (a - 1), (P_mid i).walk.toSubgraph.edgeSet =
      {s(Sum.inl ⟨i.val, by omega⟩, Sum.inr ⟨(s + i.val + 1) % b, Nat.mod_lt _ hb⟩),
       s(Sum.inl ⟨i.val + 1, by omega⟩, Sum.inr ⟨(s + i.val + 1) % b, Nat.mod_lt _ hb⟩)} := by
    intro i; ext e
    simp only [P_mid, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr Sym2.eq_swap
    · exact Or.inl rfl
    · exact Or.inr Sym2.eq_swap
  have hbip_eq : ∀ (u₁ u₂ : Fin a) (v₁ v₂ : Fin b),
      s(Sum.inl u₁, Sum.inr v₁) = s(Sum.inl u₂, Sum.inr v₂) → u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ u₂ v₁ v₂ h
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, and_false, or_false] at h
    exact h
  have hmod_ne1 : ∀ (k : ℕ), s % b ≠ (s + k + 1) % b → k < a → True := fun _ _ _ => trivial
  have hmod_ne : ∀ (x y : ℕ), x < y → y - x < b → (s + x) % b ≠ (s + y) % b := by
    intro x y hxy hdiff h
    have hdvd : b ∣ (y - x) := by
      have h1 := (Nat.modEq_iff_dvd' (by omega : s + x ≤ s + y)).mp h
      have hsub : s + y - (s + x) = y - x := by omega
      rwa [hsub] at h1
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  refine ⟨Ls, ?_, ?_, ?_, ?_⟩
  · -- `PairwiseEdgeDisj Ls`
    rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQm
      · rw [hPfirst_e, hPlast_e, Set.disjoint_singleton]
        intro h
        obtain ⟨_, hv⟩ := hbip_eq _ _ _ _ h
        have hv' := congrArg Fin.val hv; dsimp at hv'
        exact hmod_ne 0 a ha (by omega) (by simpa using hv')
      · rcases List.mem_map.mp hQm with ⟨i, _, rfl⟩
        rw [hPfirst_e, hPmid_e i, Set.disjoint_singleton_left]
        rintro (h | h)
        · obtain ⟨_, hv⟩ := hbip_eq _ _ _ _ h
          have hv' := congrArg Fin.val hv; dsimp at hv'
          exact hmod_ne 0 (i.val + 1) (by omega) (by omega) (by rw [Nat.add_zero, ← Nat.add_assoc]; exact hv')
        · obtain ⟨hu, _⟩ := hbip_eq _ _ _ _ h
          have hu' := congrArg Fin.val hu; dsimp at hu'; omega
    · intro Q hQm
      rcases List.mem_map.mp hQm with ⟨i, _, rfl⟩
      rw [hPlast_e, hPmid_e i, Set.disjoint_singleton_left]
      rintro (h | h)
      · obtain ⟨hu, _⟩ := hbip_eq _ _ _ _ h
        have hu' := congrArg Fin.val hu; dsimp at hu'; omega
      · obtain ⟨_, hv⟩ := hbip_eq _ _ _ _ h
        have hv' := congrArg Fin.val hv; dsimp at hv'
        exact hmod_ne (i.val + 1) a (by omega) (by omega) (by rw [← Nat.add_assoc]; exact hv'.symm)
    · rw [List.pairwise_map]
      refine (List.nodup_finRange (a - 1)).imp fun {i j} hij => ?_
      rw [hPmid_e i, hPmid_e j, Set.disjoint_left]
      rintro e (rfl | rfl) (h | h)
      · obtain ⟨hu, _⟩ := hbip_eq _ _ _ _ h; exact hij (Fin.ext (by simpa using congrArg Fin.val hu))
      · obtain ⟨hu, hv⟩ := hbip_eq _ _ _ _ h
        have hu' := congrArg Fin.val hu; dsimp at hu'
        have hv' := congrArg Fin.val hv; dsimp at hv'
        exact hmod_ne (j.val + 1) (i.val + 1) (by omega) (by omega)
          (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hv'.symm)
      · obtain ⟨hu, hv⟩ := hbip_eq _ _ _ _ h
        have hu' := congrArg Fin.val hu; dsimp at hu'
        have hv' := congrArg Fin.val hv; dsimp at hv'
        exact hmod_ne (i.val + 1) (j.val + 1) (by omega) (by omega)
          (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hv')
      · obtain ⟨hu, _⟩ := hbip_eq _ _ _ _ h
        have hu' := congrArg Fin.val hu; dsimp at hu'; exact hij (Fin.ext (by omega))
  · -- `edgeUnion Ls = (bipZigzagPiece ...).edgeSet`
    ext e
    rw [bipZigzagPiece_edges, show Ls = P_first :: P_last :: (List.finRange (a - 1)).map P_mid from rfl,
        edgeUnion_cons, edgeUnion_cons, hPfirst_e, hPlast_e]
    simp only [Set.mem_union, Set.mem_singleton_iff, edgeUnion, Set.mem_iUnion, List.mem_map,
      List.mem_finRange, true_and, exists_prop]
    constructor
    · rintro (rfl | rfl | ⟨_, ⟨i, rfl⟩, hi⟩)
      · exact ⟨⟨0, ha⟩, Or.inl (by simp)⟩
      · exact ⟨⟨a - 1, by omega⟩, Or.inr (by congr 2; ext; dsimp; congr 1; omega)⟩
      · rw [hPmid_e i] at hi
        rcases hi with rfl | rfl
        · exact ⟨⟨i.val, by omega⟩, Or.inr rfl⟩
        · exact ⟨⟨i.val + 1, by omega⟩, Or.inl rfl⟩
    · rintro ⟨u, rfl | rfl⟩
      · by_cases hu0 : u.val = 0
        · left; congr 2 <;> ext <;> simp [hu0]
        · right; right
          refine ⟨P_mid ⟨u.val - 1, by omega⟩, ⟨⟨u.val - 1, by omega⟩, rfl⟩, ?_⟩
          rw [hPmid_e]; right; congr 2
          · ext; dsimp; omega
          · ext; dsimp; congr 1; omega
      · by_cases hua : u.val = a - 1
        · right; left; congr 2
          · ext; dsimp; omega
          · ext; dsimp; congr 1; omega
        · right; right
          refine ⟨P_mid ⟨u.val, by omega⟩, ⟨⟨u.val, by omega⟩, rfl⟩, ?_⟩
          rw [hPmid_e]; left; rfl
  · -- `∀ u : Fin a, endCount Ls (Sum.inl u) = 2`
    intro u
    rw [show Ls = P_first :: P_last :: (List.finRange (a - 1)).map P_mid from rfl,
        endCount_cons, endCount_cons]
    have hmid_cnt : endCount ((List.finRange (a - 1)).map P_mid) (Sum.inl u) =
        (Finset.univ.filter (fun i : Fin (a - 1) => u.val = i.val ∨ u.val = i.val + 1)).card := by
      unfold endCount; rw [List.countP_map]
      have hpred : (fun i : Fin (a - 1) =>
          decide (Sum.inl u = (P_mid i).fst ∨ Sum.inl u = (P_mid i).snd)) =
          (fun i : Fin (a - 1) => decide (u.val = i.val ∨ u.val = i.val + 1)) := by
        funext i; simp [P_mid, Fin.ext_iff]
      change (List.finRange (a - 1)).countP
        (fun i => decide (Sum.inl u = (P_mid i).fst ∨ Sum.inl u = (P_mid i).snd)) = _
      rw [hpred, List.countP_eq_length_filter]
      have hnd := (List.nodup_finRange (a - 1)).filter
        (fun i : Fin (a - 1) => decide (u.val = i.val ∨ u.val = i.val + 1))
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext i; simp
    rw [hmid_cnt]
    by_cases ha1 : a = 1
    · have hu0 : u.val = 0 := by omega
      have h1 : Sum.inl u = P_first.fst ∨ Sum.inl u = P_first.snd :=
        Or.inr (by simp [P_first, Fin.ext_iff, hu0])
      have h2 : Sum.inl u = P_last.fst ∨ Sum.inl u = P_last.snd :=
        Or.inl (by simp [P_last, Fin.ext_iff, hu0, ha1])
      have h3 : (Finset.univ.filter (fun i : Fin (a - 1) => u.val = i.val ∨ u.val = i.val + 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; have := i.isLt; omega
      rw [if_pos h1, if_pos h2, h3]
    · by_cases hu0 : u.val = 0
      · have h1 : Sum.inl u = P_first.fst ∨ Sum.inl u = P_first.snd :=
          Or.inr (by simp [P_first, Fin.ext_iff, hu0])
        have h2 : ¬(Sum.inl u = P_last.fst ∨ Sum.inl u = P_last.snd) := by
          simp [P_last, Fin.ext_iff]; omega
        have hF : Finset.univ.filter (fun i : Fin (a - 1) => u.val = i.val ∨ u.val = i.val + 1) =
            {⟨0, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [if_pos h1, if_neg h2, hF, Finset.card_singleton]
      · by_cases hua : u.val = a - 1
        · have h1 : ¬(Sum.inl u = P_first.fst ∨ Sum.inl u = P_first.snd) := by
            simp [P_first, Fin.ext_iff]; omega
          have h2 : Sum.inl u = P_last.fst ∨ Sum.inl u = P_last.snd :=
            Or.inl (by simp [P_last, Fin.ext_iff, hua])
          have hF : Finset.univ.filter (fun i : Fin (a - 1) => u.val = i.val ∨ u.val = i.val + 1) =
              {⟨a - 2, by omega⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            have := i.isLt; omega
          rw [if_neg h1, if_pos h2, hF, Finset.card_singleton]
        · have h1 : ¬(Sum.inl u = P_first.fst ∨ Sum.inl u = P_first.snd) := by
            simp [P_first, Fin.ext_iff]; omega
          have h2 : ¬(Sum.inl u = P_last.fst ∨ Sum.inl u = P_last.snd) := by
            simp [P_last, Fin.ext_iff]; omega
          have hne : (⟨u.val - 1, by omega⟩ : Fin (a - 1)) ≠ ⟨u.val, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          have hF : Finset.univ.filter (fun i : Fin (a - 1) => u.val = i.val ∨ u.val = i.val + 1) =
              {⟨u.val - 1, by omega⟩, ⟨u.val, by omega⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]
            have := i.isLt; omega
          rw [if_neg h1, if_neg h2, hF, Finset.card_pair hne]
  · -- `∀ v : Fin b, endCount Ls (Sum.inr v) = endCount [bipZigzagPiece ...] (Sum.inr v)`
    intro v
    rw [show Ls = P_first :: P_last :: (List.finRange (a - 1)).map P_mid from rfl,
        endCount_cons, endCount_cons, endCount_cons, endCount_nil]
    have hmid0 : endCount ((List.finRange (a - 1)).map P_mid) (Sum.inr v) = 0 := by
      unfold endCount; rw [List.countP_map, List.countP_eq_zero]
      intro i _; simp [P_mid]
    rw [hmid0]
    have hne_ends : (⟨s % b, Nat.mod_lt _ hb⟩ : Fin b) ≠ ⟨(s + a) % b, Nat.mod_lt _ hb⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv
      exact hmod_ne 0 a ha (by omega) (by simpa using hv)
    by_cases hv1 : v = ⟨s % b, Nat.mod_lt _ hb⟩
    · subst hv1; simp [P_first, P_last, bipZigzagPiece, hne_ends]
    · by_cases hv2 : v = ⟨(s + a) % b, Nat.mod_lt _ hb⟩
      · subst hv2; simp [P_first, P_last, bipZigzagPiece, hne_ends.symm]
      · simp [P_first, P_last, bipZigzagPiece, hv1, hv2]

/-- **Core Zigzag Decomposition of `K_{a, 2*r}` (`1 ≤ a < 2 * r`, shift parity `off : ℕ`):**
The `r` shifted zigzag paths `s = 2 * j + off` (`j : Fin r`) partition ALL edges of `K_{a, 2*r}`!
- `endCount L (inl u) = 0` for all `u : Fin a`.
- If `Odd a`, `endCount L (inr v) = 1` for all `v : Fin (2 * r)`.
- If `Even a`, `endCount L (inr v) = if v.val % 2 = off % 2 then 2 else 0` for all `v : Fin (2 * r)`! -/
lemma bipZigzag_decomp_even (a r : ℕ) (ha : 1 ≤ a) (har : a < 2 * r) (off : ℕ) :
    let L := (List.finRange r).map (fun j : Fin r => bipZigzagPiece a (2 * r) ha har (2 * j.val + off))
    IsPathListDecomp (completeBipartite a (2 * r)) L ∧
    (∀ u : Fin a, endCount L (Sum.inl u) = 0) ∧
    (Odd a → ∀ v : Fin (2 * r), endCount L (Sum.inr v) = 1) ∧
    (Even a → ∀ v : Fin (2 * r), endCount L (Sum.inr v) = if v.val % 2 = off % 2 then 2 else 0) := by
  classical
  have hr : 0 < r := by omega
  let P (j : Fin r) := bipZigzagPiece a (2 * r) ha har (2 * j.val + off)
  let L := (List.finRange r).map P
  have hbip_eq : ∀ (u₁ u₂ : Fin a) (v₁ v₂ : Fin (2 * r)),
      s(Sum.inl u₁, Sum.inr v₁) = s(Sum.inl u₂, Sum.inr v₂) → u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ u₂ v₁ v₂ h
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, and_false, or_false] at h
    exact h
  -- Key arithmetic: `(2*j + off + u + δ) % (2*r)` determines `j : Fin r` and `δ ∈ {0, 1}` UNIQUELY!
  have hmod_uniq : ∀ (j₁ j₂ : Fin r) (u : ℕ) (δ₁ δ₂ : ℕ), δ₁ ≤ 1 → δ₂ ≤ 1 →
      (2 * j₁.val + off + u + δ₁) % (2 * r) = (2 * j₂.val + off + u + δ₂) % (2 * r) →
      j₁ = j₂ ∧ δ₁ = δ₂ := by
    intro j₁ j₂ u δ₁ δ₂ h1 h2 hmod
    have hpar : (2 * j₁.val + off + u + δ₁) % 2 = (2 * j₂.val + off + u + δ₂) % 2 := by
      have ha1 := Nat.mod_mod_of_dvd (2 * j₁.val + off + u + δ₁) (⟨r, rfl⟩ : 2 ∣ 2 * r)
      have ha2 := Nat.mod_mod_of_dvd (2 * j₂.val + off + u + δ₂) (⟨r, rfl⟩ : 2 ∣ 2 * r)
      rw [← ha1, ← ha2, hmod]
    have hδ : δ₁ = δ₂ := by omega
    subst hδ
    have hj : j₁.val = j₂.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdvd : 2 * r ∣ 2 * (j₂.val - j₁.val) := by
          have h1 := (Nat.modEq_iff_dvd' (by omega : 2 * j₁.val + off + u + δ₁ ≤ 2 * j₂.val + off + u + δ₁)).mp hmod
          have hsub : 2 * j₂.val + off + u + δ₁ - (2 * j₁.val + off + u + δ₁) = 2 * (j₂.val - j₁.val) := by omega
          rwa [hsub] at h1
        have := Nat.le_of_dvd (by omega) hdvd
        have := j₂.isLt; omega
      · have hdvd : 2 * r ∣ 2 * (j₁.val - j₂.val) := by
          have h1 := (Nat.modEq_iff_dvd' (by omega : 2 * j₂.val + off + u + δ₁ ≤ 2 * j₁.val + off + u + δ₁)).mp hmod.symm
          have hsub : 2 * j₁.val + off + u + δ₁ - (2 * j₂.val + off + u + δ₁) = 2 * (j₁.val - j₂.val) := by omega
          rwa [hsub] at h1
        have := Nat.le_of_dvd (by omega) hdvd
        have := j₁.isLt; omega
    exact ⟨Fin.ext hj, rfl⟩
  -- Key existence: for any `u : Fin a` and `v : Fin (2 * r)`, there exist `j : Fin r` and `δ ∈ {0, 1}`
  -- with `(2 * j.val + off + u.val + δ) % (2 * r) = v.val`!
  have hmod_cov : ∀ (u : Fin a) (v : Fin (2 * r)),
      ∃ j : Fin r, (2 * j.val + off + u.val) % (2 * r) = v.val ∨
        (2 * j.val + off + u.val + 1) % (2 * r) = v.val := by
    intro u v
    let d := (v.val + 2 * r - (off + u.val) % (2 * r)) % (2 * r)
    have hd_lt : d < 2 * r := Nat.mod_lt _ (by omega)
    let j : Fin r := ⟨d / 2, by omega⟩
    refine ⟨j, ?_⟩
    have hadd_mod : (d + (off + u.val)) % (2 * r) = v.val := by
      dsimp only [d]
      rw [Nat.mod_add_mod]
      have hsub_le : (off + u.val) % (2 * r) < 2 * r := Nat.mod_lt _ (by omega)
      have h1 : (v.val + 2 * r - (off + u.val) % (2 * r) + (off + u.val)) % (2 * r) =
          (v.val + 2 * r - (off + u.val) % (2 * r) + (off + u.val) % (2 * r)) % (2 * r) := by
        rw [Nat.add_mod, Nat.add_mod (v.val + 2 * r - (off + u.val) % (2 * r)) ((off + u.val) % (2 * r)),
            Nat.mod_mod]
      rw [h1, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    by_cases hpar : d % 2 = 0
    · left
      have : 2 * j.val + off + u.val = d + (off + u.val) := by dsimp [j]; omega
      rw [this, hadd_mod]
    · right
      have : 2 * j.val + off + u.val + 1 = d + (off + u.val) := by dsimp [j]; omega
      rw [this, hadd_mod]
  -- Helper: unique `j : Fin r` with `(2 * j.val + c) % (2 * r) = v.val` when `v.val % 2 = c % 2`!
  have hshift_card : ∀ (c : ℕ) (v : Fin (2 * r)),
      (Finset.univ.filter (fun j : Fin r => (2 * j.val + c) % (2 * r) = v.val)).card =
        if v.val % 2 = c % 2 then 1 else 0 := by
    intro c v
    by_cases hpar : v.val % 2 = c % 2
    · simp only [hpar, ↓reduceIte]
      let d := (v.val + 2 * r - c % (2 * r)) % (2 * r)
      have hd_lt : d < 2 * r := Nat.mod_lt _ (by omega)
      have hadd : (d + c) % (2 * r) = v.val := by
        dsimp only [d]; rw [Nat.mod_add_mod]
        have hlt : c % (2 * r) < 2 * r := Nat.mod_lt _ (by omega)
        have h1 : (v.val + 2 * r - c % (2 * r) + c) % (2 * r) =
            (v.val + 2 * r - c % (2 * r) + c % (2 * r)) % (2 * r) := by
          rw [Nat.add_mod_mod]
        rw [h1, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
      have hd_even : d % 2 = 0 := by
        have h1 : (d + c) % 2 = v.val % 2 := by
          rw [← Nat.mod_mod_of_dvd (d + c) (⟨r, rfl⟩ : 2 ∣ 2 * r), hadd]
        omega
      let j₀ : Fin r := ⟨d / 2, by omega⟩
      have hj₀ : (2 * j₀.val + c) % (2 * r) = v.val := by
        have : 2 * j₀.val + c = d + c := by dsimp [j₀]; omega
        rw [this, hadd]
      have hF : Finset.univ.filter (fun j : Fin r => (2 * j.val + c) % (2 * r) = v.val) = {j₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hj
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hdvd : 2 * r ∣ 2 * (j₀.val - j.val) := by
              have h1 := (Nat.modEq_iff_dvd' (by omega : 2 * j.val + c ≤ 2 * j₀.val + c)).mp (hj.trans hj₀.symm)
              have hsub : 2 * j₀.val + c - (2 * j.val + c) = 2 * (j₀.val - j.val) := by omega
              rwa [hsub] at h1
            have := Nat.le_of_dvd (by omega) hdvd; have := j₀.isLt; omega
          · have hdvd : 2 * r ∣ 2 * (j.val - j₀.val) := by
              have h1 := (Nat.modEq_iff_dvd' (by omega : 2 * j₀.val + c ≤ 2 * j.val + c)).mp (hj₀.trans hj.symm)
              have hsub : 2 * j.val + c - (2 * j₀.val + c) = 2 * (j.val - j₀.val) := by omega
              rwa [hsub] at h1
            have := Nat.le_of_dvd (by omega) hdvd; have := j.isLt; omega
        · rintro rfl; exact hj₀
      rw [hF, Finset.card_singleton]
    · simp only [hpar, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      have h1 : (2 * j.val + c) % 2 = v.val % 2 := by
        rw [← Nat.mod_mod_of_dvd (2 * j.val + c) (⟨r, rfl⟩ : 2 ∣ 2 * r), hj]
      omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- `PairwiseEdgeDisj L`
    rw [PairwiseEdgeDisj, List.pairwise_map]
    refine (List.nodup_finRange r).imp fun {j₁ j₂} hjne => ?_
    rw [Set.disjoint_left]
    intro e he1 he2
    rw [bipZigzagPiece_edges] at he1 he2
    rcases he1 with ⟨u₁, rfl | rfl⟩ <;> rcases he2 with ⟨u₂, h | h⟩
    · obtain ⟨rfl, hv⟩ := hbip_eq _ _ _ _ h
      exact hjne (hmod_uniq j₁ j₂ u₁.val 0 0 (by omega) (by omega) (by simpa using congrArg Fin.val hv)).1
    · obtain ⟨rfl, hv⟩ := hbip_eq _ _ _ _ h
      exact hjne (hmod_uniq j₁ j₂ u₁.val 0 1 (by omega) (by omega) (by simpa using congrArg Fin.val hv)).1
    · obtain ⟨rfl, hv⟩ := hbip_eq _ _ _ _ h
      exact hjne (hmod_uniq j₁ j₂ u₁.val 1 0 (by omega) (by omega) (by simpa using congrArg Fin.val hv)).1
    · obtain ⟨rfl, hv⟩ := hbip_eq _ _ _ _ h
      exact hjne (hmod_uniq j₁ j₂ u₁.val 1 1 (by omega) (by omega) (by simpa using congrArg Fin.val hv)).1
  · -- `edgeUnion L = (completeBipartite a (2 * r)).edgeSet`
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [edgeUnion, Set.mem_iUnion, List.mem_map, List.mem_finRange, true_and,
      exists_prop, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, he⟩
      exact (P j).walk.toSubgraph.edgeSet_subset he
    · intro hxy
      cases x with
      | inl u =>
        cases y with
        | inl _ => exact absurd hxy (by simp [completeBipartite])
        | inr v =>
          obtain ⟨j, hj | hj⟩ := hmod_cov u v
          · refine ⟨P j, ⟨j, rfl⟩, (bipZigzagPiece_edges _ _ _ _ _ _).mpr ⟨u, Or.inl ?_⟩⟩
            congr 2; exact Fin.ext hj.symm
          · refine ⟨P j, ⟨j, rfl⟩, (bipZigzagPiece_edges _ _ _ _ _ _).mpr ⟨u, Or.inr ?_⟩⟩
            congr 2; exact Fin.ext hj.symm
      | inr v =>
        cases y with
        | inl u =>
          obtain ⟨j, hj | hj⟩ := hmod_cov u v
          · refine ⟨P j, ⟨j, rfl⟩, (bipZigzagPiece_edges _ _ _ _ _ _).mpr ⟨u, Or.inl ?_⟩⟩
            rw [Sym2.eq_swap]; congr 2; exact Fin.ext hj.symm
          · refine ⟨P j, ⟨j, rfl⟩, (bipZigzagPiece_edges _ _ _ _ _ _).mpr ⟨u, Or.inr ?_⟩⟩
            rw [Sym2.eq_swap]; congr 2; exact Fin.ext hj.symm
        | inr _ => exact absurd hxy (by simp [completeBipartite])
  · -- `∀ u : Fin a, endCount L (Sum.inl u) = 0`
    intro u
    unfold endCount; rw [List.countP_map, List.countP_eq_zero]
    intro j _; simp [bipZigzagPiece]
  · -- `Odd a → ∀ v, endCount L (Sum.inr v) = 1`
    intro hodd v
    unfold endCount; rw [List.countP_map]
    have hpred : (fun j : Fin r => decide (Sum.inr v = (P j).fst ∨ Sum.inr v = (P j).snd)) =
        (fun j : Fin r => decide ((2 * j.val + off) % (2 * r) = v.val ∨
          (2 * j.val + (off + a)) % (2 * r) = v.val)) := by
      funext j
      apply decide_eq_decide.mpr
      simp only [P, bipZigzagPiece, Sum.inr.injEq, Fin.ext_iff, Nat.add_assoc]
      exact ⟨fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
             fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
    change (List.finRange r).countP
      (fun j => decide (Sum.inr v = (P j).fst ∨ Sum.inr v = (P j).snd)) = 1
    rw [hpred, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _)]
    have hset : ((List.finRange r).filter
        (fun j : Fin r => decide ((2 * j.val + off) % (2 * r) = v.val ∨
          (2 * j.val + (off + a)) % (2 * r) = v.val))).toFinset =
        Finset.univ.filter (fun j : Fin r => (2 * j.val + off) % (2 * r) = v.val) ∪
        Finset.univ.filter (fun j : Fin r => (2 * j.val + (off + a)) % (2 * r) = v.val) := by
      ext j; simp
    rw [hset]
    have hdisj : Disjoint
        (Finset.univ.filter (fun j : Fin r => (2 * j.val + off) % (2 * r) = v.val))
        (Finset.univ.filter (fun j : Fin r => (2 * j.val + (off + a)) % (2 * r) = v.val)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have ha1 := (Finset.mem_filter.mp h1).2
      have ha2 := (Finset.mem_filter.mp h2).2
      have hp1 : (2 * j.val + off) % 2 = v.val % 2 := by
        rw [← Nat.mod_mod_of_dvd (2 * j.val + off) (⟨r, rfl⟩ : 2 ∣ 2 * r), ha1]
      have hp2 : (2 * j.val + (off + a)) % 2 = v.val % 2 := by
        rw [← Nat.mod_mod_of_dvd (2 * j.val + (off + a)) (⟨r, rfl⟩ : 2 ∣ 2 * r), ha2]
      rcases hodd with ⟨m, hm⟩; omega
    rw [Finset.card_union_of_disjoint hdisj, hshift_card off v, hshift_card (off + a) v]
    rcases hodd with ⟨m, hm⟩
    by_cases hp : v.val % 2 = off % 2
    · have hp2 : v.val % 2 ≠ (off + a) % 2 := by omega
      rw [if_pos hp, if_neg hp2]
    · have hp2 : v.val % 2 = (off + a) % 2 := by omega
      rw [if_neg hp, if_pos hp2]
  · -- `Even a → ∀ v, endCount L (Sum.inr v) = if v.val % 2 = off % 2 then 2 else 0`
    intro hev v
    unfold endCount; rw [List.countP_map]
    have hpred : (fun j : Fin r => decide (Sum.inr v = (P j).fst ∨ Sum.inr v = (P j).snd)) =
        (fun j : Fin r => decide ((2 * j.val + off) % (2 * r) = v.val ∨
          (2 * j.val + (off + a)) % (2 * r) = v.val)) := by
      funext j
      apply decide_eq_decide.mpr
      simp only [P, bipZigzagPiece, Sum.inr.injEq, Fin.ext_iff, Nat.add_assoc]
      exact ⟨fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
             fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
    change (List.finRange r).countP
      (fun j => decide (Sum.inr v = (P j).fst ∨ Sum.inr v = (P j).snd)) = _
    rw [hpred, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _)]
    have hset : ((List.finRange r).filter
        (fun j : Fin r => decide ((2 * j.val + off) % (2 * r) = v.val ∨
          (2 * j.val + (off + a)) % (2 * r) = v.val))).toFinset =
        Finset.univ.filter (fun j : Fin r => (2 * j.val + off) % (2 * r) = v.val) ∪
        Finset.univ.filter (fun j : Fin r => (2 * j.val + (off + a)) % (2 * r) = v.val) := by
      ext j; simp
    rw [hset]
    have hdisj : Disjoint
        (Finset.univ.filter (fun j : Fin r => (2 * j.val + off) % (2 * r) = v.val))
        (Finset.univ.filter (fun j : Fin r => (2 * j.val + (off + a)) % (2 * r) = v.val)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have ha1 := (Finset.mem_filter.mp h1).2
      have ha2 := (Finset.mem_filter.mp h2).2
      have heq := ha1.trans ha2.symm
      have hdvd : 2 * r ∣ a := by
        have h := (Nat.modEq_iff_dvd' (by omega : 2 * j.val + off ≤ 2 * j.val + (off + a))).mp heq
        have hsub : 2 * j.val + (off + a) - (2 * j.val + off) = a := by omega
        rwa [hsub] at h
      have := Nat.le_of_dvd ha hdvd; omega
    rw [Finset.card_union_of_disjoint hdisj, hshift_card off v, hshift_card (off + a) v]
    rcases hev with ⟨m, hm⟩
    have hpar_eq : (off + a) % 2 = off % 2 := by omega
    rw [hpar_eq]
    by_cases hp : v.val % 2 = off % 2 <;> simp [hp]

/-! ### Reusable `PathPiece` Mapping & Flattening Utilities -/

/-- Push a `PathPiece G₁` forward along an injective graph homomorphism `f : G₁ →g G₂`. -/
def mapPathPiece {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : G₁ →g G₂) (hf : Function.Injective f) (P : PathPiece G₁) : PathPiece G₂ where
  fst := f P.fst
  snd := f P.snd
  walk := P.walk.map f
  isPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact P.isPath.support_nodup.map hf
  ne_ends := fun h => P.ne_ends (hf h)

lemma mapPathPiece_edges {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : G₁ →g G₂) (hf : Function.Injective f) (P : PathPiece G₁) :
    (mapPathPiece f hf P).walk.toSubgraph.edgeSet = Sym2.map f '' P.walk.toSubgraph.edgeSet := by
  ext e
  simp only [mapPathPiece, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map,
    Set.mem_image]

lemma pairwiseEdgeDisj_mapHom {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : G₁ →g G₂) (hf : Function.Injective f) {L : List (PathPiece G₁)}
    (hL : PairwiseEdgeDisj L) : PairwiseEdgeDisj (L.map (mapPathPiece f hf)) := by
  rw [PairwiseEdgeDisj, List.pairwise_map]
  refine hL.imp fun {P Q} hPQ => ?_
  rw [mapPathPiece_edges, mapPathPiece_edges]
  exact Set.disjoint_image_of_injective (Sym2.map.injective hf) hPQ

lemma edgeUnion_mapHom {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : G₁ →g G₂) (hf : Function.Injective f) (L : List (PathPiece G₁)) :
    edgeUnion (L.map (mapPathPiece f hf)) = Sym2.map f '' edgeUnion L := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, List.mem_map, exists_prop, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, he⟩
    rw [mapPathPiece_edges] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    exact ⟨e₀, ⟨P, hP, he₀⟩, rfl⟩
  · rintro ⟨e₀, ⟨P, hP, he₀⟩, rfl⟩
    refine ⟨mapPathPiece f hf P, ⟨P, hP, rfl⟩, ?_⟩
    rw [mapPathPiece_edges]
    exact ⟨e₀, he₀, rfl⟩

lemma endCount_mapHom {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : G₁ →g G₂) (hf : Function.Injective f) (L : List (PathPiece G₁)) (x : V) :
    endCount (L.map (mapPathPiece f hf)) (f x) = endCount L x := by
  induction L with
  | nil => simp [endCount_nil]
  | cons P t ih =>
    simp only [List.map_cons, endCount_cons, ih, mapPathPiece]
    have hiff : (f x = f P.fst ∨ f x = f P.snd) ↔ (x = P.fst ∨ x = P.snd) := by
      simp [hf.eq_iff]
    simp [hiff]

lemma endCount_mapHom_not_mem {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : G₁ →g G₂) (hf : Function.Injective f) (L : List (PathPiece G₁)) (y : W)
    (hy : ∀ x : V, f x ≠ y) :
    endCount (L.map (mapPathPiece f hf)) y = 0 := by
  induction L with
  | nil => simp [endCount_nil]
  | cons P t ih =>
    simp only [List.map_cons, endCount_cons, ih, mapPathPiece]
    have h1 : y ≠ f P.fst := (hy P.fst).symm
    have h2 : y ≠ f P.snd := (hy P.snd).symm
    simp [h1, h2]

lemma pairwiseEdgeDisj_append_of_disj {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (h1 : PairwiseEdgeDisj L₁) (h2 : PairwiseEdgeDisj L₂)
    (h12 : Disjoint (edgeUnion L₁) (edgeUnion L₂)) :
    PairwiseEdgeDisj (L₁ ++ L₂) := by
  rw [PairwiseEdgeDisj, List.pairwise_append]
  refine ⟨h1, h2, fun P hP Q hQ => ?_⟩
  rw [Set.disjoint_left] at h12 ⊢
  intro e heP heQ
  exact h12 (Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩) (Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩)

lemma edgeUnion_flatten {V : Type*} {G : SimpleGraph V} (Ls : List (List (PathPiece G))) :
    edgeUnion Ls.flatten = ⋃ L ∈ Ls, edgeUnion L := by
  induction Ls with
  | nil => simp [edgeUnion]
  | cons L t ih =>
    rw [List.flatten_cons, C5BlockReduction.edgeUnion_append, ih]
    ext e; simp

lemma endCount_flatten {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (Ls : List (List (PathPiece G))) (x : V) :
    endCount Ls.flatten x = (Ls.map (fun L => endCount L x)).sum := by
  induction Ls with
  | nil => simp [endCount_nil]
  | cons L t ih =>
    rw [List.flatten_cons, C5BlockReduction.endCount_append, ih, List.map_cons, List.sum_cons]

lemma pairwiseEdgeDisj_flatten {V : Type*} {G : SimpleGraph V} (Ls : List (List (PathPiece G)))
    (hEach : ∀ L ∈ Ls, PairwiseEdgeDisj L)
    (hPair : Ls.Pairwise (fun L₁ L₂ => Disjoint (edgeUnion L₁) (edgeUnion L₂))) :
    PairwiseEdgeDisj Ls.flatten := by
  induction Ls with
  | nil => simp [PairwiseEdgeDisj]
  | cons L t ih =>
    rw [List.pairwise_cons] at hPair
    rw [List.flatten_cons]
    refine pairwiseEdgeDisj_append_of_disj (hEach L (by simp))
      (ih (fun L' hL' => hEach L' (by simp [hL'])) hPair.2) ?_
    rw [edgeUnion_flatten, Set.disjoint_iUnion₂_right]
    exact fun L' hL' => hPair.1 L' hL'

lemma sym2_inl_inr_eq {a b : ℕ} {u₁ u₂ : Fin a} {v₁ v₂ : Fin b}
    (h : s((Sum.inl u₁ : Fin a ⊕ Fin b), Sum.inr v₁) = s(Sum.inl u₂, Sum.inr v₂)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, or_false] at h
  exact h

lemma sym2_inr_inl_eq {a b : ℕ} {v₁ v₂ : Fin b} {u₁ u₂ : Fin a}
    (h : s((Sum.inr v₁ : Fin a ⊕ Fin b), Sum.inl u₁) = s(Sum.inr v₂, Sum.inl u₂)) :
    v₁ = v₂ ∧ u₁ = u₂ := by
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_false, or_false] at h
  exact h

lemma cb_degree_inl (a b : ℕ) (u : Fin a) :
    (completeBipartite a b).degree (Sum.inl u) = b := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hS : (completeBipartite a b).neighborFinset (Sum.inl u) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; rw [SimpleGraph.mem_neighborFinset]; cases x with
    | inl _ => simp [completeBipartite]
    | inr v => simp [completeBipartite]
  rw [hS, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma cb_degree_inr (a b : ℕ) (v : Fin b) :
    (completeBipartite a b).degree (Sum.inr v) = a := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hS : (completeBipartite a b).neighborFinset (Sum.inr v) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x; rw [SimpleGraph.mem_neighborFinset]; cases x with
    | inl u => simp [completeBipartite]
    | inr _ => simp [completeBipartite]
  rw [hS, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-! ### Case 2: `K_{a, 2*r}` with `2 ≤ a < 2 * r` -/

lemma pTree_cb_lt_even (a r : ℕ) (ha : 2 ≤ a) (har : a < 2 * r) :
    PTree (completeBipartite a (2 * r)) := by
  classical
  have hr : 0 < r := by omega
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
  let L_base (off : ℕ) :=
    (List.finRange (r' + 1)).map
      (fun j : Fin (r' + 1) => bipZigzagPiece a (2 * (r' + 1)) (by omega) har (2 * j.val + off))
  have hsplit : ∀ off : ℕ, ∃ L' : List (PathPiece (completeBipartite a (2 * (r' + 1)))),
      IsPathListDecomp (completeBipartite a (2 * (r' + 1))) L' ∧
      (∀ u : Fin a, endCount L' (Sum.inl u) = 2) ∧
      (∀ v : Fin (2 * (r' + 1)), endCount L' (Sum.inr v) = endCount (L_base off) (Sum.inr v)) := by
    intro off
    have hbase := bipZigzag_decomp_even a (r' + 1) (by omega) har off
    obtain ⟨hD, hInl, _, _⟩ := hbase
    have hcons : L_base off =
        bipZigzagPiece a (2 * (r' + 1)) (by omega) har off ::
          ((List.finRange r').map Fin.succ).map
            (fun j : Fin (r' + 1) => bipZigzagPiece a (2 * (r' + 1)) (by omega) har (2 * j.val + off)) := by
      simp [L_base, List.finRange_succ]
    set P₀ := bipZigzagPiece a (2 * (r' + 1)) (by omega) har off
    set Ltail := ((List.finRange r').map Fin.succ).map
      (fun j : Fin (r' + 1) => bipZigzagPiece a (2 * (r' + 1)) (by omega) har (2 * j.val + off))
    obtain ⟨Ls, hLs_disj, hLs_edges, hLs_inl, hLs_inr⟩ :=
      bipZigzagPiece_split_inl a (2 * (r' + 1)) (by omega) har off
    refine ⟨Ls ++ Ltail, ⟨?_, ?_⟩, ?_, ?_⟩
    · have hpw : PairwiseEdgeDisj (P₀ :: Ltail) := hcons ▸ hD.1
      rw [PairwiseEdgeDisj, List.pairwise_cons] at hpw
      refine pairwiseEdgeDisj_append_of_disj hLs_disj hpw.2 ?_
      rw [hLs_edges, edgeUnion, Set.disjoint_iUnion₂_right]
      exact hpw.1
    · rw [C5BlockReduction.edgeUnion_append, hLs_edges, ← edgeUnion_cons, ← hcons]
      exact hD.2
    · intro u
      have htail0 : endCount Ltail (Sum.inl u) = 0 := by
        have h0 : endCount (L_base off) (Sum.inl u) = 0 := hInl u
        rw [hcons, endCount_cons] at h0; omega
      rw [C5BlockReduction.endCount_append, hLs_inl u, htail0]
    · intro v
      rw [C5BlockReduction.endCount_append, hLs_inr v, hcons, endCount_cons, endCount_cons, endCount_nil]
      dsimp only [P₀]; omega
  rcases Nat.even_or_odd a with hev | hodd
  · obtain ⟨hD0, hInl0, _, hEv0⟩ := bipZigzag_decomp_even a (r' + 1) (by omega) har 0
    obtain ⟨_, _, _, hEv1⟩ := bipZigzag_decomp_even a (r' + 1) (by omega) har 1
    obtain ⟨L₂, hD2, hInl2, hInr2⟩ := hsplit 1
    refine pTree_of_complementary_pair _ hD0 hD2 ?_
    rintro (u | v)
    · rw [hInl0 u, hInl2 u]
    · rw [hEv0 hev v, hInr2 v, hEv1 hev v]
      have hv : v.val % 2 = 0 ∨ v.val % 2 = 1 := by omega
      rcases hv with h | h <;> simp [h]
  · obtain ⟨hD0, hInl0, hOdd0, _⟩ := bipZigzag_decomp_even a (r' + 1) (by omega) har 0
    obtain ⟨L₂, hD2, hInl2, hInr2⟩ := hsplit 0
    refine pTree_of_complementary_pair _ hD0 hD2 ?_
    rintro (u | v)
    · rw [hInl0 u, hInl2 u]
    · rw [hOdd0 hodd v, hInr2 v, hOdd0 hodd v]

/-! ### Case 3: `K_{2*r, 2*r}` (`1 ≤ r`) -/

lemma pTree_cb_eq_even (r : ℕ) (hr : 1 ≤ r) :
    PTree (completeBipartite (2 * r) (2 * r)) := by
  classical
  let embL : completeBipartite (2 * r - 1) (2 * r) →g completeBipartite (2 * r) (2 * r) :=
    { toFun := Sum.map (Fin.castLE (by omega)) id
      map_rel' := by rintro (_ | _) (_ | _) h <;> exact h }
  have hembL : Function.Injective embL :=
    Function.Injective.sumMap (Fin.castLE_injective _) Function.injective_id
  obtain ⟨hD_base, hInl_base, hOdd_base, _⟩ :=
    bipZigzag_decomp_even (2 * r - 1) r (by omega) (by omega) 0
  set L_base := (List.finRange r).map
    (fun j : Fin r => bipZigzagPiece (2 * r - 1) (2 * r) (by omega) (by omega) (2 * j.val + 0))
  set L_emb := L_base.map (mapPathPiece embL hembL)
  have hLemb_edges : edgeUnion L_emb =
      {e ∈ (completeBipartite (2 * r) (2 * r)).edgeSet |
        ∀ v : Fin (2 * r), e ≠ s(Sum.inl ⟨2 * r - 1, by omega⟩, Sum.inr v)} := by
    rw [edgeUnion_mapHom, hD_base.2]
    ext e
    simp only [Set.mem_image, Set.mem_ofPred]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with | _ a₀ b₀ =>
      simp only [SimpleGraph.mem_edgeSet, Sym2.map_mk] at he₀ ⊢
      cases a₀ with
      | inl u =>
        cases b₀ with
        | inl _ => exact absurd he₀ (by simp [completeBipartite])
        | inr v =>
          refine ⟨trivial, fun v' h => ?_⟩
          have hu := congrArg Fin.val (sym2_inl_inr_eq h).1; dsimp [embL] at hu; omega
      | inr v =>
        cases b₀ with
        | inl u =>
          refine ⟨trivial, fun v' h => ?_⟩
          rw [Sym2.eq_swap] at h
          have hu := congrArg Fin.val (sym2_inl_inr_eq h).1; dsimp [embL] at hu; omega
        | inr _ => exact absurd he₀ (by simp [completeBipartite])
    · induction e using Sym2.ind with | _ x y =>
      rintro ⟨hxy, hne⟩
      cases x with
      | inl u =>
        cases y with
        | inl _ => exact absurd hxy (by simp [completeBipartite])
        | inr v =>
          have hu_lt : u.val < 2 * r - 1 := by
            by_contra hge
            have hu_eq : u = ⟨2 * r - 1, by omega⟩ := Fin.ext (by dsimp; have := u.isLt; omega)
            exact hne v (by rw [hu_eq])
          refine ⟨s(Sum.inl ⟨u.val, hu_lt⟩, Sum.inr v), trivial, ?_⟩
          simp [embL]
      | inr v =>
        cases y with
        | inl u =>
          have hu_lt : u.val < 2 * r - 1 := by
            by_contra hge
            have hu_eq : u = ⟨2 * r - 1, by omega⟩ := Fin.ext (by dsimp; have := u.isLt; omega)
            exact hne v (by rw [hu_eq, Sym2.eq_swap])
          refine ⟨s(Sum.inr v, Sum.inl ⟨u.val, hu_lt⟩), trivial, ?_⟩
          simp [embL]
        | inr _ => exact absurd hxy (by simp [completeBipartite])
  -- Star 2-edge paths through `u_last := inl ⟨2*r - 1, _⟩`
  let Q (j : Fin r) : PathPiece (completeBipartite (2 * r) (2 * r)) :=
    ⟨Sum.inr ⟨2 * j.val, by omega⟩, Sum.inr ⟨2 * j.val + 1, by omega⟩,
      Walk.cons (cb_adj_rl _ ⟨2 * r - 1, by omega⟩)
        (Walk.cons (cb_adj_lr ⟨2 * r - 1, by omega⟩ _) Walk.nil),
      Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp))
        (by simp [Fin.ext_iff]),
      by simp [Fin.ext_iff]⟩
  let L_star := (List.finRange r).map Q
  have hQ_edges : ∀ j : Fin r, (Q j).walk.toSubgraph.edgeSet =
      {s(Sum.inl ⟨2 * r - 1, by omega⟩, Sum.inr ⟨2 * j.val, by omega⟩),
       s(Sum.inl ⟨2 * r - 1, by omega⟩, Sum.inr ⟨2 * j.val + 1, by omega⟩)} := by
    intro j; ext e
    simp only [Q, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (rfl | rfl)
    · exact Or.inl Sym2.eq_swap
    · exact Or.inr rfl
    · exact Or.inl Sym2.eq_swap
    · exact Or.inr rfl
  have hLstar_disj : PairwiseEdgeDisj L_star := by
    rw [PairwiseEdgeDisj, List.pairwise_map]
    refine (List.nodup_finRange r).imp fun {j₁ j₂} hjne => ?_
    rw [hQ_edges j₁, hQ_edges j₂, Set.disjoint_left]
    rintro e (rfl | rfl) (h | h) <;>
    · have hv := congrArg Fin.val (sym2_inl_inr_eq h).2; dsimp at hv
      exact hjne (Fin.ext (by omega))
  have hLstar_edges : edgeUnion L_star =
      {e | ∃ v : Fin (2 * r), e = s(Sum.inl ⟨2 * r - 1, by omega⟩, Sum.inr v)} := by
    ext e
    simp only [L_star, edgeUnion, Set.mem_iUnion, List.mem_map, List.mem_finRange, true_and,
      exists_prop, Set.mem_ofPred]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hj⟩
      rw [hQ_edges j] at hj
      rcases hj with rfl | rfl
      · exact ⟨⟨2 * j.val, by omega⟩, rfl⟩
      · exact ⟨⟨2 * j.val + 1, by omega⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      refine ⟨Q ⟨v.val / 2, by omega⟩, ⟨⟨v.val / 2, by omega⟩, rfl⟩, ?_⟩
      rw [hQ_edges]
      by_cases hp : v.val % 2 = 0
      · left; congr 2; ext; dsimp; omega
      · right; congr 2; ext; dsimp; omega
  let L₁ := L_emb ++ L_star
  have hD₁ : IsPathListDecomp (completeBipartite (2 * r) (2 * r)) L₁ := by
    refine ⟨pairwiseEdgeDisj_append_of_disj (pairwiseEdgeDisj_mapHom embL hembL hD_base.1) hLstar_disj ?_, ?_⟩
    · rw [hLemb_edges, hLstar_edges, Set.disjoint_left]
      rintro e ⟨_, hne⟩ ⟨v, rfl⟩; exact hne v rfl
    · rw [C5BlockReduction.edgeUnion_append, hLemb_edges, hLstar_edges]
      ext e; simp only [Set.mem_union, Set.mem_ofPred]
      constructor
      · rintro (⟨he, _⟩ | ⟨v, rfl⟩)
        · exact he
        · exact trivial
      · intro he
        by_cases h : ∃ v : Fin (2 * r), e = s(Sum.inl ⟨2 * r - 1, by omega⟩, Sum.inr v)
        · exact Or.inr h
        · exact Or.inl ⟨he, fun v hv => h ⟨v, hv⟩⟩
  have hL₁_inl : ∀ u : Fin (2 * r), endCount L₁ (Sum.inl u) = 0 := by
    intro u
    rw [show L₁ = L_emb ++ L_star from rfl, C5BlockReduction.endCount_append]
    have h1 : endCount L_emb (Sum.inl u) = 0 := by
      by_cases hu : u.val < 2 * r - 1
      · have hEq : Sum.inl u = embL (Sum.inl ⟨u.val, hu⟩) := by simp [embL]
        rw [hEq, endCount_mapHom, hInl_base]
      · refine endCount_mapHom_not_mem embL hembL L_base _ ?_
        rintro (u₀ | v₀) h
        · have hu₀ := u₀.isLt
          have hval : u₀.val = u.val := by
            have := congrArg (fun x => match x with | Sum.inl a => a.val | Sum.inr _ => 0) h
            simpa [embL] using this
          omega
        · simp [embL] at h
    have h2 : endCount L_star (Sum.inl u) = 0 := by
      unfold endCount; rw [List.countP_map, List.countP_eq_zero]
      intro j _; simp [Q]
    omega
  have hL₁_inr : ∀ v : Fin (2 * r), endCount L₁ (Sum.inr v) = 2 := by
    intro v
    rw [show L₁ = L_emb ++ L_star from rfl, C5BlockReduction.endCount_append]
    have h1 : endCount L_emb (Sum.inr v) = 1 := by
      have hEq : Sum.inr v = embL (Sum.inr v) := rfl
      rw [hEq, endCount_mapHom, hOdd_base ⟨r - 1, by omega⟩ v]
    have h2 : endCount L_star (Sum.inr v) = 1 := by
      unfold endCount; rw [List.countP_map]
      have hpred : (fun j : Fin r => decide (Sum.inr v = (Q j).fst ∨ Sum.inr v = (Q j).snd)) =
          (fun j : Fin r => decide (j = ⟨v.val / 2, by omega⟩)) := by
        funext j; apply decide_eq_decide.mpr
        simp only [Q, Sum.inr.injEq, Fin.ext_iff]; omega
      change (List.finRange r).countP
        (fun j => decide (Sum.inr v = (Q j).fst ∨ Sum.inr v = (Q j).snd)) = 1
      rw [hpred, List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _)]
      have hF : ((List.finRange r).filter (fun j : Fin r => decide (j = ⟨v.val / 2, by omega⟩))).toFinset =
          {⟨v.val / 2, by omega⟩} := by ext j; simp
      rw [hF, Finset.card_singleton]
    omega
  -- Swap `L₁` via `cbSwapIso (2*r) (2*r)` to obtain complementary `L₂`!
  let sw := cbSwapIso (2 * r) (2 * r)
  let L₂ := L₁.map (mapPathPiece sw.toHom sw.injective)
  have hD₂ : IsPathListDecomp (completeBipartite (2 * r) (2 * r)) L₂ := by
    refine ⟨pairwiseEdgeDisj_mapHom sw.toHom sw.injective hD₁.1, ?_⟩
    rw [edgeUnion_mapHom, hD₁.2]
    ext e
    simp only [Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with | _ a₀ b₀ =>
      exact sw.map_rel_iff.mpr he₀
    · induction e using Sym2.ind with | _ x y =>
      intro hxy
      refine ⟨s(sw.symm x, sw.symm y), sw.symm.map_rel_iff.mpr hxy, ?_⟩
      simp [Sym2.map_mk]
  refine pTree_of_complementary_pair _ hD₁ hD₂ ?_
  rintro (u | v)
  · have hEq : Sum.inl u = sw.toHom (Sum.inr u) := rfl
    rw [hL₁_inl u, hEq, endCount_mapHom, hL₁_inr u]
  · have hEq : Sum.inr v = sw.toHom (Sum.inl v) := rfl
    rw [hL₁_inr v, hEq, endCount_mapHom, hL₁_inl v]

/-! ### Case 4: `K_{2*m, 2*r + 1}` with `1 ≤ m < r` -/

lemma pTree_cb_even_odd_lt (m r : ℕ) (hm : 1 ≤ m) (hmr : m < r) :
    PTree (completeBipartite (2 * m) (2 * r + 1)) := by
  classical
  let embR : completeBipartite (2 * m) (2 * r) →g completeBipartite (2 * m) (2 * r + 1) :=
    { toFun := Sum.map id Fin.castSucc
      map_rel' := by rintro (_ | _) (_ | _) h <;> exact h }
  have hembR : Function.Injective embR :=
    Function.Injective.sumMap Function.injective_id (Fin.castSucc_injective _)
  let bStar : Fin (2 * m) ⊕ Fin (2 * r + 1) := Sum.inr (Fin.last (2 * r))
  let L_base (off : ℕ) :=
    (List.finRange r).map
      (fun j : Fin r => bipZigzagPiece (2 * m) (2 * r) (by omega) (by omega) (2 * j.val + off))
  let L_emb (off : ℕ) := (L_base off).map (mapPathPiece embR hembR)
  have hLemb_edges : ∀ off : ℕ, edgeUnion (L_emb off) =
      {e ∈ (completeBipartite (2 * m) (2 * r + 1)).edgeSet |
        ∀ u : Fin (2 * m), e ≠ s(Sum.inl u, bStar)} := by
    intro off
    have hD := (bipZigzag_decomp_even (2 * m) r (by omega) (by omega) off).1
    rw [edgeUnion_mapHom, hD.2]
    ext e
    simp only [Set.mem_image, Set.mem_ofPred]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with | _ a₀ b₀ =>
      simp only [SimpleGraph.mem_edgeSet, Sym2.map_mk] at he₀ ⊢
      cases a₀ with
      | inl u =>
        cases b₀ with
        | inl _ => exact absurd he₀ (by simp [completeBipartite])
        | inr v =>
          refine ⟨trivial, fun u' h => ?_⟩
          have hv := congrArg Fin.val (sym2_inl_inr_eq h).2; simp at hv; omega
      | inr v =>
        cases b₀ with
        | inl u =>
          refine ⟨trivial, fun u' h => ?_⟩
          rw [Sym2.eq_swap] at h
          have hv := congrArg Fin.val (sym2_inl_inr_eq h).2; simp at hv; omega
        | inr _ => exact absurd he₀ (by simp [completeBipartite])
    · induction e using Sym2.ind with | _ x y =>
      rintro ⟨hxy, hne⟩
      cases x with
      | inl u =>
        cases y with
        | inl _ => exact absurd hxy (by simp [completeBipartite])
        | inr v =>
          have hv_lt : v.val < 2 * r := by
            by_contra hge
            have hv_eq : v = Fin.last (2 * r) := Fin.ext (by simp; omega)
            exact hne u (by simp [bStar, hv_eq])
          refine ⟨s(Sum.inl u, Sum.inr ⟨v.val, hv_lt⟩), trivial, ?_⟩
          simp [embR]
      | inr v =>
        cases y with
        | inl u =>
          have hv_lt : v.val < 2 * r := by
            by_contra hge
            have hv_eq : v = Fin.last (2 * r) := Fin.ext (by simp; omega)
            exact hne u (by rw [Sym2.eq_swap]; simp [bStar, hv_eq])
          refine ⟨s(Sum.inr ⟨v.val, hv_lt⟩, Sum.inl u), trivial, ?_⟩
          simp [embR]
        | inr _ => exact absurd hxy (by simp [completeBipartite])
  -- Star decomposition 1: `m` 2-edge paths through `bStar`
  let Q2 (j : Fin m) : PathPiece (completeBipartite (2 * m) (2 * r + 1)) :=
    ⟨Sum.inl ⟨2 * j.val, by omega⟩, Sum.inl ⟨2 * j.val + 1, by omega⟩,
      Walk.cons (cb_adj_lr _ (Fin.last (2 * r)))
        (Walk.cons (cb_adj_rl (Fin.last (2 * r)) _) Walk.nil),
      Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp))
        (by simp [Fin.ext_iff]),
      by simp [Fin.ext_iff]⟩
  have hQ2_edges : ∀ j : Fin m, (Q2 j).walk.toSubgraph.edgeSet =
      {s(Sum.inl ⟨2 * j.val, by omega⟩, bStar),
       s(Sum.inl ⟨2 * j.val + 1, by omega⟩, bStar)} := by
    intro j; ext e
    simp only [Q2, bStar, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr Sym2.eq_swap
    · exact Or.inl rfl
    · exact Or.inr Sym2.eq_swap
  let L_star₁ := (List.finRange m).map Q2
  have hStar₁_disj : PairwiseEdgeDisj L_star₁ := by
    rw [PairwiseEdgeDisj, List.pairwise_map]
    refine (List.nodup_finRange m).imp fun {j₁ j₂} hjne => ?_
    rw [hQ2_edges j₁, hQ2_edges j₂, Set.disjoint_left]
    rintro e (rfl | rfl) (h | h) <;>
    · have hu := congrArg Fin.val (sym2_inl_inr_eq h).1; dsimp at hu
      exact hjne (Fin.ext (by omega))
  have hStar₁_edges : edgeUnion L_star₁ =
      {e | ∃ u : Fin (2 * m), e = s(Sum.inl u, bStar)} := by
    ext e
    simp only [L_star₁, edgeUnion, Set.mem_iUnion, List.mem_map, List.mem_finRange, true_and,
      exists_prop, Set.mem_ofPred]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hj⟩
      rw [hQ2_edges j] at hj
      rcases hj with rfl | rfl
      · exact ⟨⟨2 * j.val, by omega⟩, rfl⟩
      · exact ⟨⟨2 * j.val + 1, by omega⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      refine ⟨Q2 ⟨u.val / 2, by omega⟩, ⟨⟨u.val / 2, by omega⟩, rfl⟩, ?_⟩
      rw [hQ2_edges]
      by_cases hp : u.val % 2 = 0
      · left; congr 2; ext; dsimp; omega
      · right; congr 2; ext; dsimp; omega
  -- Star decomposition 2: split the LAST 2-edge path `Q2 ⟨m - 1, _⟩` into two 1-edge paths!
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', hm_eq⟩
  let E₁ : PathPiece (completeBipartite (2 * m) (2 * r + 1)) :=
    ⟨Sum.inl ⟨2 * m', by omega⟩, bStar,
      Walk.cons (cb_adj_lr _ _) Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [bStar]), by simp [bStar]⟩
  let E₂ : PathPiece (completeBipartite (2 * m) (2 * r + 1)) :=
    ⟨Sum.inl ⟨2 * m' + 1, by omega⟩, bStar,
      Walk.cons (cb_adj_lr _ _) Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [bStar]), by simp [bStar]⟩
  let L_star₂_head := (List.finRange m').map (fun j : Fin m' => Q2 ⟨j.val, by omega⟩)
  let L_star₂ := E₁ :: E₂ :: L_star₂_head
  have hE₁_e : E₁.walk.toSubgraph.edgeSet = {s(Sum.inl ⟨2 * m', by omega⟩, bStar)} := by
    ext e; simp [E₁, bStar]
  have hE₂_e : E₂.walk.toSubgraph.edgeSet = {s(Sum.inl ⟨2 * m' + 1, by omega⟩, bStar)} := by
    ext e; simp [E₂, bStar]
  have hStar₂_disj : PairwiseEdgeDisj L_star₂ := by
    rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hP'
      · rw [hE₁_e, hE₂_e, Set.disjoint_singleton]
        intro h
        have hu := congrArg Fin.val (sym2_inl_inr_eq h).1; dsimp at hu; omega
      · rcases List.mem_map.mp hP' with ⟨j, _, rfl⟩
        rw [hE₁_e, hQ2_edges, Set.disjoint_singleton_left]
        rintro (h | h) <;>
        · have hu := congrArg Fin.val (sym2_inl_inr_eq h).1; dsimp at hu; have := j.isLt; omega
    · intro P hP'
      rcases List.mem_map.mp hP' with ⟨j, _, rfl⟩
      rw [hE₂_e, hQ2_edges, Set.disjoint_singleton_left]
      rintro (h | h) <;>
      · have hu := congrArg Fin.val (sym2_inl_inr_eq h).1; dsimp at hu; have := j.isLt; omega
    · rw [List.pairwise_map]
      refine (List.nodup_finRange m').imp fun {j₁ j₂} hjne => ?_
      rw [hQ2_edges, hQ2_edges, Set.disjoint_left]
      rintro e (rfl | rfl) (h | h) <;>
      · have hu := congrArg Fin.val (sym2_inl_inr_eq h).1; dsimp at hu; exact hjne (Fin.ext (by omega))
  have hStar₂_edges : edgeUnion L_star₂ =
      {e | ∃ u : Fin (2 * m), e = s(Sum.inl u, bStar)} := by
    ext e
    rw [show L_star₂ = E₁ :: E₂ :: L_star₂_head from rfl, edgeUnion_cons, edgeUnion_cons,
        hE₁_e, hE₂_e]
    simp only [L_star₂_head, Set.mem_union, Set.mem_singleton_iff, edgeUnion, Set.mem_iUnion,
      List.mem_map, List.mem_finRange, true_and, exists_prop, Set.mem_ofPred]
    constructor
    · rintro (rfl | rfl | ⟨_, ⟨j, rfl⟩, hj⟩)
      · exact ⟨⟨2 * m', by omega⟩, rfl⟩
      · exact ⟨⟨2 * m' + 1, by omega⟩, rfl⟩
      · rw [hQ2_edges] at hj
        rcases hj with rfl | rfl
        · exact ⟨⟨2 * j.val, by omega⟩, rfl⟩
        · exact ⟨⟨2 * j.val + 1, by omega⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      by_cases h1 : u.val = 2 * m'
      · left; congr 2; ext; dsimp; omega
      · by_cases h2 : u.val = 2 * m' + 1
        · right; left; congr 2; ext; dsimp; omega
        · right; right
          refine ⟨Q2 ⟨u.val / 2, by omega⟩, ⟨⟨u.val / 2, by omega⟩, rfl⟩, ?_⟩
          rw [hQ2_edges]
          by_cases hp : u.val % 2 = 0
          · left; congr 2; ext; dsimp; omega
          · right; congr 2; ext; dsimp; omega
  -- Assemble `L₁` and `L₂`
  let L₁ := L_emb 0 ++ L_star₁
  let L₂ := L_emb 1 ++ L_star₂
  have hmkD : ∀ (off : ℕ) (Ls : List (PathPiece (completeBipartite (2 * m) (2 * r + 1)))),
      PairwiseEdgeDisj Ls →
      edgeUnion Ls = {e | ∃ u : Fin (2 * m), e = s(Sum.inl u, bStar)} →
      IsPathListDecomp (completeBipartite (2 * m) (2 * r + 1)) (L_emb off ++ Ls) := by
    intro off Ls hLs_disj hLs_edges
    have hD := (bipZigzag_decomp_even (2 * m) r (by omega) (by omega) off).1
    refine ⟨pairwiseEdgeDisj_append_of_disj (pairwiseEdgeDisj_mapHom embR hembR hD.1) hLs_disj ?_, ?_⟩
    · rw [hLemb_edges off, hLs_edges, Set.disjoint_left]
      rintro e ⟨_, hne⟩ ⟨u, rfl⟩; exact hne u rfl
    · rw [C5BlockReduction.edgeUnion_append, hLemb_edges off, hLs_edges]
      ext e; simp only [Set.mem_union, Set.mem_ofPred]
      constructor
      · rintro (⟨he, _⟩ | ⟨u, rfl⟩)
        · exact he
        · exact trivial
      · intro he
        by_cases h : ∃ u : Fin (2 * m), e = s(Sum.inl u, bStar)
        · exact Or.inr h
        · exact Or.inl ⟨he, fun u hu => h ⟨u, hu⟩⟩
  have hD₁ := hmkD 0 L_star₁ hStar₁_disj hStar₁_edges
  have hD₂ := hmkD 1 L_star₂ hStar₂_disj hStar₂_edges
  refine pTree_of_complementary_pair _ hD₁ hD₂ ?_
  rintro (u | v)
  · rw [C5BlockReduction.endCount_append, C5BlockReduction.endCount_append]
    have hemb0 : endCount (L_emb 0) (Sum.inl u) = 0 := by
      have hEq : Sum.inl u = embR (Sum.inl u) := rfl
      rw [hEq, endCount_mapHom, (bipZigzag_decomp_even (2 * m) r (by omega) (by omega) 0).2.1 u]
    have hemb1 : endCount (L_emb 1) (Sum.inl u) = 0 := by
      have hEq : Sum.inl u = embR (Sum.inl u) := rfl
      rw [hEq, endCount_mapHom, (bipZigzag_decomp_even (2 * m) r (by omega) (by omega) 1).2.1 u]
    have hs1 : endCount L_star₁ (Sum.inl u) = 1 := by
      unfold endCount; rw [List.countP_map]
      have hpred : (fun j : Fin m => decide (Sum.inl u = (Q2 j).fst ∨ Sum.inl u = (Q2 j).snd)) =
          (fun j : Fin m => decide (j = ⟨u.val / 2, by omega⟩)) := by
        funext j; apply decide_eq_decide.mpr
        simp only [Q2, Sum.inl.injEq, Fin.ext_iff]; omega
      change (List.finRange m).countP
        (fun j => decide (Sum.inl u = (Q2 j).fst ∨ Sum.inl u = (Q2 j).snd)) = 1
      rw [hpred, List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      have hF : ((List.finRange m).filter (fun j : Fin m => decide (j = ⟨u.val / 2, by omega⟩))).toFinset =
          {⟨u.val / 2, by omega⟩} := by ext j; simp
      rw [hF, Finset.card_singleton]
    have hs2 : endCount L_star₂ (Sum.inl u) = 1 := by
      rw [show L_star₂ = E₁ :: E₂ :: L_star₂_head from rfl, endCount_cons, endCount_cons]
      by_cases h1 : u.val = 2 * m'
      · have he1 : Sum.inl u = E₁.fst ∨ Sum.inl u = E₁.snd :=
          Or.inl (by simp [E₁, Fin.ext_iff, h1])
        have he2 : ¬(Sum.inl u = E₂.fst ∨ Sum.inl u = E₂.snd) := by
          simp [E₂, bStar, Fin.ext_iff]; omega
        have hhd : endCount L_star₂_head (Sum.inl u) = 0 := by
          unfold endCount; rw [List.countP_map, List.countP_eq_zero]
          intro j _
          dsimp only [Function.comp_apply, Q2]
          simp only [decide_eq_true_eq, Sum.inl.injEq, Fin.ext_iff]
          have := j.isLt; omega
        rw [if_pos he1, if_neg he2, hhd]
      · by_cases h2 : u.val = 2 * m' + 1
        · have he1 : ¬(Sum.inl u = E₁.fst ∨ Sum.inl u = E₁.snd) := by
            simp [E₁, bStar, Fin.ext_iff]; omega
          have he2 : Sum.inl u = E₂.fst ∨ Sum.inl u = E₂.snd :=
            Or.inl (by simp [E₂, Fin.ext_iff, h2])
          have hhd : endCount L_star₂_head (Sum.inl u) = 0 := by
            unfold endCount; rw [List.countP_map, List.countP_eq_zero]
            intro j _
            dsimp only [Function.comp_apply, Q2]
            simp only [decide_eq_true_eq, Sum.inl.injEq, Fin.ext_iff]
            have := j.isLt; omega
          rw [if_neg he1, if_pos he2, hhd]
        · have he1 : ¬(Sum.inl u = E₁.fst ∨ Sum.inl u = E₁.snd) := by
            simp [E₁, bStar, Fin.ext_iff]; omega
          have he2 : ¬(Sum.inl u = E₂.fst ∨ Sum.inl u = E₂.snd) := by
            simp [E₂, bStar, Fin.ext_iff]; omega
          have hhd : endCount L_star₂_head (Sum.inl u) = 1 := by
            unfold endCount; rw [List.countP_map]
            have hpred : (fun j : Fin m' =>
                decide (Sum.inl u = (Q2 ⟨j.val, by omega⟩).fst ∨
                  Sum.inl u = (Q2 ⟨j.val, by omega⟩).snd)) =
                (fun j : Fin m' => decide (j = ⟨u.val / 2, by omega⟩)) := by
              funext j; apply decide_eq_decide.mpr
              simp only [Q2, Sum.inl.injEq, Fin.ext_iff]; omega
            change (List.finRange m').countP
              (fun j : Fin m' => decide (Sum.inl u = (Q2 ⟨j.val, by omega⟩).fst ∨
                Sum.inl u = (Q2 ⟨j.val, by omega⟩).snd)) = 1
            rw [hpred, List.countP_eq_length_filter,
                ← List.toFinset_card_of_nodup ((List.nodup_finRange m').filter _)]
            have hF : ((List.finRange m').filter (fun j : Fin m' =>
                decide (j = ⟨u.val / 2, by omega⟩))).toFinset = {⟨u.val / 2, by omega⟩} := by
              ext j; simp
            rw [hF, Finset.card_singleton]
          rw [if_neg he1, if_neg he2, hhd]
    omega
  · rw [C5BlockReduction.endCount_append, C5BlockReduction.endCount_append]
    have hs1 : endCount L_star₁ (Sum.inr v) = 0 := by
      unfold endCount; rw [List.countP_map, List.countP_eq_zero]
      intro j _; simp [Q2]
    have hhd0 : endCount L_star₂_head (Sum.inr v) = 0 := by
      unfold endCount; rw [List.countP_map, List.countP_eq_zero]
      intro j _; simp [Q2]
    by_cases hv : v.val < 2 * r
    · have hEq : Sum.inr v = embR (Sum.inr ⟨v.val, hv⟩) := by simp [embR]
      have hemb0 : endCount (L_emb 0) (Sum.inr v) = if v.val % 2 = 0 then 2 else 0 := by
        rw [hEq, endCount_mapHom, (bipZigzag_decomp_even (2 * m) r (by omega) (by omega) 0).2.2.2 ⟨m, by omega⟩]
      have hemb1 : endCount (L_emb 1) (Sum.inr v) = if v.val % 2 = 1 then 2 else 0 := by
        rw [hEq, endCount_mapHom, (bipZigzag_decomp_even (2 * m) r (by omega) (by omega) 1).2.2.2 ⟨m, by omega⟩]
      have hs2 : endCount L_star₂ (Sum.inr v) = 0 := by
        rw [show L_star₂ = E₁ :: E₂ :: L_star₂_head from rfl, endCount_cons, endCount_cons, hhd0]
        have h1 : ¬(Sum.inr v = E₁.fst ∨ Sum.inr v = E₁.snd) := by
          simp [E₁, bStar, Fin.ext_iff]; omega
        have h2 : ¬(Sum.inr v = E₂.fst ∨ Sum.inr v = E₂.snd) := by
          simp [E₂, bStar, Fin.ext_iff]; omega
        rw [if_neg h1, if_neg h2]
      rw [hemb0, hemb1, hs1, hs2]
      have hp : v.val % 2 = 0 ∨ v.val % 2 = 1 := by omega
      rcases hp with h | h <;> simp [h]
    · have hvb : Sum.inr v = bStar := by
        simp only [bStar, Sum.inr.injEq, Fin.ext_iff, Fin.val_last]; have := v.isLt; omega
      have hnot : ∀ x : Fin (2 * m) ⊕ Fin (2 * r), embR x ≠ Sum.inr v := by
        rintro (u₀ | v₀) h
        · simp [embR] at h
        · have hv₀ := v₀.isLt
          have hval : v₀.val = v.val := by
            have := congrArg (fun x => match x with | Sum.inr a => a.val | Sum.inl _ => 0) h
            simpa [embR] using this
          omega
      have hemb0 : endCount (L_emb 0) (Sum.inr v) = 0 :=
        endCount_mapHom_not_mem embR hembR (L_base 0) (Sum.inr v) hnot
      have hemb1 : endCount (L_emb 1) (Sum.inr v) = 0 :=
        endCount_mapHom_not_mem embR hembR (L_base 1) (Sum.inr v) hnot
      have hs2 : endCount L_star₂ (Sum.inr v) = 2 := by
        rw [show L_star₂ = E₁ :: E₂ :: L_star₂_head from rfl, endCount_cons, endCount_cons, hhd0]
        have h1 : Sum.inr v = E₁.fst ∨ Sum.inr v = E₁.snd := Or.inr hvb
        have h2 : Sum.inr v = E₂.fst ∨ Sum.inr v = E₂.snd := Or.inr hvb
        rw [if_pos h1, if_pos h2]
      omega

/-! ### Case 5: `K_{2*r, 2*r + 1}` (`1 ≤ r`) via Hamiltonian Cycle Decomposition + Star Splitting! -/

lemma edgeSet_rotate {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v u : V}
    (c : G.Walk v v) (hu : u ∈ c.support) :
    (c.rotate u hu).toSubgraph.edgeSet = c.toSubgraph.edgeSet := by
  ext e
  rw [Walk.mem_edges_toSubgraph, Walk.mem_edges_toSubgraph]
  change e ∈ ((c.dropUntil u hu).append (c.takeUntil u hu)).edges ↔ e ∈ c.edges
  rw [Walk.edges_append, List.mem_append, or_comm, ← List.mem_append, ← Walk.edges_append,
      Walk.take_spec c hu]

lemma pTree_cb_even_odd_succ (r : ℕ) (hr : 1 ≤ r) :
    PTree (completeBipartite (2 * r) (2 * r + 1)) := by
  classical
  let emb : completeBipartite (2 * r - 1) (2 * r) →g completeBipartite (2 * r) (2 * r + 1) :=
    { toFun := Sum.map (Fin.castLE (by omega)) Fin.castSucc
      map_rel' := by rintro (_ | _) (_ | _) h <;> exact h }
  have hemb : Function.Injective emb :=
    Function.Injective.sumMap (Fin.castLE_injective _) (Fin.castSucc_injective _)
  let uLast : Fin (2 * r) ⊕ Fin (2 * r + 1) := Sum.inl ⟨2 * r - 1, by omega⟩
  let bStar : Fin (2 * r) ⊕ Fin (2 * r + 1) := Sum.inr (Fin.last (2 * r))
  -- For each `j : Fin r`, close the embedded zigzag walk `Z j` at `uLast` into a Hamiltonian cycle `C j` of `K_{2r, 2r}`!
  let Zpiece (j : Fin r) := bipZigzagPiece (2 * r - 1) (2 * r) (by omega) (by omega) (2 * j.val)
  let Z (j : Fin r) := (Zpiece j).walk.map emb
  have hAdj_start : ∀ j : Fin r, (completeBipartite (2 * r) (2 * r + 1)).Adj uLast (emb (Zpiece j).fst) :=
    fun _ => trivial
  have hAdj_end : ∀ j : Fin r, (completeBipartite (2 * r) (2 * r + 1)).Adj (emb (Zpiece j).snd) uLast :=
    fun _ => trivial
  let C (j : Fin r) : (completeBipartite (2 * r) (2 * r + 1)).Walk uLast uLast :=
    Walk.cons (hAdj_start j) ((Z j).concat (hAdj_end j))
  have hZ_mem_supp : ∀ (j : Fin r) (x : Fin (2 * r) ⊕ Fin (2 * r + 1)),
      x ∈ (Z j).support ↔
        (∃ u : Fin (2 * r), u.val < 2 * r - 1 ∧ x = Sum.inl u) ∨
        (∃ v : Fin (2 * r + 1), v.val < 2 * r ∧ x = Sum.inr v) := by
    intro j x
    dsimp only [Z, Zpiece, bipZigzagPiece]
    rw [Walk.support_map, Walk.support_copy, List.mem_map]
    constructor
    · rintro ⟨x₀, hx₀, rfl⟩
      cases x₀ with
      | inl u₀ => exact Or.inl ⟨Fin.castLE (by omega) u₀, u₀.isLt, rfl⟩
      | inr v₀ => exact Or.inr ⟨v₀.castSucc, v₀.isLt, rfl⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
      · refine ⟨Sum.inl ⟨u.val, hu⟩, ?_, by simp [emb]⟩
        rw [mem_support_bipZigzag]
        exact Or.inl ⟨u.val, hu, by simp⟩
      · refine ⟨Sum.inr ⟨v.val, hv⟩, ?_, by simp [emb]⟩
        rw [mem_support_bipZigzag]
        right
        let t := (v.val + 2 * r - (2 * j.val) % (2 * r)) % (2 * r)
        have ht_lt : t < 2 * r := Nat.mod_lt _ (by omega)
        have hmod_eq : (2 * j.val + 0 + t) % (2 * r) = v.val := by
          dsimp only [t]
          rw [Nat.add_zero, Nat.add_mod_mod]
          have hlt : (2 * j.val) % (2 * r) < 2 * r := Nat.mod_lt _ (by omega)
          have h1 : (2 * j.val + (v.val + 2 * r - (2 * j.val) % (2 * r))) % (2 * r) =
              ((2 * j.val) % (2 * r) + (v.val + 2 * r - (2 * j.val) % (2 * r))) % (2 * r) := by
            rw [Nat.mod_add_mod]
          rw [h1, Nat.add_sub_cancel' (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hv]
        refine ⟨t, by omega, ?_⟩
        congr 1; exact Fin.ext hmod_eq.symm
  have huLast_not_Z : ∀ j : Fin r, uLast ∉ (Z j).support := by
    intro j h
    rw [hZ_mem_supp] at h
    rcases h with ⟨u, hu, heq⟩ | ⟨v, _, heq⟩
    · simp only [uLast, Sum.inl.injEq, Fin.ext_iff] at heq; omega
    · simp [uLast] at heq
  have hC_mem_supp : ∀ (j : Fin r) (x : Fin (2 * r) ⊕ Fin (2 * r + 1)),
      x ∈ (C j).support ↔ x ≠ bStar := by
    intro j x
    dsimp only [C]
    rw [Walk.support_cons, Walk.support_concat, List.mem_cons,
        List.mem_append, List.mem_singleton, hZ_mem_supp]
    cases x with
    | inl u =>
      simp only [bStar, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
      by_cases hu : u.val < 2 * r - 1
      · exact Or.inr (Or.inl (Or.inl ⟨u, hu, rfl⟩))
      · exact Or.inl (by simp only [uLast, Sum.inl.injEq, Fin.ext_iff]; omega)
    | inr v =>
      simp only [uLast, bStar, reduceCtorEq, false_or, or_false, ne_eq, Sum.inr.injEq, Fin.ext_iff,
        Fin.val_last]
      constructor
      · rintro (⟨u, _, h⟩ | ⟨v', hv', h⟩)
        · simp at h
        · omega
      · intro hne
        exact Or.inr ⟨v, by have := v.isLt; omega, rfl⟩
  have hC_cycle : ∀ j : Fin r, (C j).IsCycle := by
    intro j
    rw [Walk.isCycle_def]
    have hZ_path : (Z j).IsPath := by
      rw [Walk.isPath_def, Walk.support_map]
      exact (Zpiece j).isPath.support_nodup.map hemb
    have hZ_ne : emb (Zpiece j).fst ≠ emb (Zpiece j).snd :=
      fun h => (Zpiece j).ne_ends (hemb h)
    refine ⟨?_, ?_, ?_⟩
    · -- `IsTrail`: edges nodup
      rw [Walk.isTrail_def]
      dsimp only [C]
      rw [Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.nodup_cons, List.nodup_append]
      refine ⟨?_, hZ_path.isTrail.edges_nodup, List.nodup_singleton _, ?_⟩
      · rw [List.mem_append, List.mem_singleton]; rintro (hmem | heq)
        · exact huLast_not_Z j (Walk.fst_mem_support_of_mem_edges _ hmem)
        · have heq' : s(uLast, emb (Zpiece j).fst) = s(uLast, emb (Zpiece j).snd) :=
            heq.trans Sym2.eq_swap
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq'
          rcases heq' with ⟨_, h⟩ | ⟨h1, _⟩
          · exact hZ_ne h
          · exact huLast_not_Z j (by rw [h1]; exact Walk.end_mem_support (Z j))
      · intro e he e' he'
        rw [List.mem_singleton] at he'; subst he'
        rintro rfl
        exact huLast_not_Z j (Walk.snd_mem_support_of_mem_edges _ he)
    · intro h; cases h
    · -- `support.tail.Nodup`
      dsimp only [C]
      rw [Walk.support_cons, List.tail_cons, Walk.support_concat, List.nodup_append]
      refine ⟨hZ_path.support_nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
      rw [List.mem_singleton] at hy; subst hy
      rintro rfl; exact huLast_not_Z j hx
  -- Edge set of `C j`
  have hC_edges : ∀ j : Fin r, (C j).toSubgraph.edgeSet =
      (Z j).toSubgraph.edgeSet ∪
        {s(uLast, Sum.inr ⟨2 * j.val, by omega⟩),
         s(uLast, Sum.inr ⟨(2 * j.val + (2 * r - 1)) % (2 * r),
           Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩)} := by
    intro j; ext e
    dsimp only [C]
    rw [Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append,
        List.mem_cons, List.mem_append, List.mem_singleton, ← Walk.mem_edges_toSubgraph]
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    have h1 : emb (Zpiece j).fst = Sum.inr ⟨2 * j.val, by omega⟩ := by
      simp [emb, Zpiece, bipZigzagPiece, Nat.mod_eq_of_lt (by omega : 2 * j.val < 2 * r)]
    have h2 : emb (Zpiece j).snd =
        Sum.inr ⟨(2 * j.val + (2 * r - 1)) % (2 * r),
          Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ := by
      simp [emb, Zpiece, bipZigzagPiece]
    have hs1 : s(uLast, emb (Zpiece j).fst) = s(uLast, Sum.inr ⟨2 * j.val, by omega⟩) := by
      rw [h1]
    have hs2 : s(emb (Zpiece j).snd, uLast) =
        s(uLast, Sum.inr ⟨(2 * j.val + (2 * r - 1)) % (2 * r),
          Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩) := by
      rw [h2, Sym2.eq_swap]
    rw [hs1, hs2]
    constructor
    · rintro (rfl | h | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inr rfl)
    · rintro (h | rfl | rfl)
      · exact Or.inr (Or.inl h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
  -- `C j` are pairwise edge-disjoint and partition all edges not incident to `bStar`!
  have hBase := bipZigzag_decomp_even (2 * r - 1) r (by omega) (by omega) 0
  have hZ_disj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ →
      Disjoint (Z j₁).toSubgraph.edgeSet (Z j₂).toSubgraph.edgeSet := by
    intro j₁ j₂ hjne
    have hpw := hBase.1.1
    rw [PairwiseEdgeDisj, List.pairwise_map] at hpw
    have hdisj0 : Disjoint (Zpiece j₁).walk.toSubgraph.edgeSet (Zpiece j₂).walk.toSubgraph.edgeSet := by
      have hpw_sym : ∀ {R : Fin r → Fin r → Prop} {l : List (Fin r)},
          l.Pairwise R → (∀ x y, R x y → R y x) → ∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y := by
        intro R l hl hsym
        induction hl with
        | nil => intro x hx; cases hx
        | @cons a t ha _ ih =>
          intro x hx y hy hne
          rcases List.mem_cons.mp hx with rfl | hxt
          · rcases List.mem_cons.mp hy with rfl | hyt
            · exact absurd rfl hne
            · exact ha y hyt
          · rcases List.mem_cons.mp hy with rfl | hyt
            · exact hsym _ _ (ha x hxt)
            · exact ih x hxt y hyt hne
      simpa [Zpiece] using
        hpw_sym hpw (fun _ _ h => Disjoint.symm h) j₁ (List.mem_finRange j₁) j₂ (List.mem_finRange j₂) hjne
    have hEq1 : (Z j₁).toSubgraph.edgeSet = Sym2.map emb '' (Zpiece j₁).walk.toSubgraph.edgeSet := by
      ext e; simp [Z]
    have hEq2 : (Z j₂).toSubgraph.edgeSet = Sym2.map emb '' (Zpiece j₂).walk.toSubgraph.edgeSet := by
      ext e; simp [Z]
    rw [hEq1, hEq2]
    exact Set.disjoint_image_of_injective (Sym2.map.injective hemb) hdisj0
  have hZ_no_uLast : ∀ (j : Fin r) (v : Fin (2 * r + 1)),
      s(uLast, Sum.inr v) ∉ (Z j).toSubgraph.edgeSet := by
    intro j v hmem
    rw [Walk.mem_edges_toSubgraph] at hmem
    exact huLast_not_Z j (Walk.fst_mem_support_of_mem_edges _ hmem)
  have hC_disj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ →
      Disjoint (C j₁).toSubgraph.edgeSet (C j₂).toSubgraph.edgeSet := by
    intro j₁ j₂ hjne
    rw [hC_edges j₁, hC_edges j₂, Set.disjoint_union_left, Set.disjoint_union_right,
        Set.disjoint_union_right]
    refine ⟨⟨hZ_disj j₁ j₂ hjne, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_right]; rintro e (rfl | rfl) h <;> exact hZ_no_uLast j₁ _ h
    · rw [Set.disjoint_left]; rintro e (rfl | rfl) h <;> exact hZ_no_uLast j₂ _ h
    · rw [Set.disjoint_left]
      have hpar : ∀ j : Fin r, (2 * j.val + (2 * r - 1)) % (2 * r) % 2 = 1 := by
        intro j
        rw [Nat.mod_mod_of_dvd _ (⟨r, rfl⟩ : 2 ∣ 2 * r)]; omega
      rintro e (rfl | rfl) (h | h)
      · have hv := congrArg Fin.val (sym2_inl_inr_eq h).2; dsimp at hv
        exact hjne (Fin.ext (by omega))
      · have hv := congrArg Fin.val (sym2_inl_inr_eq h).2; dsimp at hv
        have hp := hpar j₂; omega
      · have hv := congrArg Fin.val (sym2_inl_inr_eq h).2; dsimp at hv
        have hp := hpar j₁; omega
      · have hmod := congrArg Fin.val (sym2_inl_inr_eq h).2; dsimp at hmod
        have hlt1 := j₁.isLt; have hlt2 := j₂.isLt
        have hval_eq : j₁.val = j₂.val := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hdvd : 2 * r ∣ 2 * (j₂.val - j₁.val) := by
              have h1 := (Nat.modEq_iff_dvd' (by omega : 2 * j₁.val + (2 * r - 1) ≤ 2 * j₂.val + (2 * r - 1))).mp hmod
              have hsub : 2 * j₂.val + (2 * r - 1) - (2 * j₁.val + (2 * r - 1)) = 2 * (j₂.val - j₁.val) := by omega
              rwa [hsub] at h1
            have := Nat.le_of_dvd (by omega) hdvd; omega
          · have hdvd : 2 * r ∣ 2 * (j₁.val - j₂.val) := by
              have h1 := (Nat.modEq_iff_dvd' (by omega : 2 * j₂.val + (2 * r - 1) ≤ 2 * j₁.val + (2 * r - 1))).mp hmod.symm
              have hsub : 2 * j₁.val + (2 * r - 1) - (2 * j₂.val + (2 * r - 1)) = 2 * (j₁.val - j₂.val) := by omega
              rwa [hsub] at h1
            have := Nat.le_of_dvd (by omega) hdvd; omega
        exact hjne (Fin.ext hval_eq)
  have hC_no_bStar : ∀ (j : Fin r) (u : Fin (2 * r)),
      s(bStar, Sum.inl u) ∉ (C j).toSubgraph.edgeSet := by
    intro j u hmem
    rw [Walk.mem_edges_toSubgraph] at hmem
    exact ((hC_mem_supp j bStar).mp (Walk.fst_mem_support_of_mem_edges _ hmem)) rfl
  have hC_cover : ∀ e ∈ (completeBipartite (2 * r) (2 * r + 1)).edgeSet,
      (∀ u : Fin (2 * r), e ≠ s(bStar, Sum.inl u)) →
      ∃ j : Fin r, e ∈ (C j).toSubgraph.edgeSet := by
    intro e he hnob
    induction e using Sym2.ind with | _ x y =>
    simp only [SimpleGraph.mem_edgeSet] at he
    have hcase : ∀ (u : Fin (2 * r)) (v : Fin (2 * r + 1)),
        s(Sum.inl u, Sum.inr v) ≠ s(bStar, Sum.inl u) →
        ∃ j : Fin r, s(Sum.inl u, Sum.inr v) ∈ (C j).toSubgraph.edgeSet := by
      intro u v hne
      have hv_lt : v.val < 2 * r := by
        by_contra hge
        have hv_eq : v = Fin.last (2 * r) := Fin.ext (by simp; omega)
        exact hne (by rw [Sym2.eq_swap]; simp [bStar, hv_eq])
      by_cases hu : u.val < 2 * r - 1
      · have he0 : s(Sum.inl ⟨u.val, hu⟩, Sum.inr ⟨v.val, hv_lt⟩) ∈
            (completeBipartite (2 * r - 1) (2 * r)).edgeSet := trivial
        rw [← hBase.1.2] at he0
        simp only [edgeUnion, Set.mem_iUnion, List.mem_map, List.mem_finRange, true_and,
          exists_prop] at he0
        rcases he0 with ⟨_, ⟨j, rfl⟩, hj⟩
        refine ⟨j, ?_⟩
        rw [hC_edges j]; left
        rw [Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
        refine ⟨s(Sum.inl ⟨u.val, hu⟩, Sum.inr ⟨v.val, hv_lt⟩), ?_, ?_⟩
        · simpa [Zpiece] using (Walk.mem_edges_toSubgraph _).mp hj
        · simp [emb]
      · have hu_eq : Sum.inl u = uLast := by
          simp only [uLast, Sum.inl.injEq, Fin.ext_iff]; omega
        rw [hu_eq]
        by_cases hpar : v.val % 2 = 0
        · refine ⟨⟨v.val / 2, by omega⟩, ?_⟩
          rw [hC_edges]; right; left; congr 2; ext; dsimp; omega
        · let j : Fin r := ⟨((v.val + 1) / 2) % r, Nat.mod_lt _ (by omega)⟩
          refine ⟨j, ?_⟩
          rw [hC_edges]; right; right
          congr 2; ext; dsimp [j]
          by_cases hvtop : v.val + 1 = 2 * r
          · have hmod0 : (v.val + 1) / 2 % r = 0 := by
              have : (v.val + 1) / 2 = r := by omega
              rw [this, Nat.mod_self]
            rw [hmod0]; simp; omega
          · have hlt : (v.val + 1) / 2 < r := by omega
            rw [Nat.mod_eq_of_lt hlt]
            have heq : 2 * ((v.val + 1) / 2) + (2 * r - 1) = v.val + 2 * r := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt]
    cases x with
    | inl u =>
      cases y with
      | inl _ => exact absurd he (by simp [completeBipartite])
      | inr v => exact hcase u v (hnob u)
    | inr v =>
      cases y with
      | inl u =>
        rw [Sym2.eq_swap]
        exact hcase u v (fun h => hnob u (by rwa [Sym2.eq_swap] at h))
      | inr _ => exact absurd he (by simp [completeBipartite])
  -- Now construct the `r` block-pieces for `L₁` and `L₂` using `cycle_plus_two_star_to_two_paths` / `..._three_paths`!
  let u₁ (j : Fin r) : Fin (2 * r) ⊕ Fin (2 * r + 1) := Sum.inl ⟨2 * j.val, by omega⟩
  let u₂ (j : Fin r) : Fin (2 * r) ⊕ Fin (2 * r + 1) := Sum.inl ⟨2 * j.val + 1, by omega⟩
  let blockEdges (j : Fin r) : Set (Sym2 (Fin (2 * r) ⊕ Fin (2 * r + 1))) :=
    (C j).toSubgraph.edgeSet ∪ {s(bStar, u₁ j), s(bStar, u₂ j)}
  have hBlock_disj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (blockEdges j₁) (blockEdges j₂) := by
    intro j₁ j₂ hjne
    dsimp only [blockEdges]
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨hC_disj j₁ j₂ hjne, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_right]; rintro e (rfl | rfl) h <;> exact hC_no_bStar j₁ _ h
    · rw [Set.disjoint_left]; rintro e (rfl | rfl) h <;> exact hC_no_bStar j₂ _ h
    · rw [Set.disjoint_left]
      rintro e (rfl | rfl) (h | h) <;>
      · have hu := congrArg Fin.val (sym2_inr_inl_eq h).2; dsimp at hu
        exact hjne (Fin.ext (by omega))
  have hBlock_union : (⋃ j : Fin r, blockEdges j) = (completeBipartite (2 * r) (2 * r + 1)).edgeSet := by
    ext e; simp only [Set.mem_iUnion, blockEdges, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hC | rfl | rfl⟩
      · exact (C j).toSubgraph.edgeSet_subset hC
      · exact trivial
      · exact trivial
    · intro he
      by_cases hb : ∃ u : Fin (2 * r), e = s(bStar, Sum.inl u)
      · rcases hb with ⟨u, rfl⟩
        refine ⟨⟨u.val / 2, by omega⟩, Or.inr ?_⟩
        by_cases hp : u.val % 2 = 0
        · left; congr 2; ext; dsimp [u₁]; omega
        · right; congr 2; ext; dsimp [u₂]; omega
      · obtain ⟨j, hj⟩ := hC_cover e he (fun u hu => hb ⟨u, hu⟩)
        exact ⟨j, Or.inl hj⟩
  -- Helper: split `(C j)` + 2 star edges at ANY `t : Fin (2 * r)` into 2 paths!
  have hBlock2 : ∀ (j : Fin r) (t : Fin (2 * r)),
      ∃ L : List (PathPiece (completeBipartite (2 * r) (2 * r + 1))),
        PairwiseEdgeDisj L ∧
        edgeUnion L = blockEdges j ∧
        (∀ x, endCount L x =
          (if x = Sum.inr t.castSucc then 2 else 0) +
          (if x = u₁ j then 1 else 0) +
          (if x = u₂ j then 1 else 0)) := by
    intro j t
    have ht_mem : Sum.inr t.castSucc ∈ (C j).support := by
      rw [hC_mem_supp]; simp [bStar, Fin.ext_iff]; omega
    let Crot := (C j).rotate (Sum.inr t.castSucc) ht_mem
    have hCrot_cyc : Crot.IsCycle := (hC_cycle j).rotate ht_mem
    have hu1_mem : u₁ j ∈ Crot.support := by
      rw [Walk.mem_support_rotate_iff, hC_mem_supp]; simp [u₁, bStar]
    have hu2_mem : u₂ j ∈ Crot.support := by
      rw [Walk.mem_support_rotate_iff, hC_mem_supp]; simp [u₂, bStar]
    have hb_not : bStar ∉ Crot.support := by
      rw [Walk.mem_support_rotate_iff, hC_mem_supp]; simp
    obtain ⟨Q₁, Q₂, hDisj, hEdges, hCnt⟩ :=
      cycle_plus_two_star_to_two_paths Crot hCrot_cyc hu1_mem hu2_mem
        (by simp [u₁, u₂, Fin.ext_iff]) (by simp [u₁]) (by simp [u₂])
        hb_not (cb_adj_lr _ _) (cb_adj_lr _ _)
    refine ⟨[Q₁, Q₂], ?_, ?_, hCnt⟩
    · rw [PairwiseEdgeDisj]
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
      exact ⟨hDisj, by simp⟩
    · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty, hEdges, edgeSet_rotate]
      dsimp only [blockEdges]
      congr 1; ext e; simp [Sym2.eq_swap]
  -- Helper: split `(C j)` + 2 star edges at ANY `t : Fin (2 * r)` into 3 paths!
  have hBlock3 : ∀ (j : Fin r) (t : Fin (2 * r)),
      ∃ L : List (PathPiece (completeBipartite (2 * r) (2 * r + 1))),
        PairwiseEdgeDisj L ∧
        edgeUnion L = blockEdges j ∧
        (∀ x, endCount L x =
          (if x = Sum.inr t.castSucc then 2 else 0) +
          (if x = bStar then 2 else 0) +
          (if x = u₁ j then 1 else 0) +
          (if x = u₂ j then 1 else 0)) := by
    intro j t
    have ht_mem : Sum.inr t.castSucc ∈ (C j).support := by
      rw [hC_mem_supp]; simp [bStar, Fin.ext_iff]; omega
    let Crot := (C j).rotate (Sum.inr t.castSucc) ht_mem
    have hCrot_cyc : Crot.IsCycle := (hC_cycle j).rotate ht_mem
    have hu1_mem : u₁ j ∈ Crot.support := by
      rw [Walk.mem_support_rotate_iff, hC_mem_supp]; simp [u₁, bStar]
    have hu2_mem : u₂ j ∈ Crot.support := by
      rw [Walk.mem_support_rotate_iff, hC_mem_supp]; simp [u₂, bStar]
    have hb_not : bStar ∉ Crot.support := by
      rw [Walk.mem_support_rotate_iff, hC_mem_supp]; simp
    obtain ⟨R₁, R₂, R₃, hDisj, hEdges, hCnt⟩ :=
      cycle_plus_two_star_to_three_paths Crot hCrot_cyc hu1_mem hu2_mem
        (by simp [u₁, u₂, Fin.ext_iff]) (by simp [u₁]) (by simp [u₂])
        hb_not (cb_adj_lr _ _) (cb_adj_lr _ _)
    refine ⟨[R₁, R₂, R₃], hDisj, ?_, hCnt⟩
    rw [hEdges, edgeSet_rotate]
    dsimp only [blockEdges]
    congr 1; ext e; simp [Sym2.eq_swap]
  -- Choose `P₁ j` and `P₂ j` for every `j : Fin r`!
  let P₂ : Fin r → List (PathPiece (completeBipartite (2 * r) (2 * r + 1))) := fun j =>
    Classical.choose (hBlock2 j ⟨j.val, by omega⟩)
  have hP₂ : ∀ j : Fin r,
      PairwiseEdgeDisj (P₂ j) ∧ edgeUnion (P₂ j) = blockEdges j ∧
      (∀ x, endCount (P₂ j) x =
        (if x = Sum.inr ⟨j.val, by omega⟩ then 2 else 0) +
        (if x = u₁ j then 1 else 0) +
        (if x = u₂ j then 1 else 0)) := fun j =>
    Classical.choose_spec (hBlock2 j ⟨j.val, by omega⟩)
  let P₁ : Fin r → List (PathPiece (completeBipartite (2 * r) (2 * r + 1))) := fun j =>
    if h : j.val + 1 = r then
      Classical.choose (hBlock3 j ⟨r + j.val, by omega⟩)
    else
      Classical.choose (hBlock2 j ⟨r + j.val, by omega⟩)
  have hP₁ : ∀ j : Fin r,
      PairwiseEdgeDisj (P₁ j) ∧ edgeUnion (P₁ j) = blockEdges j ∧
      (∀ x, endCount (P₁ j) x =
        (if x = Sum.inr ⟨r + j.val, by omega⟩ then 2 else 0) +
        (if j.val + 1 = r ∧ x = bStar then 2 else 0) +
        (if x = u₁ j then 1 else 0) +
        (if x = u₂ j then 1 else 0)) := by
    intro j
    dsimp only [P₁]
    by_cases hlast : j.val + 1 = r
    · rw [dif_pos hlast]
      obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (hBlock3 j ⟨r + j.val, by omega⟩)
      refine ⟨h1, h2, fun x => ?_⟩
      rw [h3 x]; simp [hlast]
    · rw [dif_neg hlast]
      obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (hBlock2 j ⟨r + j.val, by omega⟩)
      refine ⟨h1, h2, fun x => ?_⟩
      rw [h3 x]; simp [hlast]
  let L₁ := ((List.finRange r).map P₁).flatten
  let L₂ := ((List.finRange r).map P₂).flatten
  have hmk_decomp : ∀ (Pf : Fin r → List (PathPiece (completeBipartite (2 * r) (2 * r + 1)))),
      (∀ j, PairwiseEdgeDisj (Pf j)) →
      (∀ j, edgeUnion (Pf j) = blockEdges j) →
      IsPathListDecomp (completeBipartite (2 * r) (2 * r + 1)) ((List.finRange r).map Pf).flatten := by
    intro Pf hPf_d hPf_e
    refine ⟨pairwiseEdgeDisj_flatten _ ?_ ?_, ?_⟩
    · intro L hL; rcases List.mem_map.mp hL with ⟨j, _, rfl⟩; exact hPf_d j
    · rw [List.pairwise_map]
      refine (List.nodup_finRange r).imp fun {j₁ j₂} hjne => ?_
      rw [hPf_e j₁, hPf_e j₂]; exact hBlock_disj j₁ j₂ hjne
    · rw [edgeUnion_flatten, ← hBlock_union]
      ext e; simp only [Set.mem_iUnion, List.mem_map, List.mem_finRange, true_and, exists_prop]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, hj⟩; rw [hPf_e j] at hj; exact ⟨j, hj⟩
      · rintro ⟨j, hj⟩; exact ⟨Pf j, ⟨j, rfl⟩, (hPf_e j).symm ▸ hj⟩
  have hD₁ := hmk_decomp P₁ (fun j => (hP₁ j).1) (fun j => (hP₁ j).2.1)
  have hD₂ := hmk_decomp P₂ (fun j => (hP₂ j).1) (fun j => (hP₂ j).2.1)
  have hsum_finRange : ∀ (f : Fin r → ℕ),
      ((List.finRange r).map f).sum = ∑ j : Fin r, f j := fun f =>
    (Fin.sum_univ_def f).symm
  refine pTree_of_complementary_pair _ hD₁ hD₂ ?_
  intro x
  rw [endCount_flatten, endCount_flatten, List.map_map, List.map_map]
  change ((List.finRange r).map (fun j => endCount (P₁ j) x)).sum +
         ((List.finRange r).map (fun j => endCount (P₂ j) x)).sum = 2
  rw [hsum_finRange, hsum_finRange]
  simp_rw [(hP₁ _).2.2 x, (hP₂ _).2.2 x]
  cases x with
  | inl u =>
    simp only [bStar, reduceCtorEq, and_false, ↓reduceIte, zero_add]
    have hsum_u : ∑ j : Fin r, ((if Sum.inl u = u₁ j then 1 else 0) +
        (if Sum.inl u = u₂ j then 1 else 0)) = 1 := by
      have hite : ∀ j : Fin r,
          (if Sum.inl u = u₁ j then 1 else 0) + (if Sum.inl u = u₂ j then 1 else 0) =
          if j = ⟨u.val / 2, by omega⟩ then 1 else 0 := by
        intro j
        simp only [u₁, u₂, Sum.inl.injEq, Fin.ext_iff]
        by_cases hj : j.val = u.val / 2
        · by_cases hp : u.val % 2 = 0
          · have h1 : u.val = 2 * j.val := by omega
            have h2 : u.val ≠ 2 * j.val + 1 := by omega
            rw [if_pos hj, if_pos h1, if_neg h2]
          · have h1 : u.val ≠ 2 * j.val := by omega
            have h2 : u.val = 2 * j.val + 1 := by omega
            rw [if_pos hj, if_neg h1, if_pos h2]
        · have h1 : u.val ≠ 2 * j.val := by omega
          have h2 : u.val ≠ 2 * j.val + 1 := by omega
          rw [if_neg hj, if_neg h1, if_neg h2]
      simp_rw [hite]; simp
    rw [hsum_u]
  | inr v =>
    have hne_u1 : ∀ j : Fin r, Sum.inr v ≠ u₁ j := fun _ => by simp [u₁]
    have hne_u2 : ∀ j : Fin r, Sum.inr v ≠ u₂ j := fun _ => by simp [u₂]
    simp only [hne_u1, hne_u2, ↓reduceIte, add_zero]
    by_cases hv1 : v.val < r
    · have h1 : ∑ j : Fin r, ((if Sum.inr v = (Sum.inr ⟨r + j.val, by omega⟩ : Fin (2 * r) ⊕ Fin (2 * r + 1)) then 2 else 0) +
          (if j.val + 1 = r ∧ Sum.inr v = bStar then 2 else 0)) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        have ha : Sum.inr v ≠ (Sum.inr ⟨r + j.val, by omega⟩ : Fin (2 * r) ⊕ Fin (2 * r + 1)) := by
          simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff]; omega
        have hb : ¬(j.val + 1 = r ∧ Sum.inr v = bStar) := by
          simp only [bStar, Sum.inr.injEq, Fin.ext_iff, Fin.val_last]; omega
        rw [if_neg ha, if_neg hb]; rfl
      have h2 : ∑ j : Fin r, (if Sum.inr v = (Sum.inr ⟨j.val, by omega⟩ : Fin (2 * r) ⊕ Fin (2 * r + 1)) then 2 else 0) = 2 := by
        have hite : ∀ j : Fin r,
            (if Sum.inr v = (Sum.inr ⟨j.val, by omega⟩ : Fin (2 * r) ⊕ Fin (2 * r + 1)) then 2 else 0) =
            if j = ⟨v.val, hv1⟩ then 2 else 0 := by
          intro j
          have hiff : (Sum.inr v = (Sum.inr ⟨j.val, by omega⟩ : Fin (2 * r) ⊕ Fin (2 * r + 1))) ↔
              j = ⟨v.val, hv1⟩ := by
            simp only [Sum.inr.injEq, Fin.ext_iff]; exact eq_comm
          simp [hiff]
        simp_rw [hite]; simp
      rw [h1, h2]
    · by_cases hv2 : v.val < 2 * r
      · have h1 : ∑ j : Fin r, ((if Sum.inr v = (Sum.inr ⟨r + j.val, by omega⟩ : Fin (2 * r) ⊕ Fin (2 * r + 1)) then 2 else 0) +
            (if j.val + 1 = r ∧ Sum.inr v = bStar then 2 else 0)) = 2 := by
          have hite : ∀ j : Fin r,
              (if Sum.inr v = (Sum.inr ⟨r + j.val, by omega⟩ : Fin (2 * r) ⊕ Fin (2 * r + 1)) then 2 else 0) +
              (if j.val + 1 = r ∧ Sum.inr v = bStar then 2 else 0) =
              if j = ⟨v.val - r, by omega⟩ then 2 else 0 := by
            intro j
            have hb : ¬(j.val + 1 = r ∧ Sum.inr v = bStar) := by
              simp only [bStar, Sum.inr.injEq, Fin.ext_iff, Fin.val_last]; omega
            rw [if_neg hb, add_zero]
            have hiff : (Sum.inr v = (Sum.inr ⟨r + j.val, by omega⟩ : Fin (2 * r) ⊕ Fin (2 * r + 1))) ↔
                j = ⟨v.val - r, by omega⟩ := by
              simp only [Sum.inr.injEq, Fin.ext_iff]; omega
            simp [hiff]
          simp_rw [hite]; simp
        have h2 : ∑ j : Fin r, (if Sum.inr v = (Sum.inr ⟨j.val, by omega⟩ : Fin (2 * r) ⊕ Fin (2 * r + 1)) then 2 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro j _
          have ha : Sum.inr v ≠ (Sum.inr ⟨j.val, by omega⟩ : Fin (2 * r) ⊕ Fin (2 * r + 1)) := by
            simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff]; have := j.isLt; omega
          rw [if_neg ha]
        rw [h1, h2]
      · have hvb : Sum.inr v = bStar := by
          simp only [bStar, Sum.inr.injEq, Fin.ext_iff, Fin.val_last]; have := v.isLt; omega
        have h1 : ∑ j : Fin r, ((if Sum.inr v = (Sum.inr ⟨r + j.val, by omega⟩ : Fin (2 * r) ⊕ Fin (2 * r + 1)) then 2 else 0) +
              (if j.val + 1 = r ∧ Sum.inr v = bStar then 2 else 0)) = 2 := by
          have hite : ∀ j : Fin r,
              (if Sum.inr v = (Sum.inr ⟨r + j.val, by omega⟩ : Fin (2 * r) ⊕ Fin (2 * r + 1)) then 2 else 0) +
              (if j.val + 1 = r ∧ Sum.inr v = bStar then 2 else 0) =
              if j = ⟨r - 1, by omega⟩ then 2 else 0 := by
            intro j
            have ha : Sum.inr v ≠ (Sum.inr ⟨r + j.val, by omega⟩ : Fin (2 * r) ⊕ Fin (2 * r + 1)) := by
              simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff]; have := j.isLt; omega
            rw [if_neg ha, zero_add]
            have hiff : (j.val + 1 = r ∧ Sum.inr v = bStar) ↔ j = ⟨r - 1, by omega⟩ := by
              simp only [hvb, and_true, Fin.ext_iff]; omega
            simp [hiff]
          simp_rw [hite]; simp
        have h2 : ∑ j : Fin r, (if Sum.inr v = (Sum.inr ⟨j.val, by omega⟩ : Fin (2 * r) ⊕ Fin (2 * r + 1)) then 2 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro j _
          have ha : Sum.inr v ≠ (Sum.inr ⟨j.val, by omega⟩ : Fin (2 * r) ⊕ Fin (2 * r + 1)) := by
            simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff]; have := j.isLt; omega
          rw [if_neg ha]
        rw [h1, h2]

/-! ### Main Theorem: Unconditional `PTree (completeBipartite a b)` for ALL `2 ≤ a, 2 ≤ b`! -/

/-- **Unconditional Complete Bipartite `PTree` Theorem:**
Every complete bipartite graph `K_{a, b}` with `2 ≤ a` and `2 ≤ b` satisfies `PTree`! -/
theorem pTree_of_completeBipartite (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    PTree (completeBipartite a b) := by
  have hle : ∀ (a b : ℕ), 2 ≤ a → a ≤ b → PTree (completeBipartite a b) := by
    intro a b ha hab
    rcases Nat.even_or_odd b with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hr : 1 ≤ r := by omega
      have h2r : r + r = 2 * r := by omega
      rw [h2r] at hab ⊢
      rcases lt_or_eq_of_le hab with hlt | rfl
      · exact pTree_cb_lt_even a r ha hlt
      · exact pTree_cb_eq_even r hr
    · rcases Nat.even_or_odd a with ⟨m, rfl⟩ | hodd_a
      · have hm : 1 ≤ m := by omega
        have h2m : m + m = 2 * m := by omega
        rw [h2m] at hab ⊢
        rcases lt_or_eq_of_le (by omega : m ≤ r) with hlt | rfl
        · exact pTree_cb_even_odd_lt m r hm hlt
        · exact pTree_cb_even_odd_succ m hm
      · -- Both `a` and `b = 2 * r + 1` are odd: every vertex has odd degree!
        refine pTree_of_all_odd (completeBipartite a (2 * r + 1)) ?_
        rintro (u | v)
        · rw [cb_degree_inl]; exact ⟨r, rfl⟩
        · rw [cb_degree_inr]; exact hodd_a
  rcases le_total a b with hab | hba
  · exact hle a b ha hab
  · exact pTree_of_iso (cbSwapIso a b) (hle b a hb hba)

end Erdos583.C6BalancedPTree
