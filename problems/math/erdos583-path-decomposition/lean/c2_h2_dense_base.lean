import C6BalancedPTree
import C3H2BookProofs7And8
import C5HalfCleanCore

/-!
# Infinite ALL-`Δ` Dense `PTree` Families & Universal ALL-`Δ` Lifts (`C2H2DenseBase`)

Proves unconditionally (0 `sorry`, 0 warnings, strictly `[propext, Classical.choice, Quot.sound]`):
1. **`pTree_of_complete_minus_edge`**: `PTree (delEdges ⊤ {s(a, b)})` (`K_n - e`) for ALL `n ≥ 4`
   (BOTH even and odd `n`, ALL `Δ = n - 1`!), closing the exact odd dense `H2` family where
   `HalfClean` fails.
2. **`pTree_of_cocktail_party`** & **`pTree_of_reg_card_sub_two`**: `PTree (K_{2k} - k K_2)`
   for ALL `k ≥ 2` (ALL even `Δ = 2k - 2`!), i.e. EVERY `(n - 2)`-regular graph on `n ≥ 4` vertices!
3. **`halfClean_deg2_allEven_notB0`** & **`halfClean_deg4_allEven_notB0`**: universal ALL-`Δ`
   `HalfClean` lifts for any vertex `v ∉ B₀` of degree `2` or `4` whose neighbors are all even.
-/

set_option linter.style.moduleDocstring false

namespace Erdos583.C2H2DenseBase

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction
  Erdos583.C5BlockExt Erdos583.C5K4 Erdos583.C3Deg2Inline Erdos583.C6AllOdd
  Erdos583.C2MinCE Erdos583.C6H2Complete Erdos583.C6BalancedPTree
  Erdos583.C5CleanPair Erdos583.C5PyberClean Erdos583.C3H2BookProofs7And8

/-! ## 0. Generic Sequence-to-Walk Helpers (`walkOfSeq`) -/

private lemma delEdges_adj_iff {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) (u v : V) :
    (delEdges G S).Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ S := Iff.rfl

private lemma endCount_eq_sum_fst_snd {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (v : V) :
    endCount L v = (L.map (fun P => (if P.fst = v then 1 else 0) + (if P.snd = v then 1 else 0))).sum := by
  induction L with
  | nil => simp [endCount]
  | cons P L ih =>
    rw [endCount_cons, ih, List.map_cons, List.sum_cons]
    have hne : P.fst ≠ P.snd := P.ne_ends
    by_cases h1 : P.fst = v
    · have h2 : P.snd ≠ v := fun h => hne (h1.trans h.symm)
      simp [h1, h2]
    · by_cases h2 : P.snd = v
      · simp [h1, h2]
      · have h1' : v ≠ P.fst := fun h => h1 h.symm
        have h2' : v ≠ P.snd := fun h => h2 h.symm
        simp [h1, h2, h1', h2']

def walkOfSeq {V : Type*} (G : SimpleGraph V) (f : ℕ → V) :
    (len : ℕ) → (∀ i < len, G.Adj (f i) (f (i + 1))) → G.Walk (f 0) (f len)
  | 0, _ => Walk.nil
  | len + 1, hadj =>
      (walkOfSeq G f len (fun i hi => hadj i (Nat.lt_succ_of_lt hi))).concat
        (hadj len (Nat.lt_succ_self len))

lemma walkOfSeq_support {V : Type*} (G : SimpleGraph V) (f : ℕ → V) (len : ℕ)
    (hadj : ∀ i < len, G.Adj (f i) (f (i + 1))) :
    (walkOfSeq G f len hadj).support = (List.range (len + 1)).map f := by
  induction len with
  | zero => simp [walkOfSeq]
  | succ len ih =>
    simp only [walkOfSeq, Walk.support_concat, ih (fun i hi => hadj i (Nat.lt_succ_of_lt hi)),
      List.range_succ, List.map_append, List.map_singleton]

lemma walkOfSeq_isPath {V : Type*} (G : SimpleGraph V) (f : ℕ → V) (len : ℕ)
    (hadj : ∀ i < len, G.Adj (f i) (f (i + 1)))
    (hinj : ∀ i₁ i₂, i₁ ≤ len → i₂ ≤ len → f i₁ = f i₂ → i₁ = i₂) :
    (walkOfSeq G f len hadj).IsPath := by
  rw [Walk.isPath_def, walkOfSeq_support, List.nodup_map_iff_inj_on List.nodup_range]
  intro i₁ hi₁ i₂ hi₂ heq
  rw [List.mem_range] at hi₁ hi₂
  exact hinj i₁ i₂ (Nat.lt_succ_iff.mp hi₁) (Nat.lt_succ_iff.mp hi₂) heq

lemma walkOfSeq_mem_edgeSet {V : Type*} (G : SimpleGraph V) (f : ℕ → V) (len : ℕ)
    (hadj : ∀ i < len, G.Adj (f i) (f (i + 1))) (e : Sym2 V) :
    e ∈ (walkOfSeq G f len hadj).toSubgraph.edgeSet ↔
      ∃ i < len, e = s(f i, f (i + 1)) := by
  induction len with
  | zero =>
    simp [walkOfSeq]
  | succ len ih =>
    simp only [walkOfSeq, Walk.mem_edges_toSubgraph, Walk.edges_concat,
      List.concat_eq_append, List.mem_append, List.mem_singleton]
    have ih' := ih (fun i hi => hadj i (Nat.lt_succ_of_lt hi))
    rw [Walk.mem_edges_toSubgraph] at ih'
    rw [ih']
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · exact ⟨len, Nat.lt_succ_self len, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, rfl⟩
      · exact Or.inr rfl

/-- Helper: build an `Equiv` on a finite type fixing two distinct points `a₀, b₀` and sending
a subset `A₀` to `A` of the same cardinality in `univ \ {a₀, b₀}` (or mapping `(a₀, b₀, A₀)` to `(a, b, A)`). -/
lemma exists_equiv_pair_finset {V : Type*} [Fintype V] [DecidableEq V]
    {a₀ b₀ a b : V} (hab₀ : a₀ ≠ b₀) (hab : a ≠ b)
    {A₀ A : Finset V}
    (ha₀ : a₀ ∉ A₀) (hb₀ : b₀ ∉ A₀)
    (ha : a ∉ A) (hb : b ∉ A)
    (hcard : A₀.card = A.card) :
    ∃ σ : V ≃ V, σ a₀ = a ∧ σ b₀ = b ∧ ∀ v : V, σ v ∈ A ↔ v ∈ A₀ := by
  classical
  let R₀ : Finset V := ((Finset.univ.erase a₀).erase b₀) \ A₀
  let R : Finset V := ((Finset.univ.erase a).erase b) \ A
  have hA₀_sub : A₀ ⊆ (Finset.univ.erase a₀).erase b₀ := by
    intro x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => hb₀ (h ▸ hx), fun h => ha₀ (h ▸ hx)⟩
  have hA_sub : A ⊆ (Finset.univ.erase a).erase b := by
    intro x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => hb (h ▸ hx), fun h => ha (h ▸ hx)⟩
  have hR_card : R₀.card = R.card := by
    rw [Finset.card_sdiff_of_subset hA₀_sub, Finset.card_sdiff_of_subset hA_sub,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab₀.symm, Finset.mem_univ b₀⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a₀),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), hcard]
  let eA : A₀ ≃ A := Fintype.equivOfCardEq (by simp [hcard])
  let eR : R₀ ≃ R := Fintype.equivOfCardEq (by simp [hR_card])
  let toF : V → V := fun v =>
    if hv : v = a₀ then a
    else if hv' : v = b₀ then b
    else if hvA : v ∈ A₀ then (eA ⟨v, hvA⟩).1
    else (eR ⟨v, Finset.mem_sdiff.mpr ⟨by simp [hv, hv'], hvA⟩⟩).1
  let invF : V → V := fun v =>
    if hv : v = a then a₀
    else if hv' : v = b then b₀
    else if hvA : v ∈ A then (eA.symm ⟨v, hvA⟩).1
    else (eR.symm ⟨v, Finset.mem_sdiff.mpr ⟨by simp [hv, hv'], hvA⟩⟩).1
  have hleft : Function.LeftInverse invF toF := by
    intro v
    by_cases h1 : v = a₀
    · subst h1; simp [toF, invF]
    · by_cases h2 : v = b₀
      · subst h2; simp [toF, invF, h1, hab.symm]
      · by_cases h3 : v ∈ A₀
        · have hto : toF v = (eA ⟨v, h3⟩).1 := by simp [toF, h1, h2, h3]
          rw [hto]
          have hmem : (eA ⟨v, h3⟩).1 ∈ A := (eA ⟨v, h3⟩).2
          have hna : (eA ⟨v, h3⟩).1 ≠ a := fun h => ha (h ▸ hmem)
          have hnb : (eA ⟨v, h3⟩).1 ≠ b := fun h => hb (h ▸ hmem)
          simp only [invF, hna, hnb, hmem, ↓reduceDIte]
          exact congrArg Subtype.val (eA.symm_apply_apply ⟨v, h3⟩)
        · have hvR₀ : v ∈ R₀ := Finset.mem_sdiff.mpr ⟨by simp [h1, h2], h3⟩
          have hto : toF v = (eR ⟨v, hvR₀⟩).1 := by simp [toF, h1, h2, h3]
          rw [hto]
          have hmemR : (eR ⟨v, hvR₀⟩).1 ∈ R := (eR ⟨v, hvR₀⟩).2
          have hmem' := Finset.mem_sdiff.mp hmemR
          have hnotA : (eR ⟨v, hvR₀⟩).1 ∉ A := hmem'.2
          have hnb : (eR ⟨v, hvR₀⟩).1 ≠ b := (Finset.mem_erase.mp hmem'.1).1
          have hna : (eR ⟨v, hvR₀⟩).1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem'.1).2).1
          simp only [invF, hna, hnb, hnotA, ↓reduceDIte]
          exact congrArg Subtype.val (eR.symm_apply_apply ⟨v, hvR₀⟩)
  have hright : Function.RightInverse invF toF := by
    intro v
    by_cases h1 : v = a
    · subst h1; simp [toF, invF]
    · by_cases h2 : v = b
      · subst h2; simp [toF, invF, h1, hab₀.symm]
      · by_cases h3 : v ∈ A
        · have hinv : invF v = (eA.symm ⟨v, h3⟩).1 := by simp [invF, h1, h2, h3]
          rw [hinv]
          have hmem : (eA.symm ⟨v, h3⟩).1 ∈ A₀ := (eA.symm ⟨v, h3⟩).2
          have hna : (eA.symm ⟨v, h3⟩).1 ≠ a₀ := fun h => ha₀ (h ▸ hmem)
          have hnb : (eA.symm ⟨v, h3⟩).1 ≠ b₀ := fun h => hb₀ (h ▸ hmem)
          simp only [toF, hna, hnb, hmem, ↓reduceDIte]
          exact congrArg Subtype.val (eA.apply_symm_apply ⟨v, h3⟩)
        · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨by simp [h1, h2], h3⟩
          have hinv : invF v = (eR.symm ⟨v, hvR⟩).1 := by simp [invF, h1, h2, h3]
          rw [hinv]
          have hmemR : (eR.symm ⟨v, hvR⟩).1 ∈ R₀ := (eR.symm ⟨v, hvR⟩).2
          have hmem' := Finset.mem_sdiff.mp hmemR
          have hnotA : (eR.symm ⟨v, hvR⟩).1 ∉ A₀ := hmem'.2
          have hnb : (eR.symm ⟨v, hvR⟩).1 ≠ b₀ := (Finset.mem_erase.mp hmem'.1).1
          have hna : (eR.symm ⟨v, hvR⟩).1 ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem'.1).2).1
          simp only [toF, hna, hnb, hnotA, ↓reduceDIte]
          exact congrArg Subtype.val (eR.apply_symm_apply ⟨v, hvR⟩)
  refine ⟨⟨toF, invF, hleft, hright⟩, ?_, ?_, ?_⟩
  · simp [toF]
  · simp [toF, hab₀.symm]
  · intro v
    change toF v ∈ A ↔ v ∈ A₀
    dsimp only [toF]
    split_ifs with h1 h2 h3
    · subst h1; exact iff_of_false ha ha₀
    · subst h2; exact iff_of_false hb hb₀
    · exact iff_of_true (eA ⟨v, h3⟩).2 h3
    · have hnotA : (eR ⟨v, Finset.mem_sdiff.mpr ⟨by simp [h1, h2], h3⟩⟩).1 ∉ A :=
        (Finset.mem_sdiff.mp (eR ⟨v, Finset.mem_sdiff.mpr ⟨by simp [h1, h2], h3⟩⟩).2).2
      exact iff_of_false hnotA h3

/-! ## 1. Infinite ALL-`Δ` Dense Family #1: `K_n - e` (`n ≥ 4`, BOTH Even and Odd) -/

/-- Shared Walecki decomposition data for `K_{2k+1}` (`k ≥ 2`) exposing the TWO canonical
endpoint-edge truncations:
1. **Profile (a)** (`delEdges ⊤ {s(0, 2k)}`): `ec(0) = 1`, `ec(2k) = 1`, `ec = 2` on `{1..k}`,
   `ec = 0` on `{k+1..2k-1}`.
2. **Profile (b)** (`delEdges ⊤ {s(0, 1)}`): `ec(0) = 1`, `ec(1) = 3`, `ec = 2` on `{2..k}`,
   `ec = 0` on `{k+1..2k}`. -/
private theorem complete_odd_minus_edge_canonical (k : ℕ) (hk : 2 ≤ k) :
    let v0 : Fin (2 * k + 1) := ⟨0, by omega⟩
    let v1 : Fin (2 * k + 1) := ⟨1, by omega⟩
    let vLast : Fin (2 * k + 1) := Fin.last (2 * k)
    (∃ La : List (PathPiece (delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(v0, vLast)})),
      IsPathListDecomp (delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(v0, vLast)}) La ∧
      endCount La v0 = 1 ∧ endCount La vLast = 1 ∧
      ∀ v : Fin (2 * k + 1), v ≠ v0 → v ≠ vLast →
        endCount La v = if 1 ≤ v.val ∧ v.val ≤ k then 2 else 0) ∧
    (∃ Lb : List (PathPiece (delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(v0, v1)})),
      IsPathListDecomp (delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(v0, v1)}) Lb ∧
      endCount Lb v1 = 3 ∧ endCount Lb v0 = 1 ∧
      ∀ v : Fin (2 * k + 1), v ≠ v1 → v ≠ v0 →
        endCount Lb v = if 2 ≤ v.val ∧ v.val ≤ k then 2 else 0) := by
  classical
  have hk0 : 0 < k := by omega
  let v0 : Fin (2 * k + 1) := ⟨0, by omega⟩
  let v1 : Fin (2 * k + 1) := ⟨1, by omega⟩
  let vLast : Fin (2 * k + 1) := Fin.last (2 * k)
  let spineF : ℕ → Fin (2 * k + 1) := fun i => ⟨i % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  have hspine_inj : ∀ i₁ i₂, i₁ ≤ k → i₂ ≤ k → spineF i₁ = spineF i₂ → i₁ = i₂ := by
    intro i₁ i₂ h1 h2 heq
    have hv := congrArg Fin.val heq
    dsimp only [spineF] at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact hv
  have hw0 : ∀ j : Fin k, (waleckiSeq k hk0 j 0).val = j.val := by
    intro j; unfold waleckiSeq; simp [Nat.mod_eq_of_lt (by omega : j.val < 2 * k)]
  have hw1 : ∀ j : Fin k, (waleckiSeq k hk0 j 1).val = j.val + 1 := by
    intro j; unfold waleckiSeq; simp [Nat.mod_eq_of_lt (by omega : j.val + 1 < 2 * k)]
  have hwlast : ∀ j : Fin k, (waleckiSeq k hk0 j (2 * k - 1)).val = j.val + k := by
    intro j; unfold waleckiSeq
    have hp : (2 * k - 1) % 2 ≠ 0 := by omega
    have hd : (2 * k - 1) / 2 = k - 1 := by omega
    simp only [hp, ↓reduceIte, hd]
    have : j.val + (k - 1) + 1 = j.val + k := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hedge_unique : ∀ (j₁ j₂ : Fin k) (i₁ i₂ : ℕ), i₁ < 2 * k - 1 → i₂ < 2 * k - 1 →
      s(Fin.castSucc (waleckiSeq k hk0 j₁ i₁), Fin.castSucc (waleckiSeq k hk0 j₁ (i₁ + 1))) =
      s(Fin.castSucc (waleckiSeq k hk0 j₂ i₂), Fin.castSucc (waleckiSeq k hk0 j₂ (i₂ + 1))) →
      j₁ = j₂ ∧ i₁ = i₂ := by
    intro j₁ j₂ i₁ i₂ hi₁ hi₂ heq
    have heq' : s(waleckiSeq k hk0 j₁ i₁, waleckiSeq k hk0 j₁ (i₁ + 1)) =
        s(waleckiSeq k hk0 j₂ i₂, waleckiSeq k hk0 j₂ (i₂ + 1)) :=
      sym2_map_injective (Fin.castSucc_injective (2 * k)) heq
    have hsum1 := waleckiSeq_adj_sum k hk0 j₁ hi₁
    have hsum2 := waleckiSeq_adj_sum k hk0 j₂ hi₂
    have heq_sum : (waleckiSeq k hk0 j₁ i₁).val + (waleckiSeq k hk0 j₁ (i₁ + 1)).val =
        (waleckiSeq k hk0 j₂ i₂).val + (waleckiSeq k hk0 j₂ (i₂ + 1)).val := by
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq'
      rcases heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Nat.add_comm]
    have hj : j₁ = j₂ := Fin.ext (by rw [← hsum1, heq_sum, hsum2])
    subst hj
    refine ⟨rfl, ?_⟩
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq'
    rcases heq' with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact waleckiSeq_inj k hk0 j₁ i₁ i₂ (by omega) (by omega) h1
    · have ha := waleckiSeq_inj k hk0 j₁ i₁ (i₂ + 1) (by omega) (by omega) h1
      have hb := waleckiSeq_inj k hk0 j₁ (i₁ + 1) i₂ (by omega) (by omega) h2
      omega
  -- Helper: characterize edge `s(waleckiOddSeq k hk0 j i, waleckiOddSeq k hk0 j (i+1))`
  have hwodd_step : ∀ (j : Fin k) (i : ℕ), i < 2 * k →
      (i < 2 * k - 2 ∧
        s(waleckiOddSeq k hk0 j i, waleckiOddSeq k hk0 j (i + 1)) =
          s(Fin.castSucc (waleckiSeq k hk0 j (i + 1)), Fin.castSucc (waleckiSeq k hk0 j (i + 2)))) ∨
      (i = 2 * k - 2 ∧
        s(waleckiOddSeq k hk0 j i, waleckiOddSeq k hk0 j (i + 1)) =
          s(Fin.castSucc (waleckiSeq k hk0 j (2 * k - 1)), vLast)) ∨
      (i = 2 * k - 1 ∧
        s(waleckiOddSeq k hk0 j i, waleckiOddSeq k hk0 j (i + 1)) =
          s(vLast, Fin.castSucc (waleckiSeq k hk0 j 0))) := by
    intro j i hi
    by_cases h1 : i < 2 * k - 2
    · left; refine ⟨h1, ?_⟩
      unfold waleckiOddSeq
      have ha : i < 2 * k - 1 := by omega
      have hb : i + 1 < 2 * k - 1 := by omega
      simp only [ha, hb, ↓reduceIte]
    · by_cases h2 : i = 2 * k - 2
      · right; left; refine ⟨h2, ?_⟩
        subst h2; unfold waleckiOddSeq
        have ha : 2 * k - 2 < 2 * k - 1 := by omega
        have hc : 2 * k - 2 + 1 = 2 * k - 1 := by omega
        simp only [ha, hc, lt_irrefl, ↓reduceIte, vLast]
      · right; right
        have h3 : i = 2 * k - 1 := by omega
        refine ⟨h3, ?_⟩
        subst h3; unfold waleckiOddSeq
        have ha : ¬ (2 * k - 1 < 2 * k - 1) := by omega
        have hc : ¬ (2 * k - 1 + 1 = 2 * k - 1) := by omega
        have hd : ¬ (2 * k - 1 + 1 < 2 * k - 1) := by omega
        simp only [ha, hc, hd, ↓reduceIte, vLast]
  have hcast0 : Fin.castSucc (waleckiSeq k hk0 ⟨0, hk0⟩ 0) = v0 := by
    apply Fin.ext; simp [hw0, v0]
  have hcast1 : Fin.castSucc (waleckiSeq k hk0 ⟨0, hk0⟩ 1) = v1 := by
    apply Fin.ext; simp [hw1, v1]
  have hspine_cast : ∀ (j : Fin k),
      spineF j.val = Fin.castSucc (waleckiSeq k hk0 j 0) ∧
      spineF (j.val + 1) = Fin.castSucc (waleckiSeq k hk0 j 1) := by
    intro j
    constructor
    · apply Fin.ext; simp [spineF, hw0, Nat.mod_eq_of_lt (by omega : j.val < 2 * k + 1)]
    · apply Fin.ext; simp [spineF, hw1, Nat.mod_eq_of_lt (by omega : j.val + 1 < 2 * k + 1)]
  -- Helper: every edge `s(a, b)` of `⊤` falls in the Walecki partition!
  have htop_cover : ∀ (a b : Fin (2 * k + 1)), a ≠ b →
      (∃ j : Fin k, s(a, b) = s(Fin.castSucc (waleckiSeq k hk0 j 0), Fin.castSucc (waleckiSeq k hk0 j 1))) ∨
      (∃ (j : Fin k) (i : ℕ), 1 ≤ i ∧ i < 2 * k - 1 ∧
        s(a, b) = s(Fin.castSucc (waleckiSeq k hk0 j i), Fin.castSucc (waleckiSeq k hk0 j (i + 1)))) ∨
      (∃ j : Fin k, s(a, b) = s(Fin.castSucc (waleckiSeq k hk0 j (2 * k - 1)), vLast)) ∨
      (∃ j : Fin k, s(a, b) = s(vLast, Fin.castSucc (waleckiSeq k hk0 j 0))) := by
    intro a b hab
    by_cases ha : a = vLast
    · subst ha
      have hblt : b.val < 2 * k := by
        have := b.isLt; have hne : b.val ≠ 2 * k := fun h => hab (Fin.ext (by simp [vLast, h])).symm
        omega
      by_cases hbk : b.val < k
      · right; right; right
        refine ⟨⟨b.val, hbk⟩, ?_⟩
        have hb_eq : b = Fin.castSucc (waleckiSeq k hk0 ⟨b.val, hbk⟩ 0) :=
          Fin.ext (by simp [hw0])
        exact congrArg (fun x => s(vLast, x)) hb_eq
      · right; right; left
        refine ⟨⟨b.val - k, by omega⟩, ?_⟩
        have hb_eq : b = Fin.castSucc (waleckiSeq k hk0 ⟨b.val - k, by omega⟩ (2 * k - 1)) :=
          Fin.ext (by simp [hwlast]; omega)
        rw [Sym2.eq_swap]
        exact congrArg (fun x => s(x, vLast)) hb_eq
    · by_cases hb : b = vLast
      · subst hb
        have halt : a.val < 2 * k := by
          have := a.isLt; have hne : a.val ≠ 2 * k := fun h => hab (Fin.ext (by simp [vLast, h]))
          omega
        by_cases hak : a.val < k
        · right; right; right
          refine ⟨⟨a.val, hak⟩, ?_⟩
          have ha_eq : a = Fin.castSucc (waleckiSeq k hk0 ⟨a.val, hak⟩ 0) :=
            Fin.ext (by simp [hw0])
          rw [Sym2.eq_swap]
          exact congrArg (fun x => s(vLast, x)) ha_eq
        · right; right; left
          refine ⟨⟨a.val - k, by omega⟩, ?_⟩
          have ha_eq : a = Fin.castSucc (waleckiSeq k hk0 ⟨a.val - k, by omega⟩ (2 * k - 1)) :=
            Fin.ext (by simp [hwlast]; omega)
          exact congrArg (fun x => s(x, vLast)) ha_eq
      · have halt : a.val < 2 * k := by
          have := a.isLt; have hne : a.val ≠ 2 * k := fun h => ha (Fin.ext (by simp [vLast, h]))
          omega
        have hblt : b.val < 2 * k := by
          have := b.isLt; have hne : b.val ≠ 2 * k := fun h => hb (Fin.ext (by simp [vLast, h]))
          omega
        let a' : Fin (2 * k) := ⟨a.val, halt⟩
        let b' : Fin (2 * k) := ⟨b.val, hblt⟩
        have hab' : a' ≠ b' := fun h => hab (Fin.ext (by simpa [a', b'] using congrArg Fin.val h))
        obtain ⟨i, hi, heq⟩ := waleckiSeq_cover k hk0 a' b' hab'
        let j : Fin k := ⟨((a'.val + b'.val) % (2 * k)) / 2,
          Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))⟩
        have heq_cs : s(a, b) =
            s(Fin.castSucc (waleckiSeq k hk0 j i), Fin.castSucc (waleckiSeq k hk0 j (i + 1))) := by
          have ha_cs : a = Fin.castSucc a' := Fin.ext rfl
          have hb_cs : b = Fin.castSucc b' := Fin.ext rfl
          rw [ha_cs, hb_cs]
          exact congrArg (Sym2.map Fin.castSucc) heq
        by_cases hi0 : i = 0
        · subst hi0; left; exact ⟨j, heq_cs⟩
        · right; left; exact ⟨j, i, by omega, hi, heq_cs⟩
  -- Now prove Profile (a) and Profile (b)!
  constructor
  · -- === PROFILE (a): `Ga = delEdges ⊤ {s(v0, vLast)}` ===
    let Ga := delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(v0, vLast)}
    have hGa_adj : ∀ x y : Fin (2 * k + 1), Ga.Adj x y ↔ x ≠ y ∧ s(x, y) ≠ s(v0, vLast) := by
      intro x y; simp [Ga, delEdges_adj_iff]
    -- Spine piece `Sa` (full spine `[0, 1, ..., k]`):
    have hSa_adj : ∀ i < k, Ga.Adj (spineF i) (spineF (i + 1)) := by
      intro i hi
      rw [hGa_adj]
      refine ⟨fun h => by have := hspine_inj i (i + 1) (by omega) (by omega) h; omega, ?_⟩
      intro heq
      rw [Sym2.eq_iff] at heq
      have h1 : (spineF i).val = i := Nat.mod_eq_of_lt (by omega)
      have h2 : (spineF (i + 1)).val = i + 1 := Nat.mod_eq_of_lt (by omega)
      rcases heq with ⟨_, hb⟩ | ⟨ha, _⟩
      · have := congrArg Fin.val hb; rw [h2] at this; simp [vLast] at this; omega
      · have := congrArg Fin.val ha; rw [h1] at this; simp [vLast] at this; omega
    let Sa : PathPiece Ga :=
      ⟨spineF 0, spineF k, walkOfSeq Ga spineF k hSa_adj,
        walkOfSeq_isPath Ga spineF k hSa_adj hspine_inj,
        fun h => by have := hspine_inj 0 k (by omega) le_rfl h; omega⟩
    -- Path pieces `Pa j`: for `j = 0`, length `2 * k - 1` (drops last edge `s(vLast, v0)`!);
    -- for `j ≠ 0`, length `2 * k`.
    let lenA : Fin k → ℕ := fun j => if j.val = 0 then 2 * k - 1 else 2 * k
    have hPa_adj : ∀ (j : Fin k) (i : ℕ), i < lenA j →
        Ga.Adj (waleckiOddSeq k hk0 j i) (waleckiOddSeq k hk0 j (i + 1)) := by
      intro j i hi
      have hilt : i < 2 * k := by dsimp only [lenA] at hi; split_ifs at hi <;> omega
      rw [hGa_adj]
      refine ⟨fun h => by
          have := waleckiOddSeq_inj k hk0 j i (i + 1) (by omega) (by omega) h; omega, ?_⟩
      intro heq
      rcases hwodd_step j i hilt with ⟨_, hst⟩ | ⟨_, hst⟩ | ⟨h3, hst⟩
      · rw [hst] at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h
      · rw [hst] at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · have hv := congrArg Fin.val h; simp [hwlast, v0] at hv; omega
        · exact Fin.castSucc_ne_last _ h
      · rw [hst] at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨_, h⟩
        · have hv := congrArg Fin.val h; simp [vLast, v0] at hv; omega
        · have hv := congrArg Fin.val h; simp [hw0, v0] at hv
          dsimp only [lenA] at hi; rw [if_pos hv] at hi; omega
    let Pa : Fin k → PathPiece Ga := fun j =>
      ⟨waleckiOddSeq k hk0 j 0, waleckiOddSeq k hk0 j (lenA j),
        walkOfSeq Ga (waleckiOddSeq k hk0 j) (lenA j) (hPa_adj j),
        walkOfSeq_isPath Ga (waleckiOddSeq k hk0 j) (lenA j) (hPa_adj j)
          (fun i₁ i₂ h1 h2 => waleckiOddSeq_inj k hk0 j i₁ i₂
            (by dsimp only [lenA] at h1; split_ifs at h1 <;> omega)
            (by dsimp only [lenA] at h2; split_ifs at h2 <;> omega)),
        fun h => by
          have := waleckiOddSeq_inj k hk0 j 0 (lenA j) (by omega)
            (by dsimp only [lenA]; split_ifs <;> omega) h
          dsimp only [lenA] at this; split_ifs at this <;> omega⟩
    have hSa_edges : ∀ e, e ∈ Sa.walk.toSubgraph.edgeSet ↔
        ∃ j : Fin k, e = s(Fin.castSucc (waleckiSeq k hk0 j 0), Fin.castSucc (waleckiSeq k hk0 j 1)) := by
      intro e; change e ∈ (walkOfSeq Ga spineF k hSa_adj).toSubgraph.edgeSet ↔ _
      rw [walkOfSeq_mem_edgeSet]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, by rw [(hspine_cast ⟨i, hi⟩).1, (hspine_cast ⟨i, hi⟩).2]⟩
      · rintro ⟨j, rfl⟩; exact ⟨j.val, j.isLt, by rw [(hspine_cast j).1, (hspine_cast j).2]⟩
    have hPa_edges : ∀ (j : Fin k) (e : Sym2 (Fin (2 * k + 1))),
        e ∈ (Pa j).walk.toSubgraph.edgeSet ↔
        (∃ i, 1 ≤ i ∧ i < 2 * k - 1 ∧
          e = s(Fin.castSucc (waleckiSeq k hk0 j i), Fin.castSucc (waleckiSeq k hk0 j (i + 1)))) ∨
        e = s(Fin.castSucc (waleckiSeq k hk0 j (2 * k - 1)), vLast) ∨
        (j.val ≠ 0 ∧ e = s(vLast, Fin.castSucc (waleckiSeq k hk0 j 0))) := by
      intro j e; change e ∈ (walkOfSeq Ga (waleckiOddSeq k hk0 j) (lenA j) (hPa_adj j)).toSubgraph.edgeSet ↔ _
      rw [walkOfSeq_mem_edgeSet]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hilt : i < 2 * k := by dsimp only [lenA] at hi; split_ifs at hi <;> omega
        rcases hwodd_step j i hilt with ⟨h1, hst⟩ | ⟨_, hst⟩ | ⟨h3, hst⟩
        · exact Or.inl ⟨i + 1, by omega, by omega, hst⟩
        · exact Or.inr (Or.inl hst)
        · refine Or.inr (Or.inr ⟨?_, hst⟩)
          intro hj0; dsimp only [lenA] at hi; rw [if_pos hj0] at hi; omega
      · rintro (⟨i, hi1, hi2, rfl⟩ | rfl | ⟨hj0, rfl⟩)
        · refine ⟨i - 1, ?_, ?_⟩
          · dsimp only [lenA]; split_ifs <;> omega
          · rcases hwodd_step j (i - 1) (by omega) with ⟨_, hst⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
            · have ha : i - 1 + 1 = i := by omega
              have hb : i - 1 + 2 = i + 1 := by omega
              conv_rhs at hst => rw [ha, hb]
              exact hst.symm
            · omega
            · omega
        · refine ⟨2 * k - 2, ?_, ?_⟩
          · dsimp only [lenA]; split_ifs <;> omega
          · rcases hwodd_step j (2 * k - 2) (by omega) with ⟨h1, _⟩ | ⟨_, hst⟩ | ⟨h3, _⟩
            · omega
            · exact hst.symm
            · omega
        · refine ⟨2 * k - 1, ?_, ?_⟩
          · dsimp only [lenA]; rw [if_neg hj0]; omega
          · rcases hwodd_step j (2 * k - 1) (by omega) with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hst⟩
            · omega
            · omega
            · exact hst.symm
    let La : List (PathPiece Ga) := Sa :: (List.finRange k).map Pa
    refine ⟨La, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · -- `PairwiseEdgeDisj La`
      rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro Q hQ; rcases List.mem_map.mp hQ with ⟨j, _, rfl⟩
        rw [Set.disjoint_left]; intro e heS heP
        rw [hSa_edges] at heS; rcases heS with ⟨j₀, rfl⟩
        rw [hPa_edges] at heP
        rcases heP with ⟨i, hi1, hi2, heq⟩ | heq | ⟨_, heq⟩
        · have ⟨_, hi0⟩ := hedge_unique j₀ j 0 i (by omega) hi2 heq; omega
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact Fin.castSucc_ne_last _ h
      · rw [List.pairwise_map]
        refine (List.nodup_finRange k).imp fun {j₁ j₂} hjne => ?_
        rw [Set.disjoint_left]; intro e he1 he2
        rw [hPa_edges] at he1 he2
        rcases he1 with ⟨i₁, hi1a, hi1b, rfl⟩ | rfl | ⟨_, rfl⟩ <;>
        rcases he2 with ⟨i₂, hi2a, hi2b, heq⟩ | heq | ⟨_, heq⟩
        · exact hjne (hedge_unique j₁ j₂ i₁ i₂ hi1b hi2b heq).1
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact Fin.castSucc_ne_last _ h
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Fin.castSucc_ne_last _ h.symm
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          · have hv := congrArg Fin.val (Fin.castSucc_injective _ h)
            rw [hwlast, hwlast] at hv; exact hjne (Fin.ext (by omega))
          · exact Fin.castSucc_ne_last _ h
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact Fin.castSucc_ne_last _ h
          · have hv := congrArg Fin.val (Fin.castSucc_injective _ h)
            rw [hwlast, hw0] at hv; omega
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h.symm
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨_, h⟩
          · exact Fin.castSucc_ne_last _ h.symm
          · have hv := congrArg Fin.val (Fin.castSucc_injective _ h)
            rw [hw0, hwlast] at hv; omega
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨_, h⟩
          · have hv := congrArg Fin.val (Fin.castSucc_injective _ h)
            rw [hw0, hw0] at hv; exact hjne (Fin.ext hv)
          · exact Fin.castSucc_ne_last _ h
    · -- `edgeUnion La = Ga.edgeSet`
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [La, edgeUnion, Set.mem_iUnion, List.mem_cons, List.mem_map, List.mem_finRange,
        true_and, exists_prop, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨Q, rfl | ⟨j, rfl⟩, he⟩
        · exact Walk.adj_of_mem_edges Sa.walk (by rwa [Walk.mem_edges_toSubgraph] at he)
        · exact Walk.adj_of_mem_edges (Pa j).walk (by rwa [Walk.mem_edges_toSubgraph] at he)
      · intro hab_adj
        rcases (hGa_adj a b).mp hab_adj with ⟨hab, hne⟩
        rcases htop_cover a b hab with ⟨j, heq⟩ | ⟨j, i, hi1, hi2, heq⟩ | ⟨j, heq⟩ | ⟨j, heq⟩
        · exact ⟨Sa, Or.inl rfl, (hSa_edges _).mpr ⟨j, heq⟩⟩
        · exact ⟨Pa j, Or.inr ⟨j, rfl⟩, (hPa_edges j _).mpr (Or.inl ⟨i, hi1, hi2, heq⟩)⟩
        · exact ⟨Pa j, Or.inr ⟨j, rfl⟩, (hPa_edges j _).mpr (Or.inr (Or.inl heq))⟩
        · have hj0 : j.val ≠ 0 := by
            intro hj
            have hjeq : j = ⟨0, hk0⟩ := Fin.ext hj
            rw [hjeq, hcast0] at heq
            exact hne (heq.trans Sym2.eq_swap)
          exact ⟨Pa j, Or.inr ⟨j, rfl⟩, (hPa_edges j _).mpr (Or.inr (Or.inr ⟨hj0, heq⟩))⟩
    · -- Endpoints of `Sa` and `Pa j`!
      have hSa_fst : Sa.fst = v0 := Fin.ext (by simp [Sa, spineF, v0])
      have hSa_snd : Sa.snd.val = k := by
        simp [Sa, spineF, Nat.mod_eq_of_lt (by omega : k < 2 * k + 1)]
      have hPa_fst : ∀ j : Fin k, (Pa j).fst.val = j.val + 1 := by
        intro j; change (waleckiOddSeq k hk0 j 0).val = j.val + 1
        unfold waleckiOddSeq; have h0 : 0 < 2 * k - 1 := by omega
        simp only [h0, ↓reduceIte, Fin.val_castSucc, hw1]
      have hPa_snd : ∀ j : Fin k, (Pa j).snd = if j.val = 0 then vLast else ⟨j.val, by omega⟩ := by
        intro j
        change waleckiOddSeq k hk0 j (lenA j) = _
        dsimp only [lenA]
        by_cases hj0 : j.val = 0
        · rw [if_pos hj0, if_pos hj0]
          unfold waleckiOddSeq; simp [vLast]
        · rw [if_neg hj0, if_neg hj0]
          apply Fin.ext; unfold waleckiOddSeq
          have h1 : ¬ (2 * k < 2 * k - 1) := by omega
          have h2 : ¬ (2 * k = 2 * k - 1) := by omega
          simp only [h1, h2, ↓reduceIte, Fin.val_castSucc, hw0]
      have hend_eq : ∀ v : Fin (2 * k + 1),
          endCount La v =
            (if Sa.fst = v then 1 else 0) + (if Sa.snd = v then 1 else 0) +
            ((List.finRange k).map (fun j : Fin k => if (Pa j).fst = v then 1 else 0)).sum +
            ((List.finRange k).map (fun j : Fin k => if (Pa j).snd = v then 1 else 0)).sum := by
        intro v
        rw [endCount_eq_sum_fst_snd]
        simp only [La, List.map_cons, List.sum_cons, List.map_map]
        have hsum_add : ∀ (l : List (Fin k)) (f g : Fin k → ℕ),
            (l.map (fun j => f j + g j)).sum = (l.map f).sum + (l.map g).sum := by
          intro l f g; induction l with | nil => simp | cons x xs ih => simp [ih]; omega
        have hm := hsum_add (List.finRange k) (fun j => if (Pa j).fst = v then 1 else 0)
          (fun j => if (Pa j).snd = v then 1 else 0)
        change ((if Sa.fst = v then 1 else 0) + (if Sa.snd = v then 1 else 0)) +
          ((List.finRange k).map (fun j => (if (Pa j).fst = v then 1 else 0) +
            (if (Pa j).snd = v then 1 else 0))).sum = _
        rw [hm]; omega
      have hcount_fst : ∀ v : Fin (2 * k + 1),
          ((List.finRange k).map (fun j : Fin k => if (Pa j).fst = v then 1 else 0)).sum =
            if 1 ≤ v.val ∧ v.val ≤ k then 1 else 0 := by
        intro v
        have hcongr : (List.finRange k).map (fun j : Fin k => if (Pa j).fst = v then 1 else 0) =
            (List.finRange k).map (fun j : Fin k => if j.val + 1 = v.val then 1 else 0) :=
          List.map_congr_left fun j _ => by
            have : (Pa j).fst = v ↔ j.val + 1 = v.val := by rw [← hPa_fst j]; exact Fin.ext_iff
            simp [this]
        rw [hcongr, ← Multiset.sum_coe, ← Multiset.map_coe]
        change ∑ j : Fin k, (if j.val + 1 = v.val then 1 else 0) = _
        rw [Finset.sum_boole, Nat.cast_id]
        by_cases hv : 1 ≤ v.val ∧ v.val ≤ k
        · rw [if_pos hv]
          have heq : Finset.univ.filter (fun j : Fin k => j.val + 1 = v.val) = {⟨v.val - 1, by omega⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            omega
          rw [heq, Finset.card_singleton]
        · rw [if_neg hv]
          have heq : Finset.univ.filter (fun j : Fin k => j.val + 1 = v.val) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            omega
          rw [heq, Finset.card_empty]
      have hcount_snd : ∀ v : Fin (2 * k + 1),
          ((List.finRange k).map (fun j : Fin k => if (Pa j).snd = v then 1 else 0)).sum =
            if (1 ≤ v.val ∧ v.val < k) ∨ v = vLast then 1 else 0 := by
        intro v
        rw [← Multiset.sum_coe, ← Multiset.map_coe]
        change ∑ j : Fin k, (if (Pa j).snd = v then 1 else 0) = _
        rw [Finset.sum_boole, Nat.cast_id]
        by_cases hvL : v = vLast
        · subst hvL
          have hcond : (1 ≤ vLast.val ∧ vLast.val < k) ∨ vLast = vLast := Or.inr rfl
          rw [if_pos hcond]
          have heq : Finset.univ.filter (fun j : Fin k => (Pa j).snd = vLast) = {⟨0, hk0⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hPa_snd]
            by_cases hj0 : j.val = 0
            · rw [if_pos hj0]; simp [Fin.ext_iff, hj0]
            · rw [if_neg hj0]; simp [Fin.ext_iff, vLast, hj0]; omega
          rw [heq, Finset.card_singleton]
        · by_cases hv : 1 ≤ v.val ∧ v.val < k
          · rw [if_pos (Or.inl hv)]
            have heq : Finset.univ.filter (fun j : Fin k => (Pa j).snd = v) = {⟨v.val, hv.2⟩} := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hPa_snd]
              by_cases hj0 : j.val = 0
              · rw [if_pos hj0]; simp [Fin.ext_iff, hj0]; omega
              · rw [if_neg hj0]; simp [Fin.ext_iff]
            rw [heq, Finset.card_singleton]
          · rw [if_neg (by tauto)]
            have heq : Finset.univ.filter (fun j : Fin k => (Pa j).snd = v) = ∅ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, hPa_snd]
              by_cases hj0 : j.val = 0
              · rw [if_pos hj0]; exact Ne.symm hvL
              · rw [if_neg hj0]; intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [heq, Finset.card_empty]
      -- Now evaluate `endCount La v0`!
      rw [hend_eq v0, hcount_fst v0, hcount_snd v0, hSa_fst]
      have hne_s : Sa.snd ≠ v0 := fun h => by have := congrArg Fin.val h; rw [hSa_snd] at this; simp [v0] at this; omega
      have hne_L : v0 ≠ vLast := fun h => by have := congrArg Fin.val h; simp [v0, vLast] at this; omega
      rw [if_pos rfl, if_neg hne_s, if_neg (by simp [v0]),
        if_neg (fun h => h.elim (fun h1 => by have := h1.1; simp [v0] at this) hne_L)]
    · -- `endCount La vLast = 1`
      have hSa_fst : Sa.fst = v0 := Fin.ext (by simp [Sa, spineF, v0])
      have hSa_snd : Sa.snd.val = k := by
        simp [Sa, spineF, Nat.mod_eq_of_lt (by omega : k < 2 * k + 1)]
      have hPa_fst : ∀ j : Fin k, (Pa j).fst.val = j.val + 1 := by
        intro j; change (waleckiOddSeq k hk0 j 0).val = j.val + 1
        unfold waleckiOddSeq; have h0 : 0 < 2 * k - 1 := by omega
        simp only [h0, ↓reduceIte, Fin.val_castSucc, hw1]
      have hPa_snd : ∀ j : Fin k, (Pa j).snd = if j.val = 0 then vLast else ⟨j.val, by omega⟩ := by
        intro j; change waleckiOddSeq k hk0 j (lenA j) = _; dsimp only [lenA]
        by_cases hj0 : j.val = 0
        · rw [if_pos hj0, if_pos hj0]; unfold waleckiOddSeq; simp [vLast]
        · rw [if_neg hj0, if_neg hj0]; apply Fin.ext; unfold waleckiOddSeq
          have h1 : ¬ (2 * k < 2 * k - 1) := by omega
          have h2 : ¬ (2 * k = 2 * k - 1) := by omega
          simp only [h1, h2, ↓reduceIte, Fin.val_castSucc, hw0]
      rw [endCount_eq_sum_fst_snd]
      simp only [La, List.map_cons, List.sum_cons, List.map_map]
      have h1 : Sa.fst ≠ vLast := fun h => by rw [hSa_fst] at h; have := congrArg Fin.val h; simp [v0, vLast] at this; omega
      have h2 : Sa.snd ≠ vLast := fun h => by have := congrArg Fin.val h; rw [hSa_snd] at this; simp [vLast] at this; omega
      rw [if_neg h1, if_neg h2, Nat.add_zero, Nat.zero_add]
      rw [← Multiset.sum_coe, ← Multiset.map_coe]
      change ∑ j : Fin k, ((if (Pa j).fst = vLast then 1 else 0) + (if (Pa j).snd = vLast then 1 else 0)) = 1
      have hzero : ∀ j : Fin k, (Pa j).fst ≠ vLast := fun j h => by
        have := congrArg Fin.val h; rw [hPa_fst j] at this; simp [vLast] at this; omega
      simp only [hzero, ↓reduceIte, Nat.zero_add, Finset.sum_boole, Nat.cast_id]
      have heq : Finset.univ.filter (fun j : Fin k => (Pa j).snd = vLast) = {⟨0, hk0⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hPa_snd]
        by_cases hj0 : j.val = 0
        · rw [if_pos hj0]; simp [Fin.ext_iff, hj0]
        · rw [if_neg hj0]; simp [Fin.ext_iff, vLast, hj0]; omega
      rw [heq, Finset.card_singleton]
    · -- `∀ v ≠ v0, v ≠ vLast, endCount La v = if 1 ≤ v.val ∧ v.val ≤ k then 2 else 0`
      intro v hv0 hvL
      have hSa_fst : Sa.fst = v0 := Fin.ext (by simp [Sa, spineF, v0])
      have hSa_snd : Sa.snd.val = k := by
        simp [Sa, spineF, Nat.mod_eq_of_lt (by omega : k < 2 * k + 1)]
      have hPa_fst : ∀ j : Fin k, (Pa j).fst.val = j.val + 1 := by
        intro j; change (waleckiOddSeq k hk0 j 0).val = j.val + 1
        unfold waleckiOddSeq; have h0 : 0 < 2 * k - 1 := by omega
        simp only [h0, ↓reduceIte, Fin.val_castSucc, hw1]
      have hPa_snd : ∀ j : Fin k, (Pa j).snd = if j.val = 0 then vLast else ⟨j.val, by omega⟩ := by
        intro j; change waleckiOddSeq k hk0 j (lenA j) = _; dsimp only [lenA]
        by_cases hj0 : j.val = 0
        · rw [if_pos hj0, if_pos hj0]; unfold waleckiOddSeq; simp [vLast]
        · rw [if_neg hj0, if_neg hj0]; apply Fin.ext; unfold waleckiOddSeq
          have h1 : ¬ (2 * k < 2 * k - 1) := by omega
          have h2 : ¬ (2 * k = 2 * k - 1) := by omega
          simp only [h1, h2, ↓reduceIte, Fin.val_castSucc, hw0]
      rw [endCount_eq_sum_fst_snd]
      simp only [La, List.map_cons, List.sum_cons, List.map_map]
      rw [← Multiset.sum_coe, ← Multiset.map_coe]
      change ((if Sa.fst = v then 1 else 0) + (if Sa.snd = v then 1 else 0)) +
        ∑ j : Fin k, ((if (Pa j).fst = v then 1 else 0) + (if (Pa j).snd = v then 1 else 0)) = _
      rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id]
      have h1 : Sa.fst ≠ v := by rw [hSa_fst]; exact hv0.symm
      have h_fst_eq : (Finset.univ.filter (fun j : Fin k => (Pa j).fst = v)).card =
          if 1 ≤ v.val ∧ v.val ≤ k then 1 else 0 := by
        by_cases hv : 1 ≤ v.val ∧ v.val ≤ k
        · rw [if_pos hv]
          have heq : Finset.univ.filter (fun j : Fin k => (Pa j).fst = v) = {⟨v.val - 1, by omega⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            rw [hPa_fst j]; omega
          rw [heq, Finset.card_singleton]
        · rw [if_neg hv]
          have heq : Finset.univ.filter (fun j : Fin k => (Pa j).fst = v) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro h; have := congrArg Fin.val h; rw [hPa_fst j] at this; omega
          rw [heq, Finset.card_empty]
      have h_snd_eq : (Finset.univ.filter (fun j : Fin k => (Pa j).snd = v)).card =
          if 1 ≤ v.val ∧ v.val < k then 1 else 0 := by
        by_cases hv : 1 ≤ v.val ∧ v.val < k
        · rw [if_pos hv]
          have heq : Finset.univ.filter (fun j : Fin k => (Pa j).snd = v) = {⟨v.val, hv.2⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hPa_snd]
            by_cases hj0 : j.val = 0
            · rw [if_pos hj0]; simp [Fin.ext_iff, hj0]; omega
            · rw [if_neg hj0]; simp [Fin.ext_iff]
          rw [heq, Finset.card_singleton]
        · rw [if_neg hv]
          have heq : Finset.univ.filter (fun j : Fin k => (Pa j).snd = v) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, hPa_snd]
            by_cases hj0 : j.val = 0
            · rw [if_pos hj0]; exact hvL.symm
            · rw [if_neg hj0]; intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [heq, Finset.card_empty]
      rw [if_neg h1, h_fst_eq, h_snd_eq]
      have hSa_snd_iff : Sa.snd = v ↔ v.val = k := by
        constructor
        · intro h; rw [← h, hSa_snd]
        · intro h; exact Fin.ext (by rw [hSa_snd, h])
      by_cases hvk : v.val = k
      · have hcond1 : 1 ≤ v.val ∧ v.val ≤ k := ⟨by omega, by omega⟩
        have hcond2 : ¬ (1 ≤ v.val ∧ v.val < k) := by omega
        rw [if_pos (hSa_snd_iff.mpr hvk), if_pos hcond1, if_neg hcond2, if_pos hcond1]
        omega
      · rw [if_neg (fun h => hvk (hSa_snd_iff.mp h))]
        by_cases hv : 1 ≤ v.val ∧ v.val < k
        · have hcond1 : 1 ≤ v.val ∧ v.val ≤ k := ⟨hv.1, by omega⟩
          rw [if_pos hcond1, if_pos hv, if_pos hcond1]; omega
        · have hcond1 : ¬ (1 ≤ v.val ∧ v.val ≤ k) := by omega
          rw [if_neg hcond1, if_neg hv, if_neg hcond1]; omega
  · -- === PROFILE (b): `Gb = delEdges ⊤ {s(v0, v1)}` ===
    let Gb := delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(v0, v1)}
    have hGb_adj : ∀ x y : Fin (2 * k + 1), Gb.Adj x y ↔ x ≠ y ∧ s(x, y) ≠ s(v0, v1) := by
      intro x y; simp [Gb, delEdges_adj_iff]
    -- Truncated spine `Sb` (`[1, 2, ..., k]`, length `k - 1 ≥ 1`!):
    let spineB : ℕ → Fin (2 * k + 1) := fun i => spineF (i + 1)
    have hSb_adj : ∀ i < k - 1, Gb.Adj (spineB i) (spineB (i + 1)) := by
      intro i hi
      rw [hGb_adj]
      refine ⟨fun h => by have := hspine_inj (i + 1) (i + 2) (by omega) (by omega) h; omega, ?_⟩
      intro heq
      rw [Sym2.eq_iff] at heq
      have h1 : (spineB i).val = i + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (spineB (i + 1)).val = i + 2 := Nat.mod_eq_of_lt (by omega)
      rcases heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · have := congrArg Fin.val ha; rw [h1] at this; simp [v0] at this
      · have := congrArg Fin.val hb; rw [h2] at this; simp [v0] at this
    let Sb : PathPiece Gb :=
      ⟨spineB 0, spineB (k - 1), walkOfSeq Gb spineB (k - 1) hSb_adj,
        walkOfSeq_isPath Gb spineB (k - 1) hSb_adj
          (fun i₁ i₂ h1 h2 heq => by
            have := hspine_inj (i₁ + 1) (i₂ + 1) (by omega) (by omega) heq; omega),
        fun h => by have := hspine_inj 1 k (by omega) le_rfl (by simpa [spineB, Nat.sub_add_cancel (by omega : 1 ≤ k)] using h); omega⟩
    -- Full Walecki paths `Pb j` (length `2 * k` for ALL `j : Fin k`!):
    have hPb_adj : ∀ (j : Fin k) (i : ℕ), i < 2 * k →
        Gb.Adj (waleckiOddSeq k hk0 j i) (waleckiOddSeq k hk0 j (i + 1)) := by
      intro j i hi
      rw [hGb_adj]
      refine ⟨fun h => by have := waleckiOddSeq_inj k hk0 j i (i + 1) (by omega) (by omega) h; omega, ?_⟩
      intro heq
      rcases hwodd_step j i hi with ⟨h1, hst⟩ | ⟨_, hst⟩ | ⟨_, hst⟩
      · rw [hst, ← hcast0, ← hcast1] at heq
        have ⟨_, hi0⟩ := hedge_unique j ⟨0, hk0⟩ (i + 1) 0 (by omega) (by omega) heq
        omega
      · rw [hst] at heq; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨_, h⟩
        · have := congrArg Fin.val h; simp [vLast, v1] at this
        · have := congrArg Fin.val h; simp [vLast, v0] at this; omega
      · rw [hst] at heq; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · have := congrArg Fin.val h; simp [vLast, v0] at this; omega
        · have := congrArg Fin.val h; simp [vLast, v1] at this
    let Pb : Fin k → PathPiece Gb := fun j =>
      ⟨waleckiOddSeq k hk0 j 0, waleckiOddSeq k hk0 j (2 * k),
        walkOfSeq Gb (waleckiOddSeq k hk0 j) (2 * k) (hPb_adj j),
        walkOfSeq_isPath Gb (waleckiOddSeq k hk0 j) (2 * k) (hPb_adj j) (waleckiOddSeq_inj k hk0 j),
        fun h => by have := waleckiOddSeq_inj k hk0 j 0 (2 * k) (by omega) le_rfl h; omega⟩
    have hSb_edges : ∀ e, e ∈ Sb.walk.toSubgraph.edgeSet ↔
        ∃ j : Fin k, j.val ≠ 0 ∧
          e = s(Fin.castSucc (waleckiSeq k hk0 j 0), Fin.castSucc (waleckiSeq k hk0 j 1)) := by
      intro e; change e ∈ (walkOfSeq Gb spineB (k - 1) hSb_adj).toSubgraph.edgeSet ↔ _
      rw [walkOfSeq_mem_edgeSet]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨i + 1, by omega⟩, by simp, ?_⟩
        change s(spineF (i + 1), spineF (i + 1 + 1)) = _
        rw [(hspine_cast ⟨i + 1, by omega⟩).1, (hspine_cast ⟨i + 1, by omega⟩).2]
      · rintro ⟨j, hj0, rfl⟩
        refine ⟨j.val - 1, by omega, ?_⟩
        change _ = s(spineF (j.val - 1 + 1), spineF (j.val - 1 + 1 + 1))
        have hsub : j.val - 1 + 1 = j.val := by omega
        rw [hsub, (hspine_cast j).1, (hspine_cast j).2]
    have hPb_edges : ∀ (j : Fin k) (e : Sym2 (Fin (2 * k + 1))),
        e ∈ (Pb j).walk.toSubgraph.edgeSet ↔
        (∃ i, 1 ≤ i ∧ i < 2 * k - 1 ∧
          e = s(Fin.castSucc (waleckiSeq k hk0 j i), Fin.castSucc (waleckiSeq k hk0 j (i + 1)))) ∨
        e = s(Fin.castSucc (waleckiSeq k hk0 j (2 * k - 1)), vLast) ∨
        e = s(vLast, Fin.castSucc (waleckiSeq k hk0 j 0)) := by
      intro j e; change e ∈ (walkOfSeq Gb (waleckiOddSeq k hk0 j) (2 * k) (hPb_adj j)).toSubgraph.edgeSet ↔ _
      rw [walkOfSeq_mem_edgeSet]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases hwodd_step j i hi with ⟨h1, hst⟩ | ⟨_, hst⟩ | ⟨_, hst⟩
        · exact Or.inl ⟨i + 1, by omega, by omega, hst⟩
        · exact Or.inr (Or.inl hst)
        · exact Or.inr (Or.inr hst)
      · rintro (⟨i, hi1, hi2, rfl⟩ | rfl | rfl)
        · refine ⟨i - 1, by omega, ?_⟩
          rcases hwodd_step j (i - 1) (by omega) with ⟨_, hst⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
          · have ha : i - 1 + 1 = i := by omega
            have hb : i - 1 + 2 = i + 1 := by omega
            conv_rhs at hst => rw [ha, hb]
            exact hst.symm
          · omega
          · omega
        · refine ⟨2 * k - 2, by omega, ?_⟩
          rcases hwodd_step j (2 * k - 2) (by omega) with ⟨h1, _⟩ | ⟨_, hst⟩ | ⟨h3, _⟩
          · omega
          · exact hst.symm
          · omega
        · refine ⟨2 * k - 1, by omega, ?_⟩
          rcases hwodd_step j (2 * k - 1) (by omega) with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hst⟩
          · omega
          · omega
          · exact hst.symm
    let Lb : List (PathPiece Gb) := Sb :: (List.finRange k).map Pb
    refine ⟨Lb, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · -- `PairwiseEdgeDisj Lb`
      rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro Q hQ; rcases List.mem_map.mp hQ with ⟨j, _, rfl⟩
        rw [Set.disjoint_left]; intro e heS heP
        rw [hSb_edges] at heS; rcases heS with ⟨j₀, _, rfl⟩
        rw [hPb_edges] at heP
        rcases heP with ⟨i, hi1, hi2, heq⟩ | heq | heq
        · have ⟨_, hi0⟩ := hedge_unique j₀ j 0 i (by omega) hi2 heq; omega
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact Fin.castSucc_ne_last _ h
      · rw [List.pairwise_map]
        refine (List.nodup_finRange k).imp fun {j₁ j₂} hjne => ?_
        rw [Set.disjoint_left]; intro e he1 he2
        rw [hPb_edges] at he1 he2
        rcases he1 with ⟨i₁, hi1a, hi1b, rfl⟩ | rfl | rfl <;>
        rcases he2 with ⟨i₂, hi2a, hi2b, heq⟩ | heq | heq
        · exact hjne (hedge_unique j₁ j₂ i₁ i₂ hi1b hi2b heq).1
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact Fin.castSucc_ne_last _ h
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Fin.castSucc_ne_last _ h.symm
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          · have hv := congrArg Fin.val (Fin.castSucc_injective _ h)
            rw [hwlast, hwlast] at hv; exact hjne (Fin.ext (by omega))
          · exact Fin.castSucc_ne_last _ h
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact Fin.castSucc_ne_last _ h
          · have hv := congrArg Fin.val (Fin.castSucc_injective _ h)
            rw [hwlast, hw0] at hv; omega
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h.symm
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨_, h⟩
          · exact Fin.castSucc_ne_last _ h.symm
          · have hv := congrArg Fin.val (Fin.castSucc_injective _ h)
            rw [hw0, hwlast] at hv; omega
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨_, h⟩
          · have hv := congrArg Fin.val (Fin.castSucc_injective _ h)
            rw [hw0, hw0] at hv; exact hjne (Fin.ext hv)
          · exact Fin.castSucc_ne_last _ h
    · -- `edgeUnion Lb = Gb.edgeSet`
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [Lb, edgeUnion, Set.mem_iUnion, List.mem_cons, List.mem_map, List.mem_finRange,
        true_and, exists_prop, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨Q, rfl | ⟨j, rfl⟩, he⟩
        · exact Walk.adj_of_mem_edges Sb.walk (by rwa [Walk.mem_edges_toSubgraph] at he)
        · exact Walk.adj_of_mem_edges (Pb j).walk (by rwa [Walk.mem_edges_toSubgraph] at he)
      · intro hab_adj
        rcases (hGb_adj a b).mp hab_adj with ⟨hab, hne⟩
        rcases htop_cover a b hab with ⟨j, heq⟩ | ⟨j, i, hi1, hi2, heq⟩ | ⟨j, heq⟩ | ⟨j, heq⟩
        · have hj0 : j.val ≠ 0 := by
            intro hj
            have hjeq : j = ⟨0, hk0⟩ := Fin.ext hj
            rw [hjeq, hcast0, hcast1] at heq
            exact hne heq
          exact ⟨Sb, Or.inl rfl, (hSb_edges _).mpr ⟨j, hj0, heq⟩⟩
        · exact ⟨Pb j, Or.inr ⟨j, rfl⟩, (hPb_edges j _).mpr (Or.inl ⟨i, hi1, hi2, heq⟩)⟩
        · exact ⟨Pb j, Or.inr ⟨j, rfl⟩, (hPb_edges j _).mpr (Or.inr (Or.inl heq))⟩
        · exact ⟨Pb j, Or.inr ⟨j, rfl⟩, (hPb_edges j _).mpr (Or.inr (Or.inr heq))⟩
    · -- Endpoints of `Sb` and `Pb j`!
      have hSb_fst : Sb.fst = v1 := Fin.ext (by simp [Sb, spineB, spineF, v1, Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)])
      have hSb_snd : Sb.snd.val = k := by
        simp [Sb, spineB, spineF, Nat.sub_add_cancel (by omega : 1 ≤ k),
          Nat.mod_eq_of_lt (by omega : k < 2 * k + 1)]
      have hPb_fst : ∀ j : Fin k, (Pb j).fst.val = j.val + 1 := by
        intro j; change (waleckiOddSeq k hk0 j 0).val = j.val + 1
        unfold waleckiOddSeq; have h0 : 0 < 2 * k - 1 := by omega
        simp only [h0, ↓reduceIte, Fin.val_castSucc, hw1]
      have hPb_snd : ∀ j : Fin k, (Pb j).snd.val = j.val := by
        intro j; change (waleckiOddSeq k hk0 j (2 * k)).val = j.val
        unfold waleckiOddSeq
        have h1 : ¬ (2 * k < 2 * k - 1) := by omega
        have h2 : ¬ (2 * k = 2 * k - 1) := by omega
        simp only [h1, h2, ↓reduceIte, Fin.val_castSucc, hw0]
      rw [endCount_eq_sum_fst_snd]
      simp only [Lb, List.map_cons, List.sum_cons, List.map_map]
      rw [← Multiset.sum_coe, ← Multiset.map_coe]
      change ((if Sb.fst = v1 then 1 else 0) + (if Sb.snd = v1 then 1 else 0)) +
        ∑ j : Fin k, ((if (Pb j).fst = v1 then 1 else 0) + (if (Pb j).snd = v1 then 1 else 0)) = 3
      rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id]
      have h2 : Sb.snd ≠ v1 := fun h => by have := congrArg Fin.val h; rw [hSb_snd] at this; simp [v1] at this; omega
      have hf1 : Finset.univ.filter (fun j : Fin k => (Pb j).fst = v1) = {⟨0, hk0⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        rw [hPb_fst j]; simp [v1]
      have hs1 : Finset.univ.filter (fun j : Fin k => (Pb j).snd = v1) = {⟨1, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        rw [hPb_snd j]
      rw [if_pos hSb_fst, if_neg h2, hf1, hs1, Finset.card_singleton, Finset.card_singleton]
      omega
    · -- `endCount Lb v0 = 1`
      have hSb_fst : Sb.fst = v1 := Fin.ext (by simp [Sb, spineB, spineF, v1, Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)])
      have hSb_snd : Sb.snd.val = k := by
        simp [Sb, spineB, spineF, Nat.sub_add_cancel (by omega : 1 ≤ k),
          Nat.mod_eq_of_lt (by omega : k < 2 * k + 1)]
      have hPb_fst : ∀ j : Fin k, (Pb j).fst.val = j.val + 1 := by
        intro j; change (waleckiOddSeq k hk0 j 0).val = j.val + 1
        unfold waleckiOddSeq; have h0 : 0 < 2 * k - 1 := by omega
        simp only [h0, ↓reduceIte, Fin.val_castSucc, hw1]
      have hPb_snd : ∀ j : Fin k, (Pb j).snd.val = j.val := by
        intro j; change (waleckiOddSeq k hk0 j (2 * k)).val = j.val
        unfold waleckiOddSeq
        have h1 : ¬ (2 * k < 2 * k - 1) := by omega
        have h2 : ¬ (2 * k = 2 * k - 1) := by omega
        simp only [h1, h2, ↓reduceIte, Fin.val_castSucc, hw0]
      rw [endCount_eq_sum_fst_snd]
      simp only [Lb, List.map_cons, List.sum_cons, List.map_map]
      rw [← Multiset.sum_coe, ← Multiset.map_coe]
      change ((if Sb.fst = v0 then 1 else 0) + (if Sb.snd = v0 then 1 else 0)) +
        ∑ j : Fin k, ((if (Pb j).fst = v0 then 1 else 0) + (if (Pb j).snd = v0 then 1 else 0)) = 1
      rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id]
      have h1 : Sb.fst ≠ v0 := fun h => by rw [hSb_fst] at h; have := congrArg Fin.val h; simp [v0, v1] at this
      have h2 : Sb.snd ≠ v0 := fun h => by have := congrArg Fin.val h; rw [hSb_snd] at this; simp [v0] at this; omega
      have hf0 : Finset.univ.filter (fun j : Fin k => (Pb j).fst = v0) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; have := congrArg Fin.val h; rw [hPb_fst j] at this; simp [v0] at this
      have hs0 : Finset.univ.filter (fun j : Fin k => (Pb j).snd = v0) = {⟨0, hk0⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        rw [hPb_snd j]
      rw [if_neg h1, if_neg h2, hf0, hs0, Finset.card_empty, Finset.card_singleton]
      omega
    · -- `∀ v ≠ v1, v ≠ v0, endCount Lb v = if 2 ≤ v.val ∧ v.val ≤ k then 2 else 0`
      intro v hv1 hv0
      have hSb_fst : Sb.fst = v1 := Fin.ext (by simp [Sb, spineB, spineF, v1, Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)])
      have hSb_snd : Sb.snd.val = k := by
        simp [Sb, spineB, spineF, Nat.sub_add_cancel (by omega : 1 ≤ k),
          Nat.mod_eq_of_lt (by omega : k < 2 * k + 1)]
      have hPb_fst : ∀ j : Fin k, (Pb j).fst.val = j.val + 1 := by
        intro j; change (waleckiOddSeq k hk0 j 0).val = j.val + 1
        unfold waleckiOddSeq; have h0 : 0 < 2 * k - 1 := by omega
        simp only [h0, ↓reduceIte, Fin.val_castSucc, hw1]
      have hPb_snd : ∀ j : Fin k, (Pb j).snd.val = j.val := by
        intro j; change (waleckiOddSeq k hk0 j (2 * k)).val = j.val
        unfold waleckiOddSeq
        have h1 : ¬ (2 * k < 2 * k - 1) := by omega
        have h2 : ¬ (2 * k = 2 * k - 1) := by omega
        simp only [h1, h2, ↓reduceIte, Fin.val_castSucc, hw0]
      have hv_ge2 : 2 ≤ v.val := by
        have h0 : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
        have h1 : v.val ≠ 1 := fun h => hv1 (Fin.ext h)
        omega
      rw [endCount_eq_sum_fst_snd]
      simp only [Lb, List.map_cons, List.sum_cons, List.map_map]
      rw [← Multiset.sum_coe, ← Multiset.map_coe]
      change ((if Sb.fst = v then 1 else 0) + (if Sb.snd = v then 1 else 0)) +
        ∑ j : Fin k, ((if (Pb j).fst = v then 1 else 0) + (if (Pb j).snd = v then 1 else 0)) = _
      rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id]
      have h1 : Sb.fst ≠ v := by rw [hSb_fst]; exact hv1.symm
      have h_fst_eq : (Finset.univ.filter (fun j : Fin k => (Pb j).fst = v)).card =
          if v.val ≤ k then 1 else 0 := by
        by_cases hv : v.val ≤ k
        · rw [if_pos hv]
          have heq : Finset.univ.filter (fun j : Fin k => (Pb j).fst = v) = {⟨v.val - 1, by omega⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            rw [hPb_fst j]; omega
          rw [heq, Finset.card_singleton]
        · rw [if_neg hv]
          have heq : Finset.univ.filter (fun j : Fin k => (Pb j).fst = v) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro h; have := congrArg Fin.val h; rw [hPb_fst j] at this; omega
          rw [heq, Finset.card_empty]
      have h_snd_eq : (Finset.univ.filter (fun j : Fin k => (Pb j).snd = v)).card =
          if v.val < k then 1 else 0 := by
        by_cases hv : v.val < k
        · rw [if_pos hv]
          have heq : Finset.univ.filter (fun j : Fin k => (Pb j).snd = v) = {⟨v.val, hv⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            rw [hPb_snd j]
          rw [heq, Finset.card_singleton]
        · rw [if_neg hv]
          have heq : Finset.univ.filter (fun j : Fin k => (Pb j).snd = v) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro h; have := congrArg Fin.val h; rw [hPb_snd j] at this; omega
          rw [heq, Finset.card_empty]
      have hSa_snd_iff : Sb.snd = v ↔ v.val = k := by
        constructor
        · intro h; rw [← h, hSb_snd]
        · intro h; exact Fin.ext (by rw [hSb_snd, h])
      rw [if_neg h1, h_fst_eq, h_snd_eq]
      by_cases hvk : v.val = k
      · have hle : v.val ≤ k := by omega
        have hlt : ¬ (v.val < k) := by omega
        rw [if_pos (hSa_snd_iff.mpr hvk), if_pos hle, if_neg hlt, if_pos ⟨hv_ge2, hle⟩]; omega
      · rw [if_neg (fun h => hvk (hSa_snd_iff.mp h))]
        by_cases hlt : v.val < k
        · have hle : v.val ≤ k := by omega
          rw [if_pos hle, if_pos hlt, if_pos ⟨hv_ge2, hle⟩]; omega
        · have hle : ¬ (v.val ≤ k) := by omega
          rw [if_neg hle, if_neg hlt, if_neg (fun h => hle h.2)]; omega

/-- Transport helper: `delEdges ⊤ {s(a₀, b₀)} ≃g delEdges ⊤ {s(a, b)}` from any `σ : V ≃ V`
with `σ a₀ = a` and `σ b₀ = b`. -/
private def delTopEdgeIso {V : Type*} (σ : V ≃ V) {a₀ b₀ a b : V}
    (ha : σ a₀ = a) (hb : σ b₀ = b) :
    delEdges (⊤ : SimpleGraph V) {s(a₀, b₀)} ≃g delEdges (⊤ : SimpleGraph V) {s(a, b)} where
  toEquiv := σ
  map_rel_iff' := by
    intro x y
    change (σ x ≠ σ y ∧ s(σ x, σ y) ∉ ({s(a, b)} : Set (Sym2 V))) ↔
      (x ≠ y ∧ s(x, y) ∉ ({s(a₀, b₀)} : Set (Sym2 V)))
    simp only [Set.mem_singleton_iff, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · rintro ⟨hxy, hne⟩
      refine ⟨hxy, fun heq => hne ?_⟩
      rw [← ha, ← hb]
      exact congrArg (Sym2.map σ) heq
    · rintro ⟨hxy, hne⟩
      refine ⟨hxy, fun heq => hne ?_⟩
      rw [← ha, ← hb] at heq
      exact sym2_map_injective σ.injective heq

/-- **Profile (a) on `K_{2k+1} - s(a, b)` for ANY `S` of cardinality `k` in `V \ {a, b}`!** -/
theorem complete_odd_minus_edge_profile_a (k : ℕ) (hk : 2 ≤ k)
    {a b : Fin (2 * k + 1)} (hab : a ≠ b)
    (S : Finset (Fin (2 * k + 1))) (ha : a ∉ S) (hb : b ∉ S) (hScard : S.card = k) :
    ∃ L : List (PathPiece (delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(a, b)})),
      IsPathListDecomp (delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(a, b)}) L ∧
      endCount L a = 1 ∧ endCount L b = 1 ∧
      ∀ v : Fin (2 * k + 1), v ≠ a → v ≠ b →
        endCount L v = if v ∈ S then 2 else 0 := by
  classical
  let v0 : Fin (2 * k + 1) := ⟨0, by omega⟩
  let vLast : Fin (2 * k + 1) := Fin.last (2 * k)
  let A₀ : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun v => 1 ≤ v.val ∧ v.val ≤ k)
  have hA₀_card : A₀.card = k := by
    let f : Fin k ↪ Fin (2 * k + 1) := ⟨fun i => ⟨i.val + 1, by omega⟩, fun i j h => Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hA₀_eq : A₀ = Finset.univ.map f := by
      ext v; simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨v.val - 1, by omega⟩, Fin.ext (by change (v.val - 1) + 1 = v.val; omega)⟩
      · rintro ⟨i, rfl⟩; have hi := i.isLt; change 1 ≤ i.val + 1 ∧ i.val + 1 ≤ k; omega
    rw [hA₀_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hv0_ne : v0 ≠ vLast := fun h => by have := congrArg Fin.val h; simp [v0, vLast] at this; omega
  have hv0_not : v0 ∉ A₀ := by simp [A₀, v0]
  have hvL_not : vLast ∉ A₀ := by simp [A₀, vLast]; omega
  obtain ⟨σ, hσa, hσb, hσS⟩ := exists_equiv_pair_finset hv0_ne hab hv0_not hvL_not ha hb (by omega)
  let iso := delTopEdgeIso σ hσa hσb
  obtain ⟨⟨La, hLa_dec, hLa0, hLaL, hLa_o⟩, _⟩ := complete_odd_minus_edge_canonical k hk
  let L := La.map (PathPiece.map iso.toHom iso.injective)
  refine ⟨L, ⟨hLa_dec.1.map iso.toHom iso.injective, ?_⟩, ?_, ?_, ?_⟩
  · rw [show L = La.map (PathPiece.map iso.toHom iso.injective) from rfl, edgeUnion_map, hLa_dec.2]
    ext e; induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨e₀, he₀, heq⟩; induction e₀ using Sym2.ind with | _ p q =>
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (iso.map_rel_iff).mpr he₀
      · exact ((iso.map_rel_iff).mpr he₀).symm
    · intro hxy
      refine ⟨s(iso.symm x, iso.symm y), (iso.symm.map_rel_iff).mpr hxy, ?_⟩
      rw [Sym2.map_mk]; change s(iso (iso.symm x), iso (iso.symm y)) = s(x, y)
      rw [iso.apply_symm_apply, iso.apply_symm_apply]
  · have h := endCount_map_apply iso.toHom iso.injective La v0
    change endCount L (σ v0) = endCount La v0 at h
    rw [hσa] at h; rw [h, hLa0]
  · have h := endCount_map_apply iso.toHom iso.injective La vLast
    change endCount L (σ vLast) = endCount La vLast at h
    rw [hσb] at h; rw [h, hLaL]
  · intro v hva hvb
    have h := endCount_map_apply iso.toHom iso.injective La (σ.symm v)
    change endCount L (σ (σ.symm v)) = endCount La (σ.symm v) at h
    rw [σ.apply_symm_apply] at h
    rw [h]
    have hs0 : σ.symm v ≠ v0 := fun heq => hva (by rw [← hσa, ← heq, σ.apply_symm_apply])
    have hsL : σ.symm v ≠ vLast := fun heq => hvb (by rw [← hσb, ← heq, σ.apply_symm_apply])
    rw [hLa_o (σ.symm v) hs0 hsL]
    have hiff : 1 ≤ (σ.symm v).val ∧ (σ.symm v).val ≤ k ↔ v ∈ S := by
      have h1 : σ.symm v ∈ A₀ ↔ 1 ≤ (σ.symm v).val ∧ (σ.symm v).val ≤ k := by simp [A₀]
      have h2 := hσS (σ.symm v)
      rw [σ.apply_symm_apply] at h2
      exact h1.symm.trans h2.symm
    by_cases hvS : v ∈ S
    · rw [if_pos (hiff.mpr hvS), if_pos hvS]
    · rw [if_neg (fun h => hvS (hiff.mp h)), if_neg hvS]

/-- **Profile (b) on `K_{2k+1} - s(a, b)` for ANY `S` of cardinality `k - 1` in `V \ {a, b}`!** -/
theorem complete_odd_minus_edge_profile_b (k : ℕ) (hk : 2 ≤ k)
    {a b : Fin (2 * k + 1)} (hab : a ≠ b)
    (S : Finset (Fin (2 * k + 1))) (ha : a ∉ S) (hb : b ∉ S) (hScard : S.card = k - 1) :
    ∃ L : List (PathPiece (delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(a, b)})),
      IsPathListDecomp (delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(a, b)}) L ∧
      endCount L a = 3 ∧ endCount L b = 1 ∧
      ∀ v : Fin (2 * k + 1), v ≠ a → v ≠ b →
        endCount L v = if v ∈ S then 2 else 0 := by
  classical
  let v0 : Fin (2 * k + 1) := ⟨0, by omega⟩
  let v1 : Fin (2 * k + 1) := ⟨1, by omega⟩
  let A₀ : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun v => 2 ≤ v.val ∧ v.val ≤ k)
  have hA₀_card : A₀.card = k - 1 := by
    let f : Fin (k - 1) ↪ Fin (2 * k + 1) := ⟨fun i => ⟨i.val + 2, by omega⟩, fun i j h => Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hA₀_eq : A₀ = Finset.univ.map f := by
      ext v; simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨v.val - 2, by omega⟩, Fin.ext (by change (v.val - 2) + 2 = v.val; omega)⟩
      · rintro ⟨i, rfl⟩; have hi := i.isLt; change 2 ≤ i.val + 2 ∧ i.val + 2 ≤ k; omega
    rw [hA₀_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hv10_ne : v1 ≠ v0 := fun h => by have := congrArg Fin.val h; simp [v0, v1] at this
  have hv1_not : v1 ∉ A₀ := by simp [A₀, v1]
  have hv0_not : v0 ∉ A₀ := by simp [A₀, v0]
  obtain ⟨σ, hσa, hσb, hσS⟩ := exists_equiv_pair_finset hv10_ne hab hv1_not hv0_not ha hb (by omega)
  let iso : delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(v0, v1)} ≃g
      delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(a, b)} :=
    { toEquiv := σ
      map_rel_iff' := by
        intro x y
        change (σ x ≠ σ y ∧ s(σ x, σ y) ∉ ({s(a, b)} : Set (Sym2 (Fin (2 * k + 1))))) ↔
          (x ≠ y ∧ s(x, y) ∉ ({s(v0, v1)} : Set (Sym2 (Fin (2 * k + 1)))))
        simp only [Set.mem_singleton_iff, ne_eq, EmbeddingLike.apply_eq_iff_eq]
        constructor
        · rintro ⟨hxy, hne⟩
          refine ⟨hxy, fun heq => hne ?_⟩
          rw [← hσa, ← hσb]
          exact congrArg (Sym2.map σ) (heq.trans Sym2.eq_swap)
        · rintro ⟨hxy, hne⟩
          refine ⟨hxy, fun heq => hne ?_⟩
          rw [← hσa, ← hσb] at heq
          exact (sym2_map_injective σ.injective
            (show Sym2.map σ s(x, y) = Sym2.map σ s(v1, v0) from heq)).trans Sym2.eq_swap }
  obtain ⟨_, ⟨Lb, hLb_dec, hLb1, hLb0, hLb_o⟩⟩ := complete_odd_minus_edge_canonical k hk
  let L := Lb.map (PathPiece.map iso.toHom iso.injective)
  have hiso_fn : ∀ x, iso x = σ x := fun _ => rfl
  refine ⟨L, ⟨hLb_dec.1.map iso.toHom iso.injective, ?_⟩, ?_, ?_, ?_⟩
  · rw [show L = Lb.map (PathPiece.map iso.toHom iso.injective) from rfl, edgeUnion_map, hLb_dec.2]
    ext e; induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨e₀, he₀, heq⟩; induction e₀ using Sym2.ind with | _ p q =>
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (iso.map_rel_iff).mpr he₀
      · exact ((iso.map_rel_iff).mpr he₀).symm
    · intro hxy
      refine ⟨s(iso.symm x, iso.symm y), (iso.symm.map_rel_iff).mpr hxy, ?_⟩
      rw [Sym2.map_mk]; change s(iso (iso.symm x), iso (iso.symm y)) = s(x, y)
      rw [iso.apply_symm_apply, iso.apply_symm_apply]
  · have h := endCount_map_apply iso.toHom iso.injective Lb v1
    change endCount L (iso v1) = endCount Lb v1 at h
    rw [hiso_fn, hσa] at h; rw [h, hLb1]
  · have h := endCount_map_apply iso.toHom iso.injective Lb v0
    change endCount L (iso v0) = endCount Lb v0 at h
    rw [hiso_fn, hσb] at h; rw [h, hLb0]
  · intro v hva hvb
    have h := endCount_map_apply iso.toHom iso.injective Lb (σ.symm v)
    change endCount L (iso (σ.symm v)) = endCount Lb (σ.symm v) at h
    rw [hiso_fn, σ.apply_symm_apply] at h
    rw [h]
    have hs1 : σ.symm v ≠ v1 := fun heq => hva (by rw [← hσa, ← heq, σ.apply_symm_apply])
    have hs0 : σ.symm v ≠ v0 := fun heq => hvb (by rw [← hσb, ← heq, σ.apply_symm_apply])
    rw [hLb_o (σ.symm v) hs1 hs0]
    have hiff : 2 ≤ (σ.symm v).val ∧ (σ.symm v).val ≤ k ↔ v ∈ S := by
      have h1 : σ.symm v ∈ A₀ ↔ 2 ≤ (σ.symm v).val ∧ (σ.symm v).val ≤ k := by simp [A₀]
      have h2 := hσS (σ.symm v)
      rw [σ.apply_symm_apply] at h2
      exact h1.symm.trans h2.symm
    by_cases hvS : v ∈ S
    · rw [if_pos (hiff.mpr hvS), if_pos hvS]
    · rw [if_neg (fun h => hvS (hiff.mp h)), if_neg hvS]

/-- **Unconditional `PTree` for `K_{2k+1} - e` (`k ≥ 2`, ALL odd `n ≥ 5`, ALL `Δ = n - 1`)!** -/
theorem pTree_of_complete_odd_minus_edge (k : ℕ) (hk : 2 ≤ k)
    {a b : Fin (2 * k + 1)} (hab : a ≠ b) :
    PTree (delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(a, b)}) := by
  classical
  let G := delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(a, b)}
  let E : Finset (Fin (2 * k + 1)) := (Finset.univ.erase a).erase b
  have hE_card : E.card = 2 * k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  intro y t ht
  by_cases hy : y = a ∨ y = b
  · -- Case 1: `y ∈ {a, b}`. WLOG `y = a` (by symmetry of `a, b`!).
    suffices h_ab : ∀ {a' b' : Fin (2 * k + 1)} (hab' : a' ≠ b'),
        ∀ (t' : Fin (2 * k + 1) → ℕ), (∀ v ≠ a', t' v ≤ 2) →
        ∃ L : List (PathPiece (delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(a', b')})),
          IsPathListDecomp (delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(a', b')}) L ∧
          (∑ v ∈ Finset.univ.erase a', Nat.dist (endCount L v) (t' v)) + 1 ≤ 2 * k + 1 ∧
          endCount L a' + ∑ v ∈ Finset.univ.erase a', Nat.dist (endCount L v) (t' v) ≤ 2 * k + 2 by
      rcases hy with hya | hyb
      · rw [hya] at ht ⊢; simpa [Fintype.card_fin] using h_ab hab t ht
      · rw [hyb] at ht ⊢
        have hsym : delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(b, a)} = G := by
          dsimp only [G]; rw [Sym2.eq_swap (a := b) (b := a)]
        have := h_ab hab.symm t ht
        rw [hsym] at this
        simpa [Fintype.card_fin] using this
    intro a' b' hab' t' ht'
    let E' : Finset (Fin (2 * k + 1)) := (Finset.univ.erase a').erase b'
    have hE'_card : E'.card = 2 * k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab'.symm, Finset.mem_univ b'⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a'), Finset.card_univ, Fintype.card_fin]
      omega
    have herase_split : Finset.univ.erase a' = insert b' E' := by
      ext v; simp only [E', Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases hvb : v = b'
      · subst hvb; simp [hab'.symm]
      · simp [hvb]
    have hb'_notE' : b' ∉ E' := by simp [E']
    let Z : Finset (Fin (2 * k + 1)) := E'.filter (fun v => t' v = 0)
    by_cases hZ : k ≤ Z.card
    · -- Subcase 1a: `k ≤ |Z|` → use **Profile (b)** with `B ⊆ Z` (`|B| = k`) getting `ec = 0`!
      obtain ⟨B, hBZ, hBcard⟩ := Finset.exists_subset_card_eq hZ
      have hBE : B ⊆ E' := hBZ.trans (Finset.filter_subset _ _)
      let S := E' \ B
      have hScard : S.card = k - 1 := by
        rw [Finset.card_sdiff_of_subset hBE, hE'_card, hBcard]; omega
      have haS : a' ∉ S := fun h => by
        have := (Finset.mem_sdiff.mp h).1; simp [E'] at this
      have hbS : b' ∉ S := fun h => by
        have := (Finset.mem_sdiff.mp h).1; simp [E'] at this
      obtain ⟨L, hL_dec, hLa, hLb, hLo⟩ :=
        complete_odd_minus_edge_profile_b k hk hab' S haS hbS hScard
      have hsum_E : ∑ v ∈ E', Nat.dist (endCount L v) (t' v) ≤ 2 * (k - 1) := by
        have hpart : E' = S ∪ B := (Finset.sdiff_union_of_subset hBE).symm
        have hdisj : Disjoint S B := Finset.sdiff_disjoint
        rw [hpart, Finset.sum_union hdisj]
        have hB0 : ∑ v ∈ B, Nat.dist (endCount L v) (t' v) = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          have hvE := hBE hv
          have hva : v ≠ a' := (Finset.mem_erase.mp (Finset.mem_erase.mp hvE).2).1
          have hvb : v ≠ b' := (Finset.mem_erase.mp hvE).1
          have hvnotS : v ∉ S := Finset.disjoint_right.mp hdisj hv
          have htv0 : t' v = 0 := (Finset.mem_filter.mp (hBZ hv)).2
          rw [hLo v hva hvb, if_neg hvnotS, htv0]; rfl
        have hSle : ∑ v ∈ S, Nat.dist (endCount L v) (t' v) ≤ 2 * (k - 1) := by
          calc ∑ v ∈ S, Nat.dist (endCount L v) (t' v)
              ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum fun v hv => by
                have hvE := (Finset.mem_sdiff.mp hv).1
                have hva : v ≠ a' := (Finset.mem_erase.mp (Finset.mem_erase.mp hvE).2).1
                have hvb : v ≠ b' := (Finset.mem_erase.mp hvE).1
                have htv := ht' v hva
                rw [hLo v hva hvb, if_pos hv]; unfold Nat.dist; omega
            _ = 2 * S.card := by simp [mul_comm]
            _ = 2 * (k - 1) := by rw [hScard]
        omega
      have hdist_b : Nat.dist (endCount L b') (t' b') ≤ 1 := by
        have htb := ht' b' hab'.symm
        rw [hLb]; unfold Nat.dist; omega
      have hsum : ∑ v ∈ Finset.univ.erase a', Nat.dist (endCount L v) (t' v) ≤ 2 * k - 1 := by
        rw [herase_split, Finset.sum_insert hb'_notE']; omega
      refine ⟨L, hL_dec, by omega, by rw [hLa]; omega⟩
    · -- Subcase 1b: `|Z| ≤ k - 1` → use **Profile (a)** (`ec(a') = 1, ec(b') = 1`),
      -- putting `S` (`|S| = k`) inside `E' \ Z` (all `t' ≥ 1`) and prioritizing `T₂ = {t' = 2}`!
      let T2 : Finset (Fin (2 * k + 1)) := E'.filter (fun v => t' v = 2)
      let P : Finset (Fin (2 * k + 1)) := E'.filter (fun v => 1 ≤ t' v)
      have hP_card : k ≤ P.card := by
        have hdisj : Disjoint Z P := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
        have hun : Z ∪ P = E' := by
          ext v; simp only [Z, P, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
          · intro hv; by_cases h0 : t' v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
        have hadd := Finset.card_union_of_disjoint hdisj
        rw [hun, hE'_card] at hadd; omega
      by_cases hT2 : k ≤ T2.card
      · obtain ⟨S, hST2, hScard⟩ := Finset.exists_subset_card_eq hT2
        have hSE : S ⊆ E' := hST2.trans (Finset.filter_subset _ _)
        have haS : a' ∉ S := fun h => by have := hSE h; simp [E'] at this
        have hbS : b' ∉ S := fun h => by have := hSE h; simp [E'] at this
        obtain ⟨L, hL_dec, hLa, hLb, hLo⟩ :=
          complete_odd_minus_edge_profile_a k hk hab' S haS hbS hScard
        have hsum_E : ∑ v ∈ E', Nat.dist (endCount L v) (t' v) ≤ 2 * (k - 1) := by
          have hpart : E' = S ∪ (E' \ S) := (Finset.union_sdiff_of_subset hSE).symm
          have hdisj : Disjoint S (E' \ S) := Finset.disjoint_sdiff
          rw [hpart, Finset.sum_union hdisj]
          have hS0 : ∑ v ∈ S, Nat.dist (endCount L v) (t' v) = 0 := by
            refine Finset.sum_eq_zero fun v hv => ?_
            have hvE := hSE hv
            have hva : v ≠ a' := (Finset.mem_erase.mp (Finset.mem_erase.mp hvE).2).1
            have hvb : v ≠ b' := (Finset.mem_erase.mp hvE).1
            have htv2 : t' v = 2 := (Finset.mem_filter.mp (hST2 hv)).2
            rw [hLo v hva hvb, if_pos hv, htv2]; rfl
          have hRle : ∑ v ∈ E' \ S, Nat.dist (endCount L v) (t' v) ≤ 2 * (k - 1) := by
            calc ∑ v ∈ E' \ S, Nat.dist (endCount L v) (t' v)
                ≤ ∑ _v ∈ E' \ S, 2 := Finset.sum_le_sum fun v hv => by
                  have hvE := (Finset.mem_sdiff.mp hv).1
                  have hva : v ≠ a' := (Finset.mem_erase.mp (Finset.mem_erase.mp hvE).2).1
                  have hvb : v ≠ b' := (Finset.mem_erase.mp hvE).1
                  have htv := ht' v hva
                  rw [hLo v hva hvb, if_neg (Finset.mem_sdiff.mp hv).2]; unfold Nat.dist; omega
              _ = 2 * (E' \ S).card := by simp [mul_comm]
              _ = 2 * (k - 1) := by rw [Finset.card_sdiff_of_subset hSE, hE'_card, hScard]; omega
          omega
        have hdist_b : Nat.dist (endCount L b') (t' b') ≤ 1 := by
          have htb := ht' b' hab'.symm; rw [hLb]; unfold Nat.dist; omega
        have hsum : ∑ v ∈ Finset.univ.erase a', Nat.dist (endCount L v) (t' v) ≤ 2 * k - 1 := by
          rw [herase_split, Finset.sum_insert hb'_notE']; omega
        refine ⟨L, hL_dec, by omega, by rw [hLa]; omega⟩
      · -- `T2.card < k ≤ P.card`: pick `S` with `T2 ⊆ S ⊆ P` and `S.card = k`!
        have hT2P : T2 ⊆ P := fun v hv => by
          have h := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨h.1, by omega⟩
        obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq
          (show k - T2.card ≤ (P \ T2).card by rw [Finset.card_sdiff_of_subset hT2P]; omega)
        let S := T2 ∪ D
        have hdisj : Disjoint T2 D := Finset.disjoint_sdiff.mono_right hDsub
        have hScard : S.card = k := by
          rw [Finset.card_union_of_disjoint hdisj, hDcard]; omega
        have hSP : S ⊆ P := Finset.union_subset hT2P (hDsub.trans Finset.sdiff_subset)
        have hSE : S ⊆ E' := hSP.trans (Finset.filter_subset _ _)
        have haS : a' ∉ S := fun h => by have := hSE h; simp [E'] at this
        have hbS : b' ∉ S := fun h => by have := hSE h; simp [E'] at this
        obtain ⟨L, hL_dec, hLa, hLb, hLo⟩ :=
          complete_odd_minus_edge_profile_a k hk hab' S haS hbS hScard
        -- Every `v ∈ E'` has `Nat.dist (endCount L v) (t' v) ≤ 1`!
        have hsum_E : ∑ v ∈ E', Nat.dist (endCount L v) (t' v) ≤ 2 * k - 1 := by
          calc ∑ v ∈ E', Nat.dist (endCount L v) (t' v)
              ≤ ∑ _v ∈ E', 1 := Finset.sum_le_sum fun v hv => by
                have hva : v ≠ a' := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
                have hvb : v ≠ b' := (Finset.mem_erase.mp hv).1
                have htv := ht' v hva
                rw [hLo v hva hvb]
                by_cases hvS : v ∈ S
                · have hge1 : 1 ≤ t' v := (Finset.mem_filter.mp (hSP hvS)).2
                  rw [if_pos hvS]; unfold Nat.dist; omega
                · have hne2 : t' v ≠ 2 := fun h2 =>
                    hvS (Finset.mem_union_left D (Finset.mem_filter.mpr ⟨hv, h2⟩))
                  rw [if_neg hvS]; unfold Nat.dist; omega
            _ = E'.card := by simp
            _ = 2 * k - 1 := hE'_card
        have hdist_b : Nat.dist (endCount L b') (t' b') ≤ 1 := by
          have htb := ht' b' hab'.symm; rw [hLb]; unfold Nat.dist; omega
        have hsum : ∑ v ∈ Finset.univ.erase a', Nat.dist (endCount L v) (t' v) ≤ 2 * k := by
          rw [herase_split, Finset.sum_insert hb'_notE']; omega
        refine ⟨L, hL_dec, by omega, by rw [hLa]; omega⟩
  · -- Case 2: `y ∉ {a, b}` (so `y ∈ E`)!
    push Not at hy
    have hya : y ≠ a := hy.1
    have hyb : y ≠ b := hy.2
    have hyE : y ∈ E := by simp [E, hya, hyb]
    let Ey := E.erase y
    have hEy_card : Ey.card = 2 * k - 2 := by
      rw [Finset.card_erase_of_mem hyE, hE_card]; omega
    obtain ⟨H₁, hH₁sub, hH₁card⟩ := Finset.exists_subset_card_eq (show k - 1 ≤ Ey.card by omega)
    let H₂ := Ey \ H₁
    have hH₂card : H₂.card = k - 1 := by rw [Finset.card_sdiff_of_subset hH₁sub, hEy_card, hH₁card]; omega
    let S₁ := insert y H₁
    let S₂ := insert y H₂
    have hy_notH₁ : y ∉ H₁ := fun h => (Finset.mem_erase.mp (hH₁sub h)).1 rfl
    have hy_notH₂ : y ∉ H₂ := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
    have hS₁_card : S₁.card = k := by rw [Finset.card_insert_of_notMem hy_notH₁, hH₁card]; omega
    have hS₂_card : S₂.card = k := by rw [Finset.card_insert_of_notMem hy_notH₂, hH₂card]; omega
    have haS₁ : a ∉ S₁ := fun h => by
      rcases Finset.mem_insert.mp h with rfl | h1
      · exact hya rfl
      · have := hH₁sub h1; simp [Ey, E] at this
    have hbS₁ : b ∉ S₁ := fun h => by
      rcases Finset.mem_insert.mp h with rfl | h1
      · exact hyb rfl
      · have := hH₁sub h1; simp [Ey, E] at this
    have haS₂ : a ∉ S₂ := fun h => by
      rcases Finset.mem_insert.mp h with rfl | h2
      · exact hya rfl
      · have := (Finset.mem_sdiff.mp h2).1; simp [Ey, E] at this
    have hbS₂ : b ∉ S₂ := fun h => by
      rcases Finset.mem_insert.mp h with rfl | h2
      · exact hyb rfl
      · have := (Finset.mem_sdiff.mp h2).1; simp [Ey, E] at this
    obtain ⟨L₁, hL₁_dec, hL₁a, hL₁b, hL₁o⟩ :=
      complete_odd_minus_edge_profile_a k hk hab S₁ haS₁ hbS₁ hS₁_card
    obtain ⟨L₂, hL₂_dec, hL₂a, hL₂b, hL₂o⟩ :=
      complete_odd_minus_edge_profile_a k hk hab S₂ haS₂ hbS₂ hS₂_card
    -- For EVERY `v ≠ y`, `endCount L₁ v + endCount L₂ v = 2`!
    have hcomp_v : ∀ v : Fin (2 * k + 1), v ≠ y → endCount L₁ v + endCount L₂ v = 2 := by
      intro v hvy
      by_cases hva : v = a
      · subst hva; rw [hL₁a, hL₂a]
      · by_cases hvb : v = b
        · subst hvb; rw [hL₁b, hL₂b]
        · rw [hL₁o v hva hvb, hL₂o v hva hvb]
          have hvEy : v ∈ Ey := by simp [Ey, E, hvy, hva, hvb]
          by_cases hvH₁ : v ∈ H₁
          · have h1 : v ∈ S₁ := Finset.mem_insert_of_mem hvH₁
            have h2 : v ∉ S₂ := fun h => by
              rcases Finset.mem_insert.mp h with rfl | hm
              · exact hvy rfl
              · exact (Finset.mem_sdiff.mp hm).2 hvH₁
            rw [if_pos h1, if_neg h2]
          · have h1 : v ∉ S₁ := fun h => by
              rcases Finset.mem_insert.mp h with rfl | hm
              · exact hvy rfl
              · exact hvH₁ hm
            have h2 : v ∈ S₂ := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hvEy, hvH₁⟩)
            rw [if_neg h1, if_pos h2]
    have hsum_add :
        (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L₁ v) (t v)) +
        (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L₂ v) (t v)) ≤ 4 * k := by
      rw [← Finset.sum_add_distrib]
      calc ∑ v ∈ Finset.univ.erase y,
            (Nat.dist (endCount L₁ v) (t v) + Nat.dist (endCount L₂ v) (t v))
          ≤ ∑ _v ∈ Finset.univ.erase y, 2 := Finset.sum_le_sum fun v hv => by
            have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
            have htv := ht v hvy
            have hc := hcomp_v v hvy
            unfold Nat.dist; omega
        _ = 2 * (Finset.univ.erase y).card := by simp [mul_comm]
        _ = 4 * k := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin]
            omega
    have hy1 : endCount L₁ y = 2 := by rw [hL₁o y hya hyb, if_pos (Finset.mem_insert_self y H₁)]
    have hy2 : endCount L₂ y = 2 := by rw [hL₂o y hya hyb, if_pos (Finset.mem_insert_self y H₂)]
    by_cases h1 : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L₁ v) (t v) ≤ 2 * k
    · exact ⟨L₁, hL₁_dec, by rw [Fintype.card_fin]; omega, by rw [Fintype.card_fin, hy1]; omega⟩
    · exact ⟨L₂, hL₂_dec, by rw [Fintype.card_fin]; omega, by rw [Fintype.card_fin, hy2]; omega⟩

/-- **Infinite ALL-`Δ` Dense `PTree` Theorem #1 (`pTree_of_complete_minus_edge`):**
For EVERY finite type `V` with `|V| ≥ 4` (BOTH even and odd!) and ANY `a ≠ b : V`,
`K_n - s(a, b)` satisfies **FULL `PTree`**! -/
theorem pTree_of_complete_minus_edge {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 4 ≤ Fintype.card V) {a b : V} (hab : a ≠ b) :
    PTree (delEdges (⊤ : SimpleGraph V) {s(a, b)}) := by
  classical
  let G := delEdges (⊤ : SimpleGraph V) {s(a, b)}
  rcases Nat.even_or_odd (Fintype.card V) with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Even `|V| = 2 * k`: `{a, b}` are the ONLY TWO even-degree vertices!
    have hdeg_top : ∀ v : V, (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
      intro v; rw [← card_neighborFinset_eq_degree]
      have : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by ext u; simp [ne_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hdeg_G : ∀ v : V, G.degree v = if v = a ∨ v = b then Fintype.card V - 2 else Fintype.card V - 1 := by
      intro v; rw [← card_neighborFinset_eq_degree]
      by_cases hva : v = a
      · subst hva; rw [if_pos (Or.inl rfl)]
        have heq : G.neighborFinset v = (Finset.univ.erase v).erase b := by
          ext u; simp only [mem_neighborFinset, G, delEdges_adj_iff, top_adj, Set.mem_singleton_iff,
            Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨hvu, hne⟩
            refine ⟨fun h => hne (by subst h; rfl), fun h => hvu h.symm⟩
          · rintro ⟨hub, huv⟩
            refine ⟨fun h => huv h.symm, fun h => ?_⟩
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hub h2
            · exact hab h1
        rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
      · by_cases hvb : v = b
        · subst hvb; rw [if_pos (Or.inr rfl)]
          have heq : G.neighborFinset v = (Finset.univ.erase v).erase a := by
            ext u; simp only [mem_neighborFinset, G, delEdges_adj_iff, top_adj, Set.mem_singleton_iff,
              Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · rintro ⟨hvu, hne⟩
              refine ⟨fun h => hne (by subst h; exact Sym2.eq_swap), fun h => hvu h.symm⟩
            · rintro ⟨hua, huv⟩
              refine ⟨fun h => huv h.symm, fun h => ?_⟩
              rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hab h1.symm
              · exact hua h2
          rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
        · rw [if_neg (by tauto)]
          have heq : G.neighborFinset v = Finset.univ.erase v := by
            ext u; simp only [mem_neighborFinset, G, delEdges_adj_iff, top_adj, Set.mem_singleton_iff,
              Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · rintro ⟨hvu, _⟩; exact hvu.symm
            · intro huv
              refine ⟨huv.symm, fun h => ?_⟩
              rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hva h1
              · exact hvb h1
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have h2ev : Even (G.degree a) ∧ Even (G.degree b) ∧
        ∀ v : V, v ≠ a → v ≠ b → Odd (G.degree v) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hdeg_G a, if_pos (Or.inl rfl)]; exact ⟨k - 1, by omega⟩
      · rw [hdeg_G b, if_pos (Or.inr rfl)]; exact ⟨k - 1, by omega⟩
      · intro v hva hvb; rw [hdeg_G v, if_neg (by tauto)]; exact ⟨k - 1, by omega⟩
    have hconn : G.Connected := by
      have hcard_ge : 4 ≤ Fintype.card V := hcard
      -- Pick a third vertex `c ∉ {a, b}` adjacent to EVERY other vertex!
      have hex : ∃ c : V, c ≠ a ∧ c ≠ b := by
        have hlt : ({a, b} : Finset V).card < (Finset.univ : Finset V).card := by
          rw [Finset.card_pair hab, Finset.card_univ]; omega
        obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact ⟨c, hc.1, hc.2⟩
      obtain ⟨c, hca, hcb⟩ := hex
      have hc_adj : ∀ v : V, v ≠ c → G.Adj c v := by
        intro v hvc
        simp only [G, delEdges_adj_iff, top_adj, Set.mem_singleton_iff]
        refine ⟨hvc.symm, fun h => ?_⟩
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hca h1
        · exact hcb h1
      have : Nonempty V := ⟨c⟩
      refine SimpleGraph.Connected.mk (fun u v => ?_)
      by_cases huc : u = c
      · subst huc
        by_cases hvc : v = u
        · subst hvc; exact Reachable.refl _
        · exact (hc_adj v hvc).reachable
      · by_cases hvc : v = c
        · subst hvc; exact (hc_adj u huc).symm.reachable
        · exact (hc_adj u huc).symm.reachable.trans (hc_adj v hvc).reachable
    exact pTree_of_two_even G hconn hab h2ev.1 h2ev.2.1 h2ev.2.2
  · -- Odd `|V| = 2 * k + 1` (`k ≥ 2`): transport `pTree_of_complete_odd_minus_edge`!
    have hk2 : 2 ≤ k := by omega
    let eqv : V ≃ Fin (2 * k + 1) := Fintype.equivFinOfCardEq hk
    let iso : G ≃g delEdges (⊤ : SimpleGraph (Fin (2 * k + 1))) {s(eqv a, eqv b)} :=
      { toEquiv := eqv
        map_rel_iff' := by
          intro x y
          simp only [G, delEdges_adj_iff, top_adj, Set.mem_singleton_iff, ne_eq,
            EmbeddingLike.apply_eq_iff_eq]
          constructor
          · rintro ⟨hxy, hne⟩
            refine ⟨hxy, fun heq => hne (congrArg (Sym2.map eqv) heq)⟩
          · rintro ⟨hxy, hne⟩
            refine ⟨hxy, fun heq => hne (sym2_map_injective eqv.injective heq)⟩ }
    exact pTree_of_iso iso (pTree_of_complete_odd_minus_edge k hk2 (eqv.injective.ne hab))

/-! ## 2. Infinite ALL-`Δ` Dense Family #2: Cocktail Party Graphs `K_{2k} - k K_2` (`k ≥ 2`) -/

/-- The `(2k - 2)`-regular Cocktail Party graph `CP(k) = K_{2k} - k K_2` on `Fin (2 * k)`:
vertices `u, v` are adjacent iff `u.val % k ≠ v.val % k` (missing matching `{i, i + k}`). -/
def cocktailParty (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj u v := u.val % k ≠ v.val % k
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance cocktailParty_decidableRel (k : ℕ) : DecidableRel (cocktailParty k).Adj :=
  fun u v => inferInstanceAs (Decidable (u.val % k ≠ v.val % k))

/-- `cocktailParty k` is vertex-transitive for every `k ≥ 1`. -/
theorem cocktailParty_trans (k : ℕ) (hk : 1 ≤ k) :
    ∀ u v : Fin (2 * k), ∃ σ : cocktailParty k ≃g cocktailParty k, σ u = v := by
  intro u v
  let d : ℕ := (v.val + 2 * k - u.val) % (2 * k)
  let f : Fin (2 * k) → Fin (2 * k) := fun x => ⟨(x.val + d) % (2 * k), Nat.mod_lt _ (by omega)⟩
  let g : Fin (2 * k) → Fin (2 * k) := fun x => ⟨(x.val + 2 * k - d) % (2 * k), Nat.mod_lt _ (by omega)⟩
  have hd_lt : d < 2 * k := Nat.mod_lt _ (by omega)
  have hfg : Function.LeftInverse g f := by
    intro x; apply Fin.ext; dsimp only [f, g]
    have h1 : (x.val + d) % (2 * k) + 2 * k - d =
        ((x.val + d) % (2 * k) + (2 * k - d)) := by omega
    rw [h1, Nat.mod_add_mod]
    have h2 : x.val + d + (2 * k - d) = x.val + 2 * k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  have hgf : Function.RightInverse g f := by
    intro x; apply Fin.ext; dsimp only [f, g]
    rw [Nat.mod_add_mod]
    have h2 : x.val + 2 * k - d + d = x.val + 2 * k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  have hmod_k : ∀ x : Fin (2 * k), (f x).val % k = (x.val + d) % k := by
    intro x; dsimp only [f]
    exact Nat.mod_mod_of_dvd (x.val + d) ⟨2, by ring⟩
  refine ⟨⟨⟨f, g, hfg, hgf⟩, ?_⟩, ?_⟩
  · intro x y
    change (f x).val % k ≠ (f y).val % k ↔ x.val % k ≠ y.val % k
    rw [hmod_k x, hmod_k y]
    constructor <;> intro h heq <;> apply h
    · rw [← Nat.mod_add_mod, heq, Nat.mod_add_mod]
    · have h1 : (x.val + d + (2 * k - d)) % k = (y.val + d + (2 * k - d)) % k := by
        rw [← Nat.mod_add_mod (x.val + d), heq, Nat.mod_add_mod]
      have hx : x.val + d + (2 * k - d) = x.val + 2 * k := by omega
      have hy : y.val + d + (2 * k - d) = y.val + 2 * k := by omega
      rw [hx, hy, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h1
      exact h1
  · apply Fin.ext
    change (u.val + (v.val + 2 * k - u.val) % (2 * k)) % (2 * k) = v.val
    rw [Nat.add_mod_mod]
    have h2 : u.val + (v.val + 2 * k - u.val) = v.val + 2 * k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]

/-- Explicit `(m + 1)`-path decomposition of `cocktailParty (m + 1)` (`m ≥ 2`) with `endCount ≤ 2`,
built directly from `waleckiSeq m` + two poles `m` and `2m + 1`! -/
private theorem cocktailParty_decomp_ge3 (m : ℕ) (hm : 2 ≤ m) :
    ∃ L : List (PathPiece (cocktailParty (m + 1))),
      IsPathListDecomp (cocktailParty (m + 1)) L ∧
      L.length = m + 1 ∧
      ∀ v : Fin (2 * (m + 1)), endCount L v ≤ 2 := by
  classical
  have hm0 : 0 < m := by omega
  let k := m + 1
  -- Embed `Fin (2 * m)` into `Fin (2 * k)` preserving mod-m -> mod-(m+1) non-opposite pairs:
  -- `emb a = if a.val < m then a.val else a.val + 1` (misses `m` and `2m + 1`!).
  let inf0 : Fin (2 * k) := ⟨m, by omega⟩
  let inf1 : Fin (2 * k) := ⟨2 * m + 1, by omega⟩
  let emb : Fin (2 * m) → Fin (2 * k) := fun a =>
    ⟨if a.val < m then a.val else a.val + 1, by split_ifs <;> omega⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h
    have hv := congrArg Fin.val h; dsimp only [emb] at hv
    apply Fin.ext; split_ifs at hv <;> omega
  have hemb_ne0 : ∀ a : Fin (2 * m), emb a ≠ inf0 := fun a h => by
    have hv := congrArg Fin.val h; dsimp only [emb, inf0] at hv; split_ifs at hv <;> omega
  have hemb_ne1 : ∀ a : Fin (2 * m), emb a ≠ inf1 := fun a h => by
    have hv := congrArg Fin.val h; dsimp only [emb, inf1] at hv; split_ifs at hv <;> omega
  have hinf_ne : inf0 ≠ inf1 := fun h => by
    have hv := congrArg Fin.val h; dsimp only [inf0, inf1] at hv; omega
  have hemb_mod : ∀ a : Fin (2 * m), (emb a).val % k = a.val % m := by
    intro a; dsimp only [emb, k]
    by_cases h : a.val < m
    · rw [if_pos h, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h]
    · rw [if_neg h]
      have h1 : (a.val + 1) % (m + 1) = a.val - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : a.val % m = a.val - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]
  have hinf0_mod : inf0.val % k = m := by dsimp only [inf0, k]; exact Nat.mod_eq_of_lt (by omega)
  have hinf1_mod : inf1.val % k = m := by
    dsimp only [inf1, k]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hadj_emb_inf0 : ∀ a : Fin (2 * m), (cocktailParty k).Adj (emb a) inf0 := by
    intro a; change (emb a).val % k ≠ inf0.val % k
    rw [hemb_mod a, hinf0_mod]; have := Nat.mod_lt a.val hm0; omega
  have hadj_emb_inf1 : ∀ a : Fin (2 * m), (cocktailParty k).Adj (emb a) inf1 := by
    intro a; change (emb a).val % k ≠ inf1.val % k
    rw [hemb_mod a, hinf1_mod]; have := Nat.mod_lt a.val hm0; omega
  have hadj_emb_emb : ∀ a b : Fin (2 * m),
      (cocktailParty k).Adj (emb a) (emb b) ↔ a.val % m ≠ b.val % m := by
    intro a b; change (emb a).val % k ≠ (emb b).val % k ↔ _
    rw [hemb_mod a, hemb_mod b]
  -- Key property of `waleckiSeq m hm0 j`: step `i < 2 * m - 1` has `w(j, i) % m = w(j, i+1) % m`
  -- IFF `i = m - 1`!!
  have hmod_2m : ∀ x : ℕ, x < 4 * m → x % (2 * m) = if x < 2 * m then x else x - 2 * m := by
    intro x hx; split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hw_step_mod : ∀ (j : Fin m) (i : ℕ), i < 2 * m - 1 →
      ((waleckiSeq m hm0 j i).val % m = (waleckiSeq m hm0 j (i + 1)).val % m ↔ i = m - 1) := by
    intro j i hi
    have hj : j.val < m := j.isLt
    have hw_mod : ∀ t : ℕ, t < 2 * m →
        (waleckiSeq m hm0 j t).val % m =
          if t % 2 = 0 then (j.val + m - (t / 2) % m) % m else (j.val + t / 2 + 1) % m := by
      intro t ht
      unfold waleckiSeq
      by_cases hp : t % 2 = 0
      · simp only [hp, ↓reduceIte]
        rw [Nat.mod_mod_of_dvd _ ⟨2, by ring⟩]
        have hlt1 : t / 2 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt hlt1]
        have hlt2 : t / 2 < m := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        have heq : j.val + 2 * m - t / 2 = (j.val + m - t / 2) + m := by omega
        rw [heq, Nat.add_mod_right]
      · simp only [hp, ↓reduceIte]
        rw [Nat.mod_mod_of_dvd _ ⟨2, by ring⟩]
    rw [hw_mod i (by omega), hw_mod (i + 1) (by omega)]
    by_cases hp : i % 2 = 0
    · have hp1 : (i + 1) % 2 ≠ 0 := by omega
      simp only [hp, hp1, ↓reduceIte]
      have hd1 : (i + 1) / 2 = i / 2 := by omega
      have hrm : i / 2 % m = i / 2 := Nat.mod_eq_of_lt (by omega)
      rw [hd1, hrm]
      have h1 : (j.val + m - i / 2) % m =
          if j.val + m - i / 2 < m then j.val + m - i / 2 else j.val + m - i / 2 - m := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2 : (j.val + i / 2 + 1) % m =
          if j.val + i / 2 + 1 < m then j.val + i / 2 + 1 else j.val + i / 2 + 1 - m := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]; split_ifs <;> omega
    · have hp1 : (i + 1) % 2 = 0 := by omega
      simp only [hp, hp1, ↓reduceIte]
      have hd1 : (i + 1) / 2 = i / 2 + 1 := by omega
      have hrm : (i / 2 + 1) % m = i / 2 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hd1, hrm]
      have h1 : (j.val + i / 2 + 1) % m =
          if j.val + i / 2 + 1 < m then j.val + i / 2 + 1 else j.val + i / 2 + 1 - m := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2 : (j.val + m - (i / 2 + 1)) % m =
          if j.val + m - (i / 2 + 1) < m then j.val + m - (i / 2 + 1)
          else j.val + m - (i / 2 + 1) - m := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]; split_ifs <;> omega
  -- Explicit values of `waleckiSeq m hm0 j` at `0`, `1`, `2*m - 1`, `m - 1`, `m`!
  have hw0 : ∀ j : Fin m, (waleckiSeq m hm0 j 0).val = j.val := by
    intro j; unfold waleckiSeq; simp [Nat.mod_eq_of_lt (by omega : j.val < 2 * m)]
  have hw1 : ∀ j : Fin m, (waleckiSeq m hm0 j 1).val = j.val + 1 := by
    intro j; unfold waleckiSeq; simp [Nat.mod_eq_of_lt (by omega : j.val + 1 < 2 * m)]
  have hwlast : ∀ j : Fin m, (waleckiSeq m hm0 j (2 * m - 1)).val = j.val + m := by
    intro j; unfold waleckiSeq
    have hp : (2 * m - 1) % 2 ≠ 0 := by omega
    have hd : (2 * m - 1) / 2 = m - 1 := by omega
    simp only [hp, ↓reduceIte, hd]
    rw [show j.val + (m - 1) + 1 = j.val + m by omega, Nat.mod_eq_of_lt (by omega)]
  -- Also characterize `w(j, m - 1)` and `w(j, m)` — their values modulo `m` equal `(j.val + m/2) % m`
  -- and they are distinct (`w(j, m-1) ≠ w(j, m)`)!
  have hw_mid_shift : ∀ j : Fin m,
      ((waleckiSeq m hm0 j (m - 1)).val + (waleckiSeq m hm0 j m).val) % (2 * m) / 2 = j.val := by
    intro j
    have h := waleckiSeq_adj_sum m hm0 j (by omega : m - 1 < 2 * m - 1)
    rwa [show m - 1 + 1 = m by omega] at h
  have hw_mid_same_mod : ∀ j : Fin m,
      (waleckiSeq m hm0 j (m - 1)).val % m = (waleckiSeq m hm0 j m).val % m := by
    intro j
    have h := (hw_step_mod j (m - 1) (by omega)).mpr rfl
    rwa [show m - 1 + 1 = m by omega] at h
  have hw_mid_ne : ∀ j : Fin m, waleckiSeq m hm0 j (m - 1) ≠ waleckiSeq m hm0 j m :=
    fun j h => by have := waleckiSeq_inj m hm0 j (m - 1) m (by omega) (by omega) h; omega
  -- Helper: given ANY `a : Fin (2 * m)`, there is a UNIQUE `j : Fin m` such that
  -- `a = w(j, m - 1) ∨ a = w(j, m)`!
  have hw_mid_uniq : ∀ (j₁ j₂ : Fin m) (a : Fin (2 * m)),
      (a = waleckiSeq m hm0 j₁ (m - 1) ∨ a = waleckiSeq m hm0 j₁ m) →
      (a = waleckiSeq m hm0 j₂ (m - 1) ∨ a = waleckiSeq m hm0 j₂ m) → j₁ = j₂ := by
    intro j₁ j₂ a h1 h2
    -- Notice: the partner `b` of `a` with `b.val % m = a.val % m` and `b ≠ a` is UNIQUE!
    have hpartner : ∀ (j : Fin m),
        (a = waleckiSeq m hm0 j (m - 1) ∨ a = waleckiSeq m hm0 j m) →
        s(waleckiSeq m hm0 j (m - 1), waleckiSeq m hm0 j m) =
          s(a, ⟨(a.val + m) % (2 * m), Nat.mod_lt _ (by omega)⟩) := by
      intro j hj
      have hne := hw_mid_ne j
      have hsm := hw_mid_same_mod j
      have hpair_eq : ∀ x y : Fin (2 * m), x ≠ y → x.val % m = y.val % m →
          y = ⟨(x.val + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
        intro x y hxy hmod
        apply Fin.ext
        have hx : x.val < 2 * m := x.isLt
        have hy : y.val < 2 * m := y.isLt
        have hne' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
        have hxm : x.val % m = if x.val < m then x.val else x.val - m := by
          split_ifs with hlt; exact Nat.mod_eq_of_lt hlt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hym : y.val % m = if y.val < m then y.val else y.val - m := by
          split_ifs with hlt; exact Nat.mod_eq_of_lt hlt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hxm, hym] at hmod
        dsimp only
        rw [hmod_2m _ (by omega)]
        split_ifs at hmod ⊢ <;> omega
      rcases hj with rfl | rfl
      · rw [hpair_eq _ _ hne hsm]
      · rw [Sym2.eq_swap, hpair_eq _ _ hne.symm hsm.symm]
    have heq := (hpartner j₁ h1).trans (hpartner j₂ h2).symm
    have hsum_eq : (waleckiSeq m hm0 j₁ (m - 1)).val + (waleckiSeq m hm0 j₁ m).val =
        (waleckiSeq m hm0 j₂ (m - 1)).val + (waleckiSeq m hm0 j₂ m).val := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]
      · rw [ha, hb, Nat.add_comm]
    exact Fin.ext (by rw [← hw_mid_shift j₁, hsum_eq, hw_mid_shift j₂])
  have hw_mid_cover : ∀ a : Fin (2 * m),
      ∃ j : Fin m, a = waleckiSeq m hm0 j (m - 1) ∨ a = waleckiSeq m hm0 j m := by
    intro a
    let b : Fin (2 * m) := ⟨(a.val + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
    have hab : a ≠ b := by
      intro h; have hv := congrArg Fin.val h; dsimp only [b] at hv
      rw [hmod_2m _ (by omega)] at hv; split_ifs at hv <;> omega
    have hmod_ab : a.val % m = b.val % m := by
      dsimp only [b]; rw [Nat.mod_mod_of_dvd _ ⟨2, by ring⟩, Nat.add_mod_right]
    obtain ⟨i, hi, heq⟩ := waleckiSeq_cover m hm0 a b hab
    let j : Fin m := ⟨((a.val + b.val) % (2 * m)) / 2,
      Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))⟩
    have hi_eq : i = m - 1 := by
      rw [← hw_step_mod j i hi]
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hmod_ab
      · rw [← h1, ← h2]; exact hmod_ab.symm
    subst hi_eq
    rw [show m - 1 + 1 = m by omega] at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨j, Or.inl h1⟩
    · exact ⟨j, Or.inr h1⟩
  -- Define the sequence `cpSeq j` of length `2 * m + 1 = 2 * k - 1` (`2k` vertices):
  --   `t < m - 1`:         `emb (w(j, t + 1))`      [t = 0 .. m - 2 -> w(j, 1) .. w(j, m - 1)]
  --   `t = m - 1`:         `inf0`
  --   `m ≤ t < 2 * m`:     `emb (w(j, t))`          [t = m .. 2m - 1 -> w(j, m) .. w(j, 2m - 1)]
  --   `t = 2 * m`:         `inf1`
  --   `t = 2 * m + 1`:     `emb (w(j, 0))`
  let cpSeq : Fin m → ℕ → Fin (2 * k) := fun j t =>
    if t < m - 1 then emb (waleckiSeq m hm0 j (t + 1))
    else if t = m - 1 then inf0
    else if t < 2 * m then emb (waleckiSeq m hm0 j t)
    else if t = 2 * m then inf1
    else emb (waleckiSeq m hm0 j 0)
  have hcp_inj : ∀ (j : Fin m) (t₁ t₂ : ℕ), t₁ ≤ 2 * m + 1 → t₂ ≤ 2 * m + 1 →
      cpSeq j t₁ = cpSeq j t₂ → t₁ = t₂ := by
    intro j t₁ t₂ h1 h2 heq
    dsimp only [cpSeq] at heq
    split_ifs at heq with a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 e1 e2 e3 e4
    all_goals try (exact absurd heq (hemb_ne0 _))
    all_goals try (exact absurd heq (hemb_ne1 _))
    all_goals try (exact absurd heq.symm (hemb_ne0 _))
    all_goals try (exact absurd heq.symm (hemb_ne1 _))
    all_goals try (exact absurd heq hinf_ne)
    all_goals try (exact absurd heq.symm hinf_ne)
    all_goals try omega
    all_goals
      have hinj := waleckiSeq_inj m hm0 j _ _ (by omega) (by omega) (hemb_inj heq)
      omega
  have hcp_step : ∀ (j : Fin m) (t : ℕ), t < 2 * m + 1 →
      (t < m - 2 ∧
        s(cpSeq j t, cpSeq j (t + 1)) =
          s(emb (waleckiSeq m hm0 j (t + 1)), emb (waleckiSeq m hm0 j (t + 2)))) ∨
      (t = m - 2 ∧
        s(cpSeq j t, cpSeq j (t + 1)) = s(emb (waleckiSeq m hm0 j (m - 1)), inf0)) ∨
      (t = m - 1 ∧
        s(cpSeq j t, cpSeq j (t + 1)) = s(inf0, emb (waleckiSeq m hm0 j m))) ∨
      (m ≤ t ∧ t < 2 * m - 1 ∧
        s(cpSeq j t, cpSeq j (t + 1)) =
          s(emb (waleckiSeq m hm0 j t), emb (waleckiSeq m hm0 j (t + 1)))) ∨
      (t = 2 * m - 1 ∧
        s(cpSeq j t, cpSeq j (t + 1)) = s(emb (waleckiSeq m hm0 j (2 * m - 1)), inf1)) ∨
      (t = 2 * m ∧
        s(cpSeq j t, cpSeq j (t + 1)) = s(inf1, emb (waleckiSeq m hm0 j 0))) := by
    intro j t ht
    by_cases h1 : t < m - 2
    · left; refine ⟨h1, ?_⟩; dsimp only [cpSeq]
      have ha : t < m - 1 := by omega
      have hb : t + 1 < m - 1 := by omega
      simp only [ha, hb, ↓reduceIte]
    · by_cases h2 : t = m - 2
      · right; left; refine ⟨h2, ?_⟩; subst h2; dsimp only [cpSeq]
        have ha : m - 2 < m - 1 := by omega
        have hb : m - 2 + 1 = m - 1 := by omega
        simp only [ha, hb, lt_irrefl, ↓reduceIte]
      · by_cases h3 : t = m - 1
        · right; right; left; refine ⟨h3, ?_⟩; subst h3; dsimp only [cpSeq]
          have ha : ¬ (m - 1 < m - 1) := by omega
          have hb : m - 1 + 1 = m := by omega
          have hc : ¬ (m < m - 1) := by omega
          have hd : ¬ (m = m - 1) := by omega
          have he : m < 2 * m := by omega
          simp only [ha, hb, hc, hd, he, ↓reduceIte]
        · by_cases h4 : t < 2 * m - 1
          · right; right; right; left; refine ⟨by omega, h4, ?_⟩; dsimp only [cpSeq]
            have ha : ¬ (t < m - 1) := by omega
            have hb : ¬ (t = m - 1) := by omega
            have hc : t < 2 * m := by omega
            have hd : ¬ (t + 1 < m - 1) := by omega
            have he : ¬ (t + 1 = m - 1) := by omega
            have hf : t + 1 < 2 * m := by omega
            simp only [ha, hb, hc, hd, he, hf, ↓reduceIte]
          · by_cases h5 : t = 2 * m - 1
            · right; right; right; right; left; refine ⟨h5, ?_⟩; subst h5; dsimp only [cpSeq]
              have ha : ¬ (2 * m - 1 < m - 1) := by omega
              have hb : ¬ (2 * m - 1 = m - 1) := by omega
              have hc : 2 * m - 1 < 2 * m := by omega
              have hd : 2 * m - 1 + 1 = 2 * m := by omega
              have he : ¬ (2 * m < m - 1) := by omega
              have hf : ¬ (2 * m = m - 1) := by omega
              have hg : ¬ (2 * m < 2 * m) := by omega
              simp only [ha, hb, hc, hd, he, hf, hg, ↓reduceIte]
            · right; right; right; right; right
              have h6 : t = 2 * m := by omega
              refine ⟨h6, ?_⟩; subst h6; dsimp only [cpSeq]
              have ha : ¬ (2 * m < m - 1) := by omega
              have hb : ¬ (2 * m = m - 1) := by omega
              have hc : ¬ (2 * m < 2 * m) := by omega
              have hd : ¬ (2 * m + 1 < m - 1) := by omega
              have he : ¬ (2 * m + 1 = m - 1) := by omega
              have hf : ¬ (2 * m + 1 < 2 * m) := by omega
              have hg : ¬ (2 * m + 1 = 2 * m) := by omega
              simp only [ha, hb, hc, hd, he, hf, hg, ↓reduceIte]
  have hcp_adj : ∀ (j : Fin m) (t : ℕ), t < 2 * m + 1 →
      (cocktailParty k).Adj (cpSeq j t) (cpSeq j (t + 1)) := by
    intro j t ht
    have hadj_sym2 : ∀ {x y x' y' : Fin (2 * k)}, s(x, y) = s(x', y') →
        (cocktailParty k).Adj x' y' → (cocktailParty k).Adj x y := by
      intro x y x' y' heq h
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact h.symm
    rcases hcp_step j t ht with ⟨h1, hst⟩ | ⟨_, hst⟩ | ⟨_, hst⟩ | ⟨h4a, h4b, hst⟩ | ⟨_, hst⟩ | ⟨_, hst⟩
    · exact hadj_sym2 hst ((hadj_emb_emb _ _).mpr (fun heq => by
        have := (hw_step_mod j (t + 1) (by omega)).mp heq; omega))
    · exact hadj_sym2 hst (hadj_emb_inf0 _)
    · exact hadj_sym2 hst (hadj_emb_inf0 _).symm
    · exact hadj_sym2 hst ((hadj_emb_emb _ _).mpr (fun heq => by
        have := (hw_step_mod j t (by omega)).mp heq; omega))
    · exact hadj_sym2 hst (hadj_emb_inf1 _)
    · exact hadj_sym2 hst (hadj_emb_inf1 _).symm
  let Pcp : Fin m → PathPiece (cocktailParty k) := fun j =>
    ⟨cpSeq j 0, cpSeq j (2 * m + 1),
      walkOfSeq (cocktailParty k) (cpSeq j) (2 * m + 1) (hcp_adj j),
      walkOfSeq_isPath (cocktailParty k) (cpSeq j) (2 * m + 1) (hcp_adj j) (hcp_inj j),
      fun h => by have := hcp_inj j 0 (2 * m + 1) (by omega) le_rfl h; omega⟩
  -- Spine `Qcp`: `[emb 0, emb 1, ..., emb m]` (length `m`)!
  let spCP : ℕ → Fin (2 * k) := fun i => emb ⟨i % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hsp_inj : ∀ i₁ i₂, i₁ ≤ m → i₂ ≤ m → spCP i₁ = spCP i₂ → i₁ = i₂ := by
    intro i₁ i₂ h1 h2 heq
    have hv := congrArg Fin.val (hemb_inj heq); dsimp at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact hv
  have hsp_adj : ∀ i < m, (cocktailParty k).Adj (spCP i) (spCP (i + 1)) := by
    intro i hi
    dsimp only [spCP]
    rw [hadj_emb_emb]
    change i % (2 * m) % m ≠ (i + 1) % (2 * m) % m
    rw [Nat.mod_eq_of_lt (by omega : i < 2 * m), Nat.mod_eq_of_lt (by omega : i + 1 < 2 * m)]
    rw [Nat.mod_eq_of_lt hi]
    by_cases hlt : i + 1 < m
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have : i + 1 = m := by omega
      rw [this, Nat.mod_self]; omega
  let Qcp : PathPiece (cocktailParty k) :=
    ⟨spCP 0, spCP m, walkOfSeq (cocktailParty k) spCP m hsp_adj,
      walkOfSeq_isPath (cocktailParty k) spCP m hsp_adj hsp_inj,
      fun h => by have := hsp_inj 0 m (by omega) le_rfl h; omega⟩
  have hsp_cast : ∀ j : Fin m,
      spCP j.val = emb (waleckiSeq m hm0 j 0) ∧
      spCP (j.val + 1) = emb (waleckiSeq m hm0 j 1) := by
    intro j; constructor
    · apply congrArg emb; apply Fin.ext; simp [hw0, Nat.mod_eq_of_lt (by omega : j.val < 2 * m)]
    · apply congrArg emb; apply Fin.ext; simp [hw1, Nat.mod_eq_of_lt (by omega : j.val + 1 < 2 * m)]
  have hQ_edges : ∀ e, e ∈ Qcp.walk.toSubgraph.edgeSet ↔
      ∃ j : Fin m, e = s(emb (waleckiSeq m hm0 j 0), emb (waleckiSeq m hm0 j 1)) := by
    intro e; change e ∈ (walkOfSeq (cocktailParty k) spCP m hsp_adj).toSubgraph.edgeSet ↔ _
    rw [walkOfSeq_mem_edgeSet]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, by rw [(hsp_cast ⟨i, hi⟩).1, (hsp_cast ⟨i, hi⟩).2]⟩
    · rintro ⟨j, rfl⟩; exact ⟨j.val, j.isLt, by rw [(hsp_cast j).1, (hsp_cast j).2]⟩
  have hP_edges : ∀ (j : Fin m) (e : Sym2 (Fin (2 * k))),
      e ∈ (Pcp j).walk.toSubgraph.edgeSet ↔
      (∃ i, 1 ≤ i ∧ i < 2 * m - 1 ∧ i ≠ m - 1 ∧
        e = s(emb (waleckiSeq m hm0 j i), emb (waleckiSeq m hm0 j (i + 1)))) ∨
      e = s(emb (waleckiSeq m hm0 j (m - 1)), inf0) ∨
      e = s(inf0, emb (waleckiSeq m hm0 j m)) ∨
      e = s(emb (waleckiSeq m hm0 j (2 * m - 1)), inf1) ∨
      e = s(inf1, emb (waleckiSeq m hm0 j 0)) := by
    intro j e; change e ∈ (walkOfSeq (cocktailParty k) (cpSeq j) (2 * m + 1) (hcp_adj j)).toSubgraph.edgeSet ↔ _
    rw [walkOfSeq_mem_edgeSet]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases hcp_step j t ht with ⟨h1, hst⟩ | ⟨_, hst⟩ | ⟨_, hst⟩ | ⟨h4a, h4b, hst⟩ | ⟨_, hst⟩ | ⟨_, hst⟩
      · exact Or.inl ⟨t + 1, by omega, by omega, by omega, hst⟩
      · exact Or.inr (Or.inl hst)
      · exact Or.inr (Or.inr (Or.inl hst))
      · exact Or.inl ⟨t, by omega, h4b, by omega, hst⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl hst)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hst)))
    · rintro (⟨i, hi1, hi2, him, rfl⟩ | rfl | rfl | rfl | rfl)
      · by_cases hlt : i < m - 1
        · refine ⟨i - 1, by omega, ?_⟩
          rcases hcp_step j (i - 1) (by omega) with ⟨_, hst⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
          · have ha : i - 1 + 1 = i := by omega
            have hb : i - 1 + 2 = i + 1 := by omega
            conv_rhs at hst => rw [ha, hb]
            exact hst.symm
          all_goals omega
        · refine ⟨i, by omega, ?_⟩
          rcases hcp_step j i (by omega) with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨_, _, hst⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
          · omega
          · omega
          · omega
          · exact hst.symm
          · omega
          · omega
      · refine ⟨m - 2, by omega, ?_⟩
        rcases hcp_step j (m - 2) (by omega) with ⟨h1, _⟩ | ⟨_, hst⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
        · omega
        · exact hst.symm
        all_goals omega
      · refine ⟨m - 1, by omega, ?_⟩
        rcases hcp_step j (m - 1) (by omega) with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hst⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩
        · omega
        · omega
        · exact hst.symm
        all_goals omega
      · refine ⟨2 * m - 1, by omega, ?_⟩
        rcases hcp_step j (2 * m - 1) (by omega) with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨_, h4, _⟩ | ⟨_, hst⟩ | ⟨h6, _⟩
        · omega
        · omega
        · omega
        · omega
        · exact hst.symm
        · omega
      · refine ⟨2 * m, by omega, ?_⟩
        rcases hcp_step j (2 * m) (by omega) with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨_, h4, _⟩ | ⟨h5, _⟩ | ⟨_, hst⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · exact hst.symm
  have hedge_unique : ∀ (j₁ j₂ : Fin m) (i₁ i₂ : ℕ), i₁ < 2 * m - 1 → i₂ < 2 * m - 1 →
      s(emb (waleckiSeq m hm0 j₁ i₁), emb (waleckiSeq m hm0 j₁ (i₁ + 1))) =
      s(emb (waleckiSeq m hm0 j₂ i₂), emb (waleckiSeq m hm0 j₂ (i₂ + 1))) →
      j₁ = j₂ ∧ i₁ = i₂ := by
    intro j₁ j₂ i₁ i₂ hi₁ hi₂ heq
    have heq' : s(waleckiSeq m hm0 j₁ i₁, waleckiSeq m hm0 j₁ (i₁ + 1)) =
        s(waleckiSeq m hm0 j₂ i₂, waleckiSeq m hm0 j₂ (i₂ + 1)) :=
      sym2_map_injective hemb_inj heq
    have hsum1 := waleckiSeq_adj_sum m hm0 j₁ hi₁
    have hsum2 := waleckiSeq_adj_sum m hm0 j₂ hi₂
    have heq_sum : (waleckiSeq m hm0 j₁ i₁).val + (waleckiSeq m hm0 j₁ (i₁ + 1)).val =
        (waleckiSeq m hm0 j₂ i₂).val + (waleckiSeq m hm0 j₂ (i₂ + 1)).val := by
      rw [Sym2.eq_iff] at heq'
      rcases heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Nat.add_comm]
    have hj : j₁ = j₂ := Fin.ext (by rw [← hsum1, heq_sum, hsum2])
    subst hj; refine ⟨rfl, ?_⟩
    rw [Sym2.eq_iff] at heq'
    rcases heq' with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact waleckiSeq_inj m hm0 j₁ i₁ i₂ (by omega) (by omega) h1
    · have ha := waleckiSeq_inj m hm0 j₁ i₁ (i₂ + 1) (by omega) (by omega) h1
      have hb := waleckiSeq_inj m hm0 j₁ (i₁ + 1) i₂ (by omega) (by omega) h2
      omega
  let L : List (PathPiece (cocktailParty k)) := Qcp :: (List.finRange m).map Pcp
  refine ⟨L, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- `PairwiseEdgeDisj L`
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro R hR; rcases List.mem_map.mp hR with ⟨j, _, rfl⟩
      rw [Set.disjoint_left]; intro e heQ heP
      rw [hQ_edges] at heQ; rcases heQ with ⟨j₀, rfl⟩
      rw [hP_edges] at heP
      rcases heP with ⟨i, hi1, hi2, _, heq⟩ | heq | heq | heq | heq
      · have ⟨_, hi0⟩ := hedge_unique j₀ j 0 i (by omega) hi2 heq; omega
      all_goals
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals first | exact hemb_ne0 _ h1 | exact hemb_ne0 _ h2 | exact hemb_ne1 _ h1 | exact hemb_ne1 _ h2
    · rw [List.pairwise_map]
      refine (List.nodup_finRange m).imp fun {j₁ j₂} hjne => ?_
      rw [Set.disjoint_left]; intro e he1 he2
      rw [hP_edges] at he1 he2
      rcases he1 with ⟨i₁, hi1a, hi1b, _, rfl⟩ | rfl | rfl | rfl | rfl <;>
      rcases he2 with ⟨i₂, hi2a, hi2b, _, heq⟩ | heq | heq | heq | heq
      · exact hjne (hedge_unique j₁ j₂ i₁ i₂ hi1b hi2b heq).1
      -- All remaining 24 cases: `inf0`/`inf1` vs `emb`, or `inf0` vs `inf0`, or `inf1` vs `inf1`!
      all_goals
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals first
          | exact hemb_ne0 _ h1 | exact hemb_ne0 _ h2
          | exact hemb_ne0 _ h1.symm | exact hemb_ne0 _ h2.symm
          | exact hemb_ne1 _ h1 | exact hemb_ne1 _ h2
          | exact hemb_ne1 _ h1.symm | exact hemb_ne1 _ h2.symm
          | exact hinf_ne h1 | exact hinf_ne h2 | exact hinf_ne h1.symm | exact hinf_ne h2.symm
          | (exact hjne (hw_mid_uniq j₁ j₂ _ (Or.inl rfl) (Or.inl (hemb_inj h1))))
          | (exact hjne (hw_mid_uniq j₁ j₂ _ (Or.inl rfl) (Or.inr (hemb_inj h1))))
          | (exact hjne (hw_mid_uniq j₁ j₂ _ (Or.inr rfl) (Or.inl (hemb_inj h2))))
          | (exact hjne (hw_mid_uniq j₁ j₂ _ (Or.inr rfl) (Or.inr (hemb_inj h2))))
          | (have hv := congrArg Fin.val (hemb_inj h1); rw [hwlast, hwlast] at hv; exact hjne (Fin.ext (by omega)))
          | (have hv := congrArg Fin.val (hemb_inj h1); rw [hwlast, hw0] at hv; omega)
          | (have hv := congrArg Fin.val (hemb_inj h2); rw [hw0, hwlast] at hv; omega)
          | (have hv := congrArg Fin.val (hemb_inj h2); rw [hw0, hw0] at hv; exact hjne (Fin.ext hv))
  · -- `edgeUnion L = (cocktailParty k).edgeSet`
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [L, edgeUnion, Set.mem_iUnion, List.mem_cons, List.mem_map, List.mem_finRange,
      true_and, exists_prop, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨R, rfl | ⟨j, rfl⟩, he⟩
      · exact Walk.adj_of_mem_edges Qcp.walk (by rwa [Walk.mem_edges_toSubgraph] at he)
      · exact Walk.adj_of_mem_edges (Pcp j).walk (by rwa [Walk.mem_edges_toSubgraph] at he)
    · intro hab
      -- Every vertex `x : Fin (2 * k)` is either `inf0`, `inf1`, or `emb x'`!
      have hdecomp_v : ∀ x : Fin (2 * k), x = inf0 ∨ x = inf1 ∨ ∃ x' : Fin (2 * m), x = emb x' := by
        intro x
        by_cases h1 : x.val < m
        · right; right; refine ⟨⟨x.val, by omega⟩, Fin.ext (by dsimp [emb]; rw [if_pos h1])⟩
        · by_cases h2 : x.val = m
          · left; exact Fin.ext h2
          · by_cases h3 : x.val = 2 * m + 1
            · right; left; exact Fin.ext h3
            · right; right
              refine ⟨⟨x.val - 1, by omega⟩, Fin.ext (by dsimp [emb]; rw [if_neg (by omega)]; omega)⟩
      rcases hdecomp_v a with rfl | rfl | ⟨a', rfl⟩ <;> rcases hdecomp_v b with rfl | rfl | ⟨b', rfl⟩
      · exact absurd rfl hab.ne
      · exfalso; exact hab (by change inf0.val % k = inf1.val % k; rw [hinf0_mod, hinf1_mod])
      · obtain ⟨j, hj⟩ := hw_mid_cover b'
        refine ⟨Pcp j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr ?_⟩
        rcases hj with rfl | rfl
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exfalso; exact hab (by change inf1.val % k = inf0.val % k; rw [hinf0_mod, hinf1_mod])
      · exact absurd rfl hab.ne
      · by_cases hbm : b'.val < m
        · let j : Fin m := ⟨b'.val, hbm⟩
          have hb_eq : b' = waleckiSeq m hm0 j 0 := Fin.ext (by simp [hw0, j])
          exact ⟨Pcp j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hb_eq])))))⟩
        · let j : Fin m := ⟨b'.val - m, by omega⟩
          have hb_eq : b' = waleckiSeq m hm0 j (2 * m - 1) := Fin.ext (by simp [hwlast, j]; omega)
          exact ⟨Pcp j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hb_eq, Sym2.eq_swap])))))⟩
      · obtain ⟨j, hj⟩ := hw_mid_cover a'
        refine ⟨Pcp j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr ?_⟩
        rcases hj with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · by_cases ham : a'.val < m
        · let j : Fin m := ⟨a'.val, ham⟩
          have ha_eq : a' = waleckiSeq m hm0 j 0 := Fin.ext (by simp [hw0, j])
          exact ⟨Pcp j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [ha_eq, Sym2.eq_swap])))))⟩
        · let j : Fin m := ⟨a'.val - m, by omega⟩
          have ha_eq : a' = waleckiSeq m hm0 j (2 * m - 1) := Fin.ext (by simp [hwlast, j]; omega)
          exact ⟨Pcp j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [ha_eq])))))⟩
      · have hmod_ne : a'.val % m ≠ b'.val % m := (hadj_emb_emb a' b').mp hab
        have hab' : a' ≠ b' := fun h => hmod_ne (by rw [h])
        obtain ⟨i, hi, heq⟩ := waleckiSeq_cover m hm0 a' b' hab'
        let j : Fin m := ⟨((a'.val + b'.val) % (2 * m)) / 2,
          Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))⟩
        have him : i ≠ m - 1 := by
          intro hm1; subst hm1
          have hsm := hw_mid_same_mod j
          rw [show m - 1 + 1 = m by omega] at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have ha1 := congrArg (fun x : Fin (2 * m) => x.val % m) h1
            have hb1 := congrArg (fun x : Fin (2 * m) => x.val % m) h2
            exact hmod_ne (ha1.trans (hsm.trans hb1.symm))
          · have ha1 := congrArg (fun x : Fin (2 * m) => x.val % m) h1
            have hb1 := congrArg (fun x : Fin (2 * m) => x.val % m) h2
            exact hmod_ne (ha1.trans (hsm.symm.trans hb1.symm))
        have heq_e : s(emb a', emb b') =
            s(emb (waleckiSeq m hm0 j i), emb (waleckiSeq m hm0 j (i + 1))) :=
          congrArg (Sym2.map emb) heq
        by_cases hi0 : i = 0
        · subst hi0; exact ⟨Qcp, Or.inl rfl, (hQ_edges _).mpr ⟨j, heq_e⟩⟩
        · exact ⟨Pcp j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr (Or.inl ⟨i, by omega, hi, him, heq_e⟩)⟩
  · -- `L.length = m + 1`
    simp [L]
  · -- `∀ v, endCount L v ≤ 2`
    intro v
    have hQ_fst : Qcp.fst = emb ⟨0, by omega⟩ := rfl
    have hQ_snd : Qcp.snd = emb ⟨m, by omega⟩ := by
      change emb ⟨m % (2 * m), _⟩ = _; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
    have hP_fst : ∀ j : Fin m, (Pcp j).fst = emb ⟨j.val + 1, by omega⟩ := by
      intro j; change cpSeq j 0 = _; dsimp only [cpSeq]
      rw [if_pos (by omega : 0 < m - 1)]; congr 1; apply Fin.ext; exact hw1 j
    have hP_snd : ∀ j : Fin m, (Pcp j).snd = emb ⟨j.val, by omega⟩ := by
      intro j; change cpSeq j (2 * m + 1) = _; dsimp only [cpSeq]
      have ha : ¬ (2 * m + 1 < m - 1) := by omega
      have hb : ¬ (2 * m + 1 = m - 1) := by omega
      have hc : ¬ (2 * m + 1 < 2 * m) := by omega
      have hd : ¬ (2 * m + 1 = 2 * m) := by omega
      simp only [ha, hb, hc, hd, ↓reduceIte]; congr 1; apply Fin.ext; exact hw0 j
    rw [endCount_eq_sum_fst_snd]
    simp only [L, List.map_cons, List.sum_cons, List.map_map]
    rw [← Multiset.sum_coe, ← Multiset.map_coe]
    change ((if Qcp.fst = v then 1 else 0) + (if Qcp.snd = v then 1 else 0)) +
      ∑ j : Fin m, ((if (Pcp j).fst = v then 1 else 0) + (if (Pcp j).snd = v then 1 else 0)) ≤ 2
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id]
    have h_f_le : (Finset.univ.filter (fun j : Fin m => (Pcp j).fst = v)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      rw [hP_fst j₁] at h1; rw [hP_fst j₂] at h2
      have hv := congrArg Fin.val (hemb_inj (h1.trans h2.symm)); dsimp at hv
      exact Fin.ext (by omega)
    have h_s_le : (Finset.univ.filter (fun j : Fin m => (Pcp j).snd = v)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      rw [hP_snd j₁] at h1; rw [hP_snd j₂] at h2
      have hv := congrArg Fin.val (hemb_inj (h1.trans h2.symm)); dsimp at hv
      exact Fin.ext hv
    by_cases hv0 : Qcp.fst = v
    · subst hv0
      have hne_s : Qcp.snd ≠ Qcp.fst := fun h => by
        rw [hQ_fst, hQ_snd] at h; have := congrArg Fin.val (hemb_inj h); dsimp at this; omega
      have hf0 : Finset.univ.filter (fun j : Fin m => (Pcp j).fst = Qcp.fst) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; rw [hP_fst j, hQ_fst] at h; have := congrArg Fin.val (hemb_inj h); dsimp at this; omega
      rw [if_pos rfl, if_neg hne_s, hf0, Finset.card_empty]; omega
    · by_cases hvm : Qcp.snd = v
      · subst hvm
        have hs0 : Finset.univ.filter (fun j : Fin m => (Pcp j).snd = Qcp.snd) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h; rw [hP_snd j, hQ_snd] at h; have := congrArg Fin.val (hemb_inj h); dsimp at this; omega
        rw [if_neg hv0, if_pos rfl, hs0, Finset.card_empty]; omega
      · rw [if_neg hv0, if_neg hvm]; omega

/-- **Infinite ALL-`Δ` Dense `PTree` Theorem #2 (`pTree_of_cocktail_party`):**
For EVERY `k ≥ 2`, the `(2k - 2)`-regular Cocktail Party graph `K_{2k} - k K_2` satisfies **FULL `PTree`**! -/
theorem pTree_of_cocktail_party (k : ℕ) (hk : 2 ≤ k) :
    PTree (cocktailParty k) := by
  by_cases hk2 : k = 2
  · subst hk2
    -- `cocktailParty 2` (`C_4` on `Fin 4`): explicit 2-path decomposition `[0-1-2, 2-3-0]` + vertex-transitivity!
    let v0 : Fin (2 * 2) := ⟨0, by decide⟩
    let v1 : Fin (2 * 2) := ⟨1, by decide⟩
    let v2 : Fin (2 * 2) := ⟨2, by decide⟩
    let v3 : Fin (2 * 2) := ⟨3, by decide⟩
    have h01 : (cocktailParty 2).Adj v0 v1 := by decide
    have h12 : (cocktailParty 2).Adj v1 v2 := by decide
    have h23 : (cocktailParty 2).Adj v2 v3 := by decide
    have h30 : (cocktailParty 2).Adj v3 v0 := by decide
    let P1 : PathPiece (cocktailParty 2) :=
      ⟨v0, v2, Walk.cons h01 (Walk.cons h12 Walk.nil),
        by rw [Walk.isPath_def]; simp [Walk.support_cons, v0, v1, v2], by decide⟩
    let P2 : PathPiece (cocktailParty 2) :=
      ⟨v2, v0, Walk.cons h23 (Walk.cons h30 Walk.nil),
        by rw [Walk.isPath_def]; simp [Walk.support_cons, v2, v3, v0], by decide⟩
    have hdec : IsPathListDecomp (cocktailParty 2) [P1, P2] := by
      constructor
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨fun Q hQ => ?_, by simp⟩
        simp only [List.mem_singleton] at hQ; subst hQ
        rw [Set.disjoint_left]; intro e he1 he2
        rw [Walk.mem_edges_toSubgraph] at he1 he2
        simp only [P1, P2, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he1 he2
        rcases he1 with rfl | rfl <;> rcases he2 with h | h <;> exact absurd h (by decide)
      · ext e; induction e using Sym2.ind with | _ a b =>
        simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false,
          exists_prop, SimpleGraph.mem_edgeSet, Walk.mem_edges_toSubgraph]
        constructor
        · rintro ⟨Q, rfl | rfl, he⟩
          · exact Walk.adj_of_mem_edges P1.walk he
          · exact Walk.adj_of_mem_edges P2.walk he
        · intro hab
          fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
          · exact ⟨P1, Or.inl rfl, by simp [P1, v0, v1, v2]⟩
          · exact ⟨P2, Or.inr rfl, by simp [P2, v2, v3, v0, Sym2.eq_swap]⟩
          · exact ⟨P1, Or.inl rfl, by simp [P1, v0, v1, v2, Sym2.eq_swap]⟩
          · exact ⟨P1, Or.inl rfl, by simp [P1, v0, v1, v2]⟩
          · exact ⟨P1, Or.inl rfl, by simp [P1, v0, v1, v2, Sym2.eq_swap]⟩
          · exact ⟨P2, Or.inr rfl, by simp [P2, v2, v3, v0]⟩
          · exact ⟨P2, Or.inr rfl, by simp [P2, v2, v3, v0]⟩
          · exact ⟨P2, Or.inr rfl, by simp [P2, v2, v3, v0, Sym2.eq_swap]⟩
    have hle2 : ∀ v : Fin (2 * 2), endCount [P1, P2] v ≤ 2 := by
      intro v; rw [endCount_eq_sum_fst_snd]
      fin_cases v <;> simp [P1, P2, v0, v1, v2, v3]
    exact pTree_of_trans_aut_half_decomp (cocktailParty 2)
      (Fintype.card_fin (2 * 2)) (cocktailParty_trans 2 (by omega)) hdec rfl hle2
  · have hm : 2 ≤ k - 1 := by omega
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq]
    obtain ⟨L, hL_dec, hL_len, hL_le2⟩ := cocktailParty_decomp_ge3 (k - 1) hm
    exact pTree_of_trans_aut_half_decomp (cocktailParty ((k - 1) + 1))
      (Fintype.card_fin (2 * ((k - 1) + 1)))
      (cocktailParty_trans ((k - 1) + 1) (by omega))
      hL_dec hL_len hL_le2

/-- **Coordinate-Free Corollary (`pTree_of_reg_card_sub_two`):**
EVERY finite graph `B` on `n ≥ 4` vertices where every vertex has degree `n - 2`
(automatically `n = 2k` and `B ≃g K_{2k} - k K_2`) satisfies **FULL `PTree B`**! -/
theorem pTree_of_reg_card_sub_two {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (hcard : 4 ≤ Fintype.card V)
    (hreg : ∀ v : V, B.degree v + 2 = Fintype.card V) :
    PTree B := by
  classical
  -- Every vertex `v` has a UNIQUE non-neighbor `mate v ≠ v`!
  have hmate_ex : ∀ v : V, ∃! w : V, w ≠ v ∧ ¬ B.Adj v w := by
    intro v
    have hsub : insert v (B.neighborFinset v) ⊆ Finset.univ := Finset.subset_univ _
    have hcard_ins : (insert v (B.neighborFinset v)).card = Fintype.card V - 1 := by
      rw [Finset.card_insert_of_notMem (B.notMem_neighborFinset_self v),
        B.card_neighborFinset_eq_degree]
      have := hreg v; omega
    have hcard_diff : (Finset.univ \ insert v (B.neighborFinset v)).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard_ins]; omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard_diff
    refine ⟨w, ?_, ?_⟩
    · have hmem : w ∈ Finset.univ \ insert v (B.neighborFinset v) := by rw [hw]; simp
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, mem_neighborFinset,
        not_or, true_and] at hmem
      exact hmem
    · intro u ⟨huv, hna⟩
      have hmem : u ∈ Finset.univ \ insert v (B.neighborFinset v) := by
        simp [huv, hna]
      rw [hw, Finset.mem_singleton] at hmem; exact hmem
  let mate : V → V := fun v => (hmate_ex v).choose
  have hmate_spec : ∀ v : V, mate v ≠ v ∧ ¬ B.Adj v (mate v) := fun v => (hmate_ex v).choose_spec.1
  have hmate_uniq : ∀ v w : V, w ≠ v → ¬ B.Adj v w → w = mate v :=
    fun v w hne hna => (hmate_ex v).choose_spec.2 w ⟨hne, hna⟩
  have hmate_inv : ∀ v : V, mate (mate v) = v := fun v =>
    (hmate_uniq (mate v) v (hmate_spec v).1.symm (fun h => (hmate_spec v).2 h.symm)).symm
  -- Partition `V` into unordered pairs `{v, mate v}` -> pick a transversal `T` of size `k` with `2*k = |V|`!
  have htrans : ∀ (S : Finset V), (∀ x ∈ S, mate x ∈ S) →
      ∃ T : Finset V, T ⊆ S ∧ Disjoint T (T.image mate) ∧ T ∪ T.image mate = S := by
    intro S
    induction hS : S.card using Nat.strong_induction_on generalizing S with
    | h m ih =>
      intro hcl
      by_cases hemp : S = ∅
      · subst hemp; exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hmx : mate x ∈ S := hcl x hx
        let S' := (S.erase x).erase (mate x)
        have hcard' : S'.card < m := by
          have h1 : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem hx
          have h2 : S'.card ≤ (S.erase x).card := Finset.card_erase_le
          omega
        have hcl' : ∀ y ∈ S', mate y ∈ S' := by
          intro y hy
          simp only [S', Finset.mem_erase] at hy ⊢
          refine ⟨fun h => hy.2.1 (by have h' := congrArg mate h; rwa [hmate_inv, hmate_inv] at h'),
            fun h => hy.1 (by have h' := congrArg mate h; rwa [hmate_inv] at h'), hcl y hy.2.2⟩
        obtain ⟨T', hT'sub, hT'disj, hT'un⟩ := ih S'.card hcard' S' rfl hcl'
        have hx_notT' : x ∉ T' := fun h => by
          have := hT'sub h; simp [S'] at this
        have hmx_notT' : mate x ∉ T' := fun h => by
          have := hT'sub h; simp [S'] at this
        have hx_notImg : x ∉ T'.image mate := by
          intro h; rcases Finset.mem_image.mp h with ⟨y, hy, hyx⟩
          have : y = mate x := by rw [← hyx, hmate_inv]
          exact hmx_notT' (this ▸ hy)
        refine ⟨insert x T', ?_, ?_, ?_⟩
        · exact Finset.insert_subset_iff.mpr ⟨hx, hT'sub.trans (by intro y hy; simp [S'] at hy; exact hy.2.2)⟩
        · rw [Finset.image_insert, Finset.disjoint_insert_left, Finset.disjoint_insert_right]
          refine ⟨by simp [(hmate_spec x).1.symm, hx_notImg], hmx_notT', hT'disj⟩
        · rw [Finset.image_insert]
          ext y
          simp only [Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro ((rfl | hy) | (rfl | hy))
            · exact hx
            · have := hT'sub hy; simp [S'] at this; exact this.2.2
            · exact hmx
            · have hyS' : y ∈ S' := by rw [← hT'un]; exact Finset.mem_union_right _ hy
              simp [S'] at hyS'; exact hyS'.2.2
          · intro hy
            by_cases hyx : y = x
            · exact Or.inl (Or.inl hyx)
            · by_cases hymx : y = mate x
              · exact Or.inr (Or.inl hymx)
              · have hyS' : y ∈ S' := by simp [S', hyx, hymx, hy]
                rw [← hT'un, Finset.mem_union] at hyS'
                rcases hyS' with h1 | h2
                · exact Or.inl (Or.inr h1)
                · exact Or.inr (Or.inr h2)
  obtain ⟨T, _, hTdisj, hTun⟩ := htrans Finset.univ (fun _ _ => Finset.mem_univ _)
  let k := T.card
  have hmate_inj : Function.Injective mate := Function.LeftInverse.injective hmate_inv
  have hcard_eq : Fintype.card V = 2 * k := by
    have h1 := Finset.card_union_of_disjoint hTdisj
    rw [hTun, Finset.card_univ, Finset.card_image_of_injective T hmate_inj] at h1
    omega
  have hk2 : 2 ≤ k := by omega
  let eT : Fin k ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  -- Build isomorphism `cocktailParty k ≃g B`: `i < k ↦ eT i`, `i ≥ k ↦ mate (eT (i - k))`!
  let toV : Fin (2 * k) → V := fun i =>
    if hi : i.val < k then (eT ⟨i.val, hi⟩).1
    else mate (eT ⟨i.val - k, by omega⟩).1
  have htoV_inj : Function.Injective toV := by
    intro i j hij
    dsimp only [toV] at hij
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte] at hij
      have := eT.injective (Subtype.ext hij)
      have hv := congrArg Fin.val this; dsimp at hv
      exact Fin.ext hv
    · simp only [hi, hj, ↓reduceDIte] at hij
      exfalso
      have h1 : (eT ⟨i.val, hi⟩).1 ∈ T := (eT ⟨i.val, hi⟩).2
      have h2 : mate (eT ⟨j.val - k, by omega⟩).1 ∈ T.image mate :=
        Finset.mem_image_of_mem mate (eT ⟨j.val - k, by omega⟩).2
      exact Finset.disjoint_left.mp hTdisj h1 (hij ▸ h2)
    · simp only [hi, hj, ↓reduceDIte] at hij
      exfalso
      have h1 : (eT ⟨j.val, hj⟩).1 ∈ T := (eT ⟨j.val, hj⟩).2
      have h2 : mate (eT ⟨i.val - k, by omega⟩).1 ∈ T.image mate :=
        Finset.mem_image_of_mem mate (eT ⟨i.val - k, by omega⟩).2
      exact Finset.disjoint_left.mp hTdisj h1 (hij.symm ▸ h2)
    · simp only [hi, hj, ↓reduceDIte] at hij
      have := eT.injective (Subtype.ext (hmate_inj hij))
      have hv := congrArg Fin.val this; dsimp at hv
      exact Fin.ext (by omega)
  let eqv : Fin (2 * k) ≃ V := Equiv.ofBijective toV
    ((Fintype.bijective_iff_injective_and_card toV).mpr ⟨htoV_inj, by rw [Fintype.card_fin, hcard_eq]⟩)
  let iso : B ≃g cocktailParty k :=
    RelIso.symm
      { toEquiv := eqv
        map_rel_iff' := by
          intro i j
          change B.Adj (toV i) (toV j) ↔ i.val % k ≠ j.val % k
          have hmod_i : i.val % k = if i.val < k then i.val else i.val - k := by
            split_ifs with hlt; exact Nat.mod_eq_of_lt hlt
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hmod_j : j.val % k = if j.val < k then j.val else j.val - k := by
            split_ifs with hlt; exact Nat.mod_eq_of_lt hlt
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod_i, hmod_j]
          -- `B.Adj x y ↔ y ≠ x ∧ y ≠ mate x`!
          have hB_iff : ∀ x y : V, B.Adj x y ↔ y ≠ x ∧ y ≠ mate x := by
            intro x y; constructor
            · intro hxy
              refine ⟨hxy.ne.symm, fun h => (hmate_spec x).2 (h ▸ hxy)⟩
            · rintro ⟨hyx, hym⟩
              by_contra hna
              exact hym (hmate_uniq x y hyx hna)
          rw [hB_iff]
          dsimp only [toV]
          by_cases hi : i.val < k <;> by_cases hj : j.val < k
          · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
            constructor
            · rintro ⟨hne, _⟩ heq; exact hne (by congr 2; exact Fin.ext heq.symm)
            · intro hne
              refine ⟨fun h => hne (congrArg Fin.val (eT.injective (Subtype.ext h))).symm, fun h => ?_⟩
              have h1 : (eT ⟨j.val, hj⟩).1 ∈ T := (eT ⟨j.val, hj⟩).2
              have h2 : mate (eT ⟨i.val, hi⟩).1 ∈ T.image mate := Finset.mem_image_of_mem mate (eT ⟨i.val, hi⟩).2
              exact Finset.disjoint_left.mp hTdisj h1 (h ▸ h2)
          · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
            constructor
            · rintro ⟨_, hne⟩ heq; exact hne (by congr 3; exact Fin.ext heq.symm)
            · intro hne
              refine ⟨fun h => ?_, fun h => hne (congrArg Fin.val (eT.injective (Subtype.ext (hmate_inj h)))).symm⟩
              have h1 : (eT ⟨i.val, hi⟩).1 ∈ T := (eT ⟨i.val, hi⟩).2
              have h2 : mate (eT ⟨j.val - k, by omega⟩).1 ∈ T.image mate :=
                Finset.mem_image_of_mem mate (eT ⟨j.val - k, by omega⟩).2
              exact Finset.disjoint_left.mp hTdisj h1 (h.symm ▸ h2)
          · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
            constructor
            · rintro ⟨_, hne⟩ heq
              rw [hmate_inv] at hne
              exact hne (by congr 2; exact Fin.ext heq.symm)
            · intro hne
              refine ⟨fun h => ?_, fun h => ?_⟩
              · have h1 : (eT ⟨j.val, hj⟩).1 ∈ T := (eT ⟨j.val, hj⟩).2
                have h2 : mate (eT ⟨i.val - k, by omega⟩).1 ∈ T.image mate :=
                  Finset.mem_image_of_mem mate (eT ⟨i.val - k, by omega⟩).2
                exact Finset.disjoint_left.mp hTdisj h1 (h ▸ h2)
              · rw [hmate_inv] at h
                exact hne (congrArg Fin.val (eT.injective (Subtype.ext h))).symm
          · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
            constructor
            · rintro ⟨hne, _⟩ heq; exact hne (by congr 3; exact Fin.ext heq.symm)
            · intro hne
              refine ⟨fun h => hne (congrArg Fin.val (eT.injective (Subtype.ext (hmate_inj h)))).symm, fun h => ?_⟩
              rw [hmate_inv] at h
              have h1 : (eT ⟨i.val - k, by omega⟩).1 ∈ T := (eT ⟨i.val - k, by omega⟩).2
              have h2 : mate (eT ⟨j.val - k, by omega⟩).1 ∈ T.image mate :=
                Finset.mem_image_of_mem mate (eT ⟨j.val - k, by omega⟩).2
              exact Finset.disjoint_left.mp hTdisj h1 (h.symm ▸ h2) }
  exact pTree_of_iso iso (pTree_of_cocktail_party k hk2)

end Erdos583.C2H2DenseBase
