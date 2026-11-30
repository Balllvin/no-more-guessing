import OMAStatements.S_opg_hoand_reed_conjecture

/-!
# Structural Reduction of the Hoàng–Reed Conjecture

Reduces `OMA.S_opg_hoand_reed_conjecture.main` to three clean milestones on
exact `k`-outregular, critically `k`-outregular, strongly connected, oriented
(2-cycle-free, girth ≥ 3), `k`-flower-free digraphs:
- `H1`: `k = 2` (Thomassen 1985 / Hoàng–Reed 1987),
- `H2`: `k = 3` (Welhan 2010),
- `H3`: `k ≥ 4` (open frontier).

Proved inline without `sorry`:
1. Base cases `k = 0` and `k = 1` (pigeonhole extraction of a directed cycle).
2. Edge-pruning to exact `k`-outregularity (`outdegree G v = k`).
3. Strong induction on `Fintype.card V` yielding criticality (no proper nonempty
   induced subdigraph of minimum outdegree `≥ k`) and strong connectivity.
4. Strong induction on `k` eliminating all 2-cycles (if `{u, v}` is a 2-cycle,
   deleting `u` leaves minimum outdegree `≥ k - 1`, and appending `{u, v}` adds
   at most one intersection vertex `v`).
5. Elimination of digraphs containing a `k`-flower (a vertex `v` with `k` cycles
   pairwise intersecting in `⊆ {v}`, corresponding via Menger's theorem to
   `max_v κ_cyc(v) ≥ k`).
-/

namespace OMA.R_opg_hoand_reed_conjecture_R1

open OMA.S_opg_hoand_reed_conjecture

private lemma finRotate_cast {a b : ℕ} (h : a = b) (i : Fin a) :
    (finRotate a i).cast h = finRotate b (i.cast h) := by
  subst h
  rfl

private lemma finRotate_val_lt : ∀ {ℓ : ℕ} (i : Fin ℓ),
    i.val + 1 < ℓ → (finRotate ℓ i).val = i.val + 1
  | 0, i, _ => i.elim0
  | m + 1, i, h => by
    rw [finRotate_apply, Fin.val_add_one_of_lt (show i.val < m by omega)]

private lemma finRotate_val_last : ∀ {ℓ : ℕ} (i : Fin ℓ),
    i.val + 1 = ℓ → (finRotate ℓ i).val = 0
  | 0, i, _ => i.elim0
  | m + 1, i, h => by
    have heq : i = Fin.last m := Fin.ext (by simp; omega)
    rw [heq, finRotate_last]
    rfl

private lemma hr_zero {V : Type} (G : Digraph V) :
    ∃ (len : Fin 0 → ℕ) (C : (j : Fin 0) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin 0, (Set.range (C j) ∩ ⋃ (i : Fin 0) (_ : i < j), Set.range (C i)).ncard ≤ 1 :=
  ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩

private lemma exists_cycle_of_one_le_outdegree {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (hdeg : ∀ v, 1 ≤ outdegree G v) :
    ∃ (ℓ : ℕ) (c : Fin ℓ → V), IsDirectedCycle G c := by
  have hex_out : ∀ v : V, ∃ w : V, G.Adj v w := by
    intro v
    have hpos : 0 < (Finset.univ.filter (fun w => G.Adj v w)).card := by
      have := hdeg v
      unfold outdegree at this
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  choose f hf using hex_out
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let seq : ℕ → V := fun n => f^[n] v₀
  have hrep : ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, seq a = seq (a + d) := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨j - i, by omega, i, by rwa [Nat.add_sub_cancel' (le_of_lt hlt)]⟩
    · exact ⟨i - j, by omega, j, by rw [Nat.add_sub_cancel' (le_of_lt hgt)]; exact heq.symm⟩
  classical
  let ℓ := Nat.find hrep
  have hℓ_spec : 0 < ℓ ∧ ∃ a : ℕ, seq a = seq (a + ℓ) := Nat.find_spec hrep
  obtain ⟨hℓ_pos, a, ha⟩ := hℓ_spec
  have hℓ_min : ∀ d, d < ℓ → ¬ (0 < d ∧ ∃ b : ℕ, seq b = seq (b + d)) :=
    fun d hd => Nat.find_min hrep hd
  have hℓ_ge2 : 2 ≤ ℓ := by
    by_contra hlt
    have hℓ1 : ℓ = 1 := by omega
    rw [hℓ1] at ha
    have hstep : seq (a + 1) = f (seq a) := Function.iterate_succ_apply' f a v₀
    rw [hstep] at ha
    have hadj : G.Adj (seq a) (f (seq a)) := hf (seq a)
    rw [← ha] at hadj
    exact hloop (seq a) hadj
  refine ⟨ℓ, fun i => seq (a + i.val), hℓ_ge2, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hd_lt : j.val - i.val < ℓ := by omega
      have hd_pos : 0 < j.val - i.val := by omega
      apply hℓ_min (j.val - i.val) hd_lt
      refine ⟨hd_pos, a + i.val, ?_⟩
      have hadd : a + i.val + (j.val - i.val) = a + j.val := by omega
      rw [hadd]
      exact hij
    · have hd_lt : i.val - j.val < ℓ := by omega
      have hd_pos : 0 < i.val - j.val := by omega
      apply hℓ_min (i.val - j.val) hd_lt
      refine ⟨hd_pos, a + j.val, ?_⟩
      have hadd : a + j.val + (i.val - j.val) = a + i.val := by omega
      rw [hadd]
      exact hij.symm
  · intro i
    dsimp only
    have hstep : G.Adj (seq (a + i.val)) (seq (a + i.val + 1)) := by
      have : seq (a + i.val + 1) = f (seq (a + i.val)) :=
        Function.iterate_succ_apply' f (a + i.val) v₀
      rw [this]
      exact hf (seq (a + i.val))
    have hrot : seq (a + (finRotate ℓ i).val) = seq (a + i.val + 1) := by
      by_cases hlast : i.val + 1 < ℓ
      · rw [finRotate_val_lt i hlast, Nat.add_assoc]
      · have hi_eq : i.val + 1 = ℓ := by omega
        rw [finRotate_val_last i hi_eq, Nat.add_zero, show a + i.val + 1 = a + ℓ by omega, ← ha]
    rw [hrot]
    exact hstep

private lemma hr_one {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (hdeg : ∀ v, 1 ≤ outdegree G v) :
    ∃ (len : Fin 1 → ℕ) (C : (j : Fin 1) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin 1, (Set.range (C j) ∩ ⋃ (i : Fin 1) (_ : i < j), Set.range (C i)).ncard ≤ 1 := by
  obtain ⟨ℓ, c, hc⟩ := exists_cycle_of_one_le_outdegree G hloop hdeg
  refine ⟨fun _ => ℓ, fun _ => c, fun _ => hc, fun j => ?_⟩
  have hempty : (⋃ (i : Fin 1) (_ : i < j), Set.range c) = ∅ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
    intro i hij
    omega
  rw [hempty, Set.inter_empty, Set.ncard_empty]
  omega

private lemma hr_of_subdigraph {V : Type} {G₁ G₂ : Digraph V} {k : ℕ}
    (hsub : ∀ u v, G₁.Adj u v → G₂.Adj u v)
    (h : ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G₁ (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1) :
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G₂ (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1 := by
  obtain ⟨len, C, hC, hint⟩ := h
  refine ⟨len, C, fun j => ?_, hint⟩
  obtain ⟨h2, hinj, hadj⟩ := hC j
  exact ⟨h2, hinj, fun i => hsub _ _ (hadj i)⟩

private lemma hr_lift_subtype {V : Type} {P : V → Prop} {G : Digraph V} {k : ℕ}
    (G' : Digraph {x : V // P x})
    (hsub : ∀ u v : {x : V // P x}, G'.Adj u v → G.Adj u.val v.val)
    (h : ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → {x : V // P x}),
      (∀ j, IsDirectedCycle G' (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1) :
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      (∀ j i, P (C j i)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1 := by
  obtain ⟨len, C, hC, hint⟩ := h
  refine ⟨len, fun j i => (C j i).val, fun j => ?_, fun j i => (C j i).property, fun j => ?_⟩
  · obtain ⟨h2, hinj, hadj⟩ := hC j
    exact ⟨h2, Subtype.val_injective.comp hinj, fun i => hsub _ _ (hadj i)⟩
  · have heq : (Set.range (fun i => (C j i).val) ∩
        ⋃ (i : Fin k) (_ : i < j), Set.range (fun t => (C i t).val)) =
        Subtype.val '' (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨⟨a, rfl⟩, i, hij, b, hb⟩
        refine ⟨C j a, ⟨⟨a, rfl⟩, i, hij, b, Subtype.ext hb⟩, rfl⟩
      · rintro ⟨y, ⟨⟨a, rfl⟩, i, hij, b, hb⟩, rfl⟩
        exact ⟨⟨a, rfl⟩, i, hij, b, congrArg Subtype.val hb⟩
    rw [heq, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hint j

private lemma hr_of_flower {V : Type} {G : Digraph V} {k : ℕ}
    (hfl : ∃ (v : V) (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ i j : Fin k, i ≠ j → Set.range (C i) ∩ Set.range (C j) ⊆ {v}) :
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1 := by
  obtain ⟨v, len, C, hC, hpair⟩ := hfl
  refine ⟨len, C, hC, fun j => ?_⟩
  have hsub : (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)) ⊆ ({v} : Set V) := by
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop] at hx
    obtain ⟨hxj, i, hij, hxi⟩ := hx
    exact hpair i j (ne_of_lt hij) ⟨hxi, hxj⟩
  calc (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard
      ≤ ({v} : Set V).ncard := Set.ncard_le_ncard hsub (Set.finite_singleton v)
    _ = 1 := Set.ncard_singleton v

private lemma hr_of_two_cycle {V : Type} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {m : ℕ}
    (hloop : ∀ v, ¬ G.Adj v v)
    (hdeg : ∀ v, m + 1 ≤ outdegree G v)
    (u v : V) (huv : G.Adj u v) (hvu : G.Adj v u)
    (hIH : ∀ (W : Type) [Fintype W] [Nonempty W] (G' : Digraph W) [DecidableRel G'.Adj],
      (∀ w, ¬ G'.Adj w w) → (∀ w, m ≤ outdegree G' w) →
      ∃ (len : Fin m → ℕ) (C : (j : Fin m) → Fin (len j) → W),
        (∀ j, IsDirectedCycle G' (C j)) ∧
        ∀ j : Fin m, (Set.range (C j) ∩ ⋃ (i : Fin m) (_ : i < j), Set.range (C i)).ncard ≤ 1) :
    ∃ (len : Fin (m + 1) → ℕ) (C : (j : Fin (m + 1)) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin (m + 1),
        (Set.range (C j) ∩ ⋃ (i : Fin (m + 1)) (_ : i < j), Set.range (C i)).ncard ≤ 1 := by
  classical
  have hne : v ≠ u := fun h => hloop u (h ▸ huv)
  let W := {x : V // x ≠ u}
  have : Nonempty W := ⟨⟨v, hne⟩⟩
  let G' : Digraph W := ⟨fun x y => G.Adj x.val y.val⟩
  have hloop' : ∀ x : W, ¬ G'.Adj x x := fun x => hloop x.val
  have hdeg' : ∀ x : W, m ≤ outdegree G' x := by
    intro x
    unfold outdegree
    have hcard : ((Finset.univ.filter (fun w => G.Adj x.val w)).erase u).card ≤
        (Finset.univ.filter (fun y : W => G'.Adj x y)).card := by
      refine Finset.card_le_card_of_injOn (fun w => if h : w ≠ u then ⟨w, h⟩ else ⟨v, hne⟩) ?_ ?_
      · intro w hw
        have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
        have hadj : G.Adj x.val w := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
        simp [hwu, G', hadj]
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 : w₁ ≠ u := (Finset.mem_erase.mp hw₁).1
        have h2 : w₂ ≠ u := (Finset.mem_erase.mp hw₂).1
        dsimp only at heq
        rw [dif_pos h1, dif_pos h2] at heq
        exact congrArg Subtype.val heq
    have herase : (Finset.univ.filter (fun w => G.Adj x.val w)).card - 1 ≤
        ((Finset.univ.filter (fun w => G.Adj x.val w)).erase u).card :=
      Finset.pred_card_le_card_erase
    have hxdeg := hdeg x.val
    unfold outdegree at hxdeg
    omega
  obtain ⟨len', C', hC', hP, hint'⟩ :=
    hr_lift_subtype G' (fun _ _ h => h) (hIH W G' hloop' hdeg')
  let c2 : Fin 2 → V := ![u, v]
  have hc2 : IsDirectedCycle G c2 := by
    refine ⟨le_rfl, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab.symm hne
      · exact absurd hab hne
      · rfl
    · intro i
      fin_cases i
      · exact huv
      · exact hvu
  let len : Fin (m + 1) → ℕ := fun j => if h : j.val < m then len' ⟨j.val, h⟩ else 2
  let C : (j : Fin (m + 1)) → Fin (len j) → V := fun j =>
    if h : j.val < m then
      fun t => C' ⟨j.val, h⟩ (t.cast (dif_pos h))
    else
      fun t => c2 (t.cast (dif_neg h))
  refine ⟨len, C, ?_, ?_⟩
  · intro j
    by_cases h : j.val < m
    · simp only [C, h, ↓reduceDIte]
      obtain ⟨h2, hinj, hadj⟩ := hC' ⟨j.val, h⟩
      have hlen_eq : len j = len' ⟨j.val, h⟩ := dif_pos h
      refine ⟨hlen_eq.symm ▸ h2, ?_, ?_⟩
      · intro a b hab
        have := hinj hab
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · intro i
        dsimp only
        rw [finRotate_cast hlen_eq i]
        exact hadj (i.cast hlen_eq)
    · simp only [C, h, ↓reduceDIte]
      have hlen_eq : len j = 2 := dif_neg h
      obtain ⟨h2, hinj, hadj⟩ := hc2
      refine ⟨hlen_eq.symm ▸ h2, ?_, ?_⟩
      · intro a b hab
        have := hinj hab
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · intro i
        dsimp only
        rw [finRotate_cast hlen_eq i]
        exact hadj (i.cast hlen_eq)
  · intro j
    by_cases h : j.val < m
    · have hrj : Set.range (C j) = Set.range (C' ⟨j.val, h⟩) := by
        ext x
        simp only [Set.mem_range, C, h, ↓reduceDIte]
        constructor
        · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨t, rfl⟩
          exact ⟨t.cast (dif_pos h).symm, by simp⟩
      have hru : (⋃ (i : Fin (m + 1)) (_ : i < j), Set.range (C i)) =
          ⋃ (i : Fin m) (_ : i < ⟨j.val, h⟩), Set.range (C' i) := by
        ext x
        simp only [Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨i, hij, hx⟩
          have hi : i.val < m := lt_trans hij h
          refine ⟨⟨i.val, hi⟩, hij, ?_⟩
          simp only [Set.mem_range, C, hi, ↓reduceDIte] at hx
          obtain ⟨t, rfl⟩ := hx
          exact ⟨_, rfl⟩
        · rintro ⟨i, hij, hx⟩
          refine ⟨⟨i.val, by omega⟩, hij, ?_⟩
          simp only [Set.mem_range, C, i.isLt, ↓reduceDIte]
          obtain ⟨t, rfl⟩ := hx
          exact ⟨t.cast (dif_pos i.isLt).symm, by simp⟩
      rw [hrj, hru]
      exact hint' ⟨j.val, h⟩
    · have hsub : (Set.range (C j) ∩ ⋃ (i : Fin (m + 1)) (_ : i < j), Set.range (C i)) ⊆
          ({v} : Set V) := by
        intro x hx
        simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_iUnion, exists_prop] at hx
        obtain ⟨⟨t, rfl⟩, i, hij, s, hs⟩ := hx
        have hi : i.val < m := by omega
        have hx_ne_u : C j t ≠ u := by
          rw [← hs]
          simp only [C, hi, ↓reduceDIte]
          exact hP ⟨i.val, hi⟩ _
        simp only [C, h, ↓reduceDIte] at hx_ne_u ⊢
        generalize ht' : t.cast (dif_neg h) = t'
        rw [ht'] at hx_ne_u
        fin_cases t'
        · exact absurd rfl hx_ne_u
        · exact Set.mem_singleton v
      calc (Set.range (C j) ∩ ⋃ (i : Fin (m + 1)) (_ : i < j), Set.range (C i)).ncard
          ≤ ({v} : Set V).ncard := Set.ncard_le_ncard hsub (Set.finite_singleton v)
        _ = 1 := Set.ncard_singleton v

private lemma exists_exact_outregular_subdigraph {V : Type} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hdeg : ∀ v, k ≤ outdegree G v) :
    ∃ (G' : Digraph V) (_ : DecidableRel G'.Adj),
      (∀ u v, G'.Adj u v → G.Adj u v) ∧ ∀ v, outdegree G' v = k := by
  classical
  have hex : ∀ v : V, ∃ s : Finset V, s ⊆ Finset.univ.filter (fun w => G.Adj v w) ∧ s.card = k :=
    fun v => Finset.exists_subset_card_eq (hdeg v)
  choose N hNsub hNcard using hex
  let G' : Digraph V := ⟨fun u v => v ∈ N u⟩
  refine ⟨G', inferInstance, fun u v huv => (Finset.mem_filter.mp (hNsub u huv)).2, fun v => ?_⟩
  unfold outdegree
  have hfilt : Finset.univ.filter (fun w => G'.Adj v w) = N v := by
    ext w
    simp [G']
  rw [hfilt, hNcard v]

private lemma strong_connected_of_critical {V : Type} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hdeg : ∀ v, outdegree G v = k)
    (hcrit : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ v ∈ S, (S.filter (G.Adj v)).card < k) :
    ∀ u v : V, Relation.ReflTransGen G.Adj u v := by
  classical
  intro u v
  let S : Finset V := Finset.univ.filter (fun w => Relation.ReflTransGen G.Adj u w)
  have hSne : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, .refl⟩⟩
  have hSuniv : S = Finset.univ := by
    by_contra hne
    obtain ⟨x, hxS, hlt⟩ := hcrit S hSne hne
    have hrx : Relation.ReflTransGen G.Adj u x := (Finset.mem_filter.mp hxS).2
    have heq : S.filter (G.Adj x) = Finset.univ.filter (fun w => G.Adj x w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, and_iff_right_iff_imp]
      intro hxw
      exact hrx.tail hxw
    rw [heq] at hlt
    have := hdeg x
    unfold outdegree at this
    omega
  have hv : v ∈ S := hSuniv ▸ Finset.mem_univ v
  exact (Finset.mem_filter.mp hv).2

/-- `k = 2` (Thomassen 1985 / Hoàng–Reed 1987) for exact `2`-outregular, critically
`2`-outregular, strongly connected, oriented (`2`-cycle-free), `2`-flower-free digraphs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ v, ¬ G.Adj v v) →
    (∀ v, outdegree G v = 2) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ v ∈ S, (S.filter (G.Adj v)).card < 2) →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (¬ ∃ (v : V) (len : Fin 2 → ℕ) (C : (j : Fin 2) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ i j : Fin 2, i ≠ j → Set.range (C i) ∩ Set.range (C j) ⊆ {v}) →
    ∃ (len : Fin 2 → ℕ) (C : (j : Fin 2) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin 2, (Set.range (C j) ∩ ⋃ (i : Fin 2) (_ : i < j), Set.range (C i)).ncard ≤ 1

/-- `k = 3` (Welhan 2010) for exact `3`-outregular, critically `3`-outregular,
strongly connected, oriented (`2`-cycle-free), `3`-flower-free digraphs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ v, ¬ G.Adj v v) →
    (∀ v, outdegree G v = 3) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ v ∈ S, (S.filter (G.Adj v)).card < 3) →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (¬ ∃ (v : V) (len : Fin 3 → ℕ) (C : (j : Fin 3) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ i j : Fin 3, i ≠ j → Set.range (C i) ∩ Set.range (C j) ⊆ {v}) →
    ∃ (len : Fin 3 → ℕ) (C : (j : Fin 3) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin 3, (Set.range (C j) ∩ ⋃ (i : Fin 3) (_ : i < j), Set.range (C i)).ncard ≤ 1

/-- `k ≥ 4` (open frontier) for exact `k`-outregular, critically `k`-outregular,
strongly connected, oriented (`2`-cycle-free), `k`-flower-free digraphs. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    4 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, outdegree G v = k) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ v ∈ S, (S.filter (G.Adj v)).card < k) →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (¬ ∃ (v : V) (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ i j : Fin k, i ≠ j → Set.range (C i) ∩ Set.range (C j) ⊆ {v}) →
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_hoand_reed_conjecture.main := by
  intro h1 h2 h3
  suffices haux : ∀ (k n : ℕ) (V : Type) [Fintype V] [Nonempty V] (G : Digraph V)
      [DecidableRel G.Adj], Fintype.card V = n → (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
      ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
        (∀ j, IsDirectedCycle G (C j)) ∧
        ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1 by
    intro V _ _ G _ k hloop hdeg
    exact haux k (Fintype.card V) V G rfl hloop hdeg
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih_k =>
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih_n =>
      intro V _ _ G _ hcard hloop hdeg
      rcases k with _ | _ | k'
      · exact hr_zero G
      · exact hr_one G hloop hdeg
      · obtain ⟨G₁, inst₁, hsub₁, hdeg₁⟩ := exists_exact_outregular_subdigraph G (k' + 2) hdeg
        let _ : DecidableRel G₁.Adj := inst₁
        have hloop₁ : ∀ v, ¬ G₁.Adj v v := fun v h => hloop v (hsub₁ v v h)
        apply hr_of_subdigraph hsub₁
        by_cases hcrit : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
            ∃ v ∈ S, (S.filter (G₁.Adj v)).card < k' + 2
        · have hsc : ∀ u v : V, Relation.ReflTransGen G₁.Adj u v :=
            strong_connected_of_critical G₁ (k' + 2) hdeg₁ hcrit
          by_cases h2c : ∃ u v : V, G₁.Adj u v ∧ G₁.Adj v u
          · obtain ⟨u, v, huv, hvu⟩ := h2c
            exact hr_of_two_cycle G₁ hloop₁ (fun x => le_of_eq (hdeg₁ x).symm) u v huv hvu
              (fun W _ _ G' _ hlp' hdg' =>
                ih_k (k' + 1) (by omega) (Fintype.card W) W G' rfl hlp' hdg')
          · push Not at h2c
            by_cases hfl : ∃ (v : V) (len : Fin (k' + 2) → ℕ)
                (C : (j : Fin (k' + 2)) → Fin (len j) → V),
                (∀ j, IsDirectedCycle G₁ (C j)) ∧
                ∀ i j : Fin (k' + 2), i ≠ j → Set.range (C i) ∩ Set.range (C j) ⊆ {v}
            · exact hr_of_flower hfl
            · rcases k' with _ | _ | k''
              · exact h1 V G₁ hloop₁ hdeg₁ hsc hcrit h2c hfl
              · exact h2 V G₁ hloop₁ hdeg₁ hsc hcrit h2c hfl
              · exact h3 V G₁ (k'' + 4) (by omega) hloop₁ hdeg₁ hsc hcrit h2c hfl
        · classical
          push Not at hcrit
          obtain ⟨S, hSne, hSneU, hSdeg⟩ := hcrit
          let W := {x : V // x ∈ S}
          have : Nonempty W := let ⟨x, hx⟩ := hSne; ⟨⟨x, hx⟩⟩
          let G' : Digraph W := ⟨fun x y => G₁.Adj x.val y.val⟩
          have hcardW : Fintype.card W < n := by
            rw [← hcard, Fintype.card_coe]
            exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSneU)
          have hloop' : ∀ x : W, ¬ G'.Adj x x := fun x => hloop₁ x.val
          have hdeg' : ∀ x : W, k' + 2 ≤ outdegree G' x := by
            intro x
            unfold outdegree
            have hcard_eq : (S.filter (G₁.Adj x.val)).card ≤
                (Finset.univ.filter (fun y : W => G'.Adj x y)).card := by
              refine Finset.card_le_card_of_injOn
                (fun w => if h : w ∈ S then ⟨w, h⟩ else Classical.arbitrary W) ?_ ?_
              · intro w hw
                have hwS : w ∈ S := (Finset.mem_filter.mp hw).1
                have hadj : G₁.Adj x.val w := (Finset.mem_filter.mp hw).2
                simp [hwS, G', hadj]
              · intro w₁ hw₁ w₂ hw₂ heq
                have h1 : w₁ ∈ S := (Finset.mem_filter.mp hw₁).1
                have h2 : w₂ ∈ S := (Finset.mem_filter.mp hw₂).1
                dsimp only at heq
                rw [dif_pos h1, dif_pos h2] at heq
                exact congrArg Subtype.val heq
            exact le_trans (hSdeg x.val x.property) hcard_eq
          obtain ⟨len, C, hC, _, hint⟩ :=
            hr_lift_subtype G' (fun _ _ h => h) (ih_n (Fintype.card W) hcardW W G' rfl hloop' hdeg')
          exact ⟨len, C, hC, hint⟩

end OMA.R_opg_hoand_reed_conjecture_R1
