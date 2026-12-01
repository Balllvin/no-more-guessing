import C1SeriesInline
import C3Deg2Inline
import C6EvenExt

/-!
# Erdős Problem 583 — Unconditional `PTree` for ALL 2-Connected Subcubic Graphs (`Δ ≤ 3`)
# and General `{2, 3, 3}`-Triangle Contraction Reduction (Coworker 2)

Proves (0 `sorry`, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]`):
1. `contractTri233` & `connected_contractTri233` & `isTwoConnected_contractTri233`:
   Contracting a `{deg 2, deg 3, deg 3}` triangle `{w, a, b}` (with distinct outer neighbors `x ≠ y`)
   to a single degree-2 vertex `w` preserves connectivity, 2-connectivity (`|V| ≥ 5`), and all
   vertex degrees (`deg_{G*} u = deg_G u.val`).
2. `liftTri233_A` & `liftTri233_B` & `pTree_tri233_reduction`:
   **Unconditional `PTree` reduction for ANY `{2, 3, 3}`-triangle in ANY graph (arbitrary `Δ`)!**
   Also lifts path-list length `|L| ≤ |L*| + 1` (Lift A).
3. `subcubic_floor_half_paths`:
   Every connected finite simple graph `G` on `n ≥ 2` vertices with `Δ(G) ≤ 3` (except `K₃`)
   decomposes into `≤ n / 2` (`⌊n/2⌋`) edge-disjoint simple paths!
4. `pTree_of_two_connected_max_deg_le_three`:
   **Every 2-connected finite simple graph `B` with `Δ(B) ≤ 3` satisfies `PTree B`!**
5. `erdos_583_of_max_deg_le_three`:
   **Unconditional proof of Erdős–Gallai's Path Decomposition Conjecture for ALL connected
   graphs with `Δ(G) ≤ 3`!**
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt
open Erdos583.C1SeriesInline Erdos583.C3Deg2Inline Erdos583.C6AllOdd

namespace Erdos583.C2H1Subcubic

/-! ## 1. General `{2, 3, 3}`-Triangle Contraction (`contractTri233`) -/

/-- Vertex type after contracting `{w, a, b}` into `w` (keeping all vertices except `a` and `b`). -/
abbrev TriVert {V : Type*} (a b : V) := {z : V // z ≠ a ∧ z ≠ b}

lemma card_triVert {V : Type*} [Fintype V] [DecidableEq V] {a b : V} (hab : a ≠ b) :
    Fintype.card (TriVert a b) + 2 = Fintype.card V := by
  classical
  have h1 : Fintype.card (TriVert a b) = (Finset.univ.filter (fun z : V => z ≠ a ∧ z ≠ b)).card :=
    Fintype.card_subtype _
  have h2 : Finset.univ.filter (fun z : V => z ≠ a ∧ z ≠ b) = (Finset.univ.erase a).erase b := by
    ext z; simp [and_comm]
  rw [h1, h2]
  have hb_mem : b ∈ (Finset.univ : Finset V).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have h3 := Finset.card_erase_add_one hb_mem
  have h4 := Finset.card_erase_add_one (Finset.mem_univ a)
  rw [Finset.card_univ] at h4
  omega

/-- Contract `{w, a, b}` to `w` with `w` adjacent only to `x` and `y`. -/
def contractTri233 {V : Type*} (G : SimpleGraph V) (w a b x y : V)
    (hxw : x ≠ w) (hyw : y ≠ w) : SimpleGraph (TriVert a b) where
  Adj u v :=
    (u.val ≠ w ∧ v.val ≠ w ∧ G.Adj u.val v.val) ∨
    (u.val = w ∧ (v.val = x ∨ v.val = y)) ∨
    (v.val = w ∧ (u.val = x ∨ u.val = y))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hu, hv, hadj⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact Or.inl ⟨hv, hu, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨hu, hv⟩)
    · exact Or.inr (Or.inl ⟨hv, hu⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, _, hadj⟩ | ⟨hu, hx | hy⟩ | ⟨hu, hx | hy⟩
    · exact G.loopless.irrefl u.val hadj
    · exact hxw (by rw [← hx, hu])
    · exact hyw (by rw [← hy, hu])
    · exact hxw (by rw [← hx, hu])
    · exact hyw (by rw [← hy, hu])⟩

/-- Helper projection `π : V → TriVert a b` collapsing `{w, a, b}` to `w*`. -/
def triProj {V : Type*} [DecidableEq V] (w a b : V) (hwa : w ≠ a) (hwb : w ≠ b) (v : V) :
    TriVert a b :=
  if h : v ≠ a ∧ v ≠ b then ⟨v, h⟩ else ⟨w, hwa, hwb⟩

lemma triProj_val_eq {V : Type*} [DecidableEq V] {w a b : V} (hwa : w ≠ a) (hwb : w ≠ b)
    (u : TriVert a b) : triProj w a b hwa hwb u.val = u := by
  simp [triProj, u.property]

lemma triProj_val_of_ne {V : Type*} [DecidableEq V] {w a b : V} {hwa : w ≠ a} {hwb : w ≠ b}
    {v : V} (hv : v ≠ a ∧ v ≠ b) : (triProj w a b hwa hwb v).val = v := by
  simp [triProj, hv]

lemma triProj_val_a {V : Type*} [DecidableEq V] {w a b : V} {hwa : w ≠ a} {hwb : w ≠ b} :
    (triProj w a b hwa hwb a).val = w := by
  simp [triProj]

lemma triProj_val_b {V : Type*} [DecidableEq V] {w a b : V} {hwa : w ≠ a} {hwb : w ≠ b} :
    (triProj w a b hwa hwb b).val = w := by
  simp [triProj]

lemma triProj_adj_or_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w a b x y : V}
    (hwa : w ≠ a) (hwb : w ≠ b) (hxw : x ≠ w) (hyw : y ≠ w)
    (hNw : ∀ z, G.Adj w z → z = a ∨ z = b)
    (hNa : ∀ z, G.Adj a z → z = w ∨ z = b ∨ z = x)
    (hNb : ∀ z, G.Adj b z → z = w ∨ z = a ∨ z = y)
    {u v : V} (huv : G.Adj u v) :
    triProj w a b hwa hwb u = triProj w a b hwa hwb v ∨
      (contractTri233 G w a b x y hxw hyw).Adj
        (triProj w a b hwa hwb u) (triProj w a b hwa hwb v) := by
  by_cases hu : u ≠ a ∧ u ≠ b
  · have hpu : (triProj w a b hwa hwb u).val = u := triProj_val_of_ne hu
    by_cases hv : v ≠ a ∧ v ≠ b
    · have hpv : (triProj w a b hwa hwb v).val = v := triProj_val_of_ne hv
      by_cases huw : u = w
      · subst huw
        rcases hNw v huv with h | h
        · exact absurd h hv.1
        · exact absurd h hv.2
      · by_cases hvw : v = w
        · subst hvw
          rcases hNw u huv.symm with h | h
          · exact absurd h hu.1
          · exact absurd h hu.2
        · exact Or.inr (Or.inl ⟨hpu.symm ▸ huw, hpv.symm ▸ hvw, by rw [hpu, hpv]; exact huv⟩)
    · have hv_ab : v = a ∨ v = b := by tauto
      rcases hv_ab with hveq | hveq
      · have hpv : (triProj w a b hwa hwb v).val = w := hveq ▸ triProj_val_a
        rcases hNa u (hveq ▸ huv.symm) with h | h | h
        · exact Or.inl (Subtype.ext (hpu.trans (h.trans hpv.symm)))
        · exact absurd h hu.2
        · exact Or.inr (Or.inr (Or.inr ⟨hpv, Or.inl (hpu.trans h)⟩))
      · have hpv : (triProj w a b hwa hwb v).val = w := hveq ▸ triProj_val_b
        rcases hNb u (hveq ▸ huv.symm) with h | h | h
        · exact Or.inl (Subtype.ext (hpu.trans (h.trans hpv.symm)))
        · exact absurd h hu.1
        · exact Or.inr (Or.inr (Or.inr ⟨hpv, Or.inr (hpu.trans h)⟩))
  · by_cases hv : v ≠ a ∧ v ≠ b
    · have hpv : (triProj w a b hwa hwb v).val = v := triProj_val_of_ne hv
      have hu_ab : u = a ∨ u = b := by tauto
      rcases hu_ab with hueq | hueq
      · have hpu : (triProj w a b hwa hwb u).val = w := hueq ▸ triProj_val_a
        rcases hNa v (hueq ▸ huv) with h | h | h
        · exact Or.inl (Subtype.ext (hpu.trans (hpv.trans h).symm))
        · exact absurd h hv.2
        · exact Or.inr (Or.inr (Or.inl ⟨hpu, Or.inl (hpv.trans h)⟩))
      · have hpu : (triProj w a b hwa hwb u).val = w := hueq ▸ triProj_val_b
        rcases hNb v (hueq ▸ huv) with h | h | h
        · exact Or.inl (Subtype.ext (hpu.trans (hpv.trans h).symm))
        · exact absurd h hv.1
        · exact Or.inr (Or.inr (Or.inl ⟨hpu, Or.inr (hpv.trans h)⟩))
    · have hu_ab : u = a ∨ u = b := by tauto
      have hv_ab : v = a ∨ v = b := by tauto
      have hpu : (triProj w a b hwa hwb u).val = w :=
        hu_ab.elim (fun h => h ▸ triProj_val_a) (fun h => h ▸ triProj_val_b)
      have hpv : (triProj w a b hwa hwb v).val = w :=
        hv_ab.elim (fun h => h ▸ triProj_val_a) (fun h => h ▸ triProj_val_b)
      exact Or.inl (Subtype.ext (hpu.trans hpv.symm))

/-- Contracting a `{2, 3, 3}`-triangle preserves connectivity. -/
theorem connected_contractTri233 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {w a b x y : V}
    (hwa : w ≠ a) (hwb : w ≠ b) (hxw : x ≠ w) (hyw : y ≠ w)
    (hNw : ∀ z, G.Adj w z → z = a ∨ z = b)
    (hNa : ∀ z, G.Adj a z → z = w ∨ z = b ∨ z = x)
    (hNb : ∀ z, G.Adj b z → z = w ∨ z = a ∨ z = y) :
    (contractTri233 G w a b x y hxw hyw).Connected := by
  let G' := contractTri233 G w a b x y hxw hyw
  have : Nonempty (TriVert a b) := ⟨⟨w, hwa, hwb⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  obtain ⟨p⟩ := hG u.val v.val
  have hwalk : ∀ {s t : V} (q : G.Walk s t),
      G'.Reachable (triProj w a b hwa hwb s) (triProj w a b hwa hwb t) := by
    intro s t q
    induction q with
    | nil => exact Reachable.refl _
    | cons hadj _ ih =>
      rcases triProj_adj_or_eq hwa hwb hxw hyw hNw hNa hNb hadj with heq | hadj'
      · rw [heq]; exact ih
      · exact (Adj.reachable hadj').trans ih
  have hr := hwalk p
  rwa [triProj_val_eq hwa hwb u, triProj_val_eq hwa hwb v] at hr

/-- Contracting a `{2, 3, 3}`-triangle in a 2-connected graph (`|V| ≥ 5`) preserves 2-connectivity. -/
theorem isTwoConnected_contractTri233 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2c : IsTwoConnected G) (hn5 : 5 ≤ Fintype.card V)
    {w a b x y : V} (hwa : w ≠ a) (hwb : w ≠ b) (hab : a ≠ b)
    (hxw : x ≠ w) (hyw : y ≠ w)
    (hNw : ∀ z, G.Adj w z → z = a ∨ z = b)
    (hNa : ∀ z, G.Adj a z → z = w ∨ z = b ∨ z = x)
    (hNb : ∀ z, G.Adj b z → z = w ∨ z = a ∨ z = y) :
    IsTwoConnected (contractTri233 G w a b x y hxw hyw) := by
  let G' := contractTri233 G w a b x y hxw hyw
  have hcard' : 3 ≤ Fintype.card (TriVert a b) := by
    have := card_triVert (V := V) hab; omega
  refine ⟨hcard', connected_contractTri233 h2c.2.1 hwa hwb hxw hyw hNw hNa hNb, ?_⟩
  intro z
  have hne_c : Nonempty ({z}ᶜ : Set (TriVert a b)) := by
    obtain ⟨u, huz⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card (TriVert a b)) z
    exact ⟨⟨u, huz⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  by_cases hzw : z.val = w
  · -- Deleting `w*` from `G'` leaves `G - {w, a, b}`; use a simple path in `G - a`!
    have huw : u.val.val ≠ w := fun h => u.property (Subtype.ext (h.trans hzw.symm))
    have hvw : v.val.val ≠ w := fun h => v.property (Subtype.ext (h.trans hzw.symm))
    obtain ⟨p0⟩ := h2c.2.2 a ⟨u.val.val, u.val.property.1⟩ ⟨v.val.val, v.val.property.1⟩
    let p := p0.toPath.val
    have hp_nd : p.support.Nodup := p0.toPath.property.support_nodup
    -- No vertex of `p` can lie in `{w, b}` (since in `G - a`, `{w, b}` only touches `y`)!
    have hno_wb : ∀ s ∈ p.support, s.val ≠ w ∧ s.val ≠ b := by
      -- Prove by contradiction: pick the first index `i` where `(p.getVert i).val ∈ {w, b}`
      intro s hs
      by_contra hbad
      -- Actually, any vertex in `{w, b}` on a simple path starting/ending outside `{w, b}`
      -- must have TWO distinct neighbors on the path, or... wait: `w` has only neighbor `b` in `G-a`,
      -- so `w` cannot be internal; hence `p` cannot visit `w` at all; and `b` has only `{w, y}` in
      -- `G-a`, so if `p` never visits `w`, `b` has only neighbor `y` in `p`, so `b` cannot be internal!
      have hno_w : ∀ t ∈ p.support, t.val ≠ w := by
        intro t ht htw
        have htu : t ≠ ⟨u.val.val, u.val.property.1⟩ := fun h => huw (congrArg Subtype.val h ▸ htw)
        have htv : t ≠ ⟨v.val.val, v.val.property.1⟩ := fun h => hvw (congrArg Subtype.val h ▸ htw)
        -- `t` is an internal vertex of simple path `p`, so it has two distinct neighbors in `G - a`
        obtain ⟨q1, q2, hq12, h1, h2⟩ : ∃ q1 q2 : ({a}ᶜ : Set V), q1 ≠ q2 ∧
            (G.induce ({a}ᶜ : Set V)).Adj q1 t ∧ (G.induce ({a}ᶜ : Set V)).Adj q2 t := by
          -- Split `p` at `t`
          let p1 := p.takeUntil t ht
          let p2 := p.dropUntil t ht
          cases hr1 : p1.reverse with
          | nil =>
            exfalso
            have := congrArg Walk.length hr1
            simp only [Walk.length_reverse, Walk.length_nil] at this
            exact htu (Walk.eq_of_length_eq_zero this).symm
          | @cons _ q1 _ hadj1 rest1 =>
            cases hr2 : p2 with
            | nil =>
              exfalso
              have := congrArg Walk.length hr2
              simp only [Walk.length_nil] at this
              exact htv (Walk.eq_of_length_eq_zero this)
            | @cons _ q2 _ hadj2 rest2 =>
              refine ⟨q1, q2, ?_, hadj1.symm, hadj2.symm⟩
              intro hqeq; subst hqeq
              -- `q1` is in `p1.support` (before `t`) and in `p2.support.tail` (after `t`),
              -- contradicting `p.support.Nodup`!
              have hcat : p1.append p2 = p := Walk.take_spec p ht
              have hnd' : (p1.append p2).support.Nodup := hcat.symm ▸ hp_nd
              rw [Walk.support_append] at hnd'
              have hq1_tail : q1 ∈ p2.support.tail := by
                rw [hr2, Walk.support_cons, List.tail_cons]
                exact Walk.start_mem_support rest2
              have hq1_p1 : q1 ∈ p1.support := by
                have hmem : q1 ∈ p1.reverse.support := by
                  rw [hr1, Walk.support_cons]
                  exact List.mem_cons_of_mem _ (Walk.start_mem_support rest1)
                rwa [Walk.support_reverse, List.mem_reverse] at hmem
              have hdisj := List.nodup_append.mp hnd'
              exact hdisj.2.2 q1 hq1_p1 q1 hq1_tail rfl
        have hq1_b : q1.val = b := by
          rcases hNw q1.val (htw ▸ h1.symm) with h | h
          · exact absurd h q1.property
          · exact h
        have hq2_b : q2.val = b := by
          rcases hNw q2.val (htw ▸ h2.symm) with h | h
          · exact absurd h q2.property
          · exact h
        exact hq12 (Subtype.ext (hq1_b.trans hq2_b.symm))
      have hsb : s.val = b := by
        have hsw := hno_w s hs
        tauto
      have hsu : s ≠ ⟨u.val.val, u.val.property.1⟩ := fun h => u.val.property.2 (congrArg Subtype.val h ▸ hsb)
      have hsv : s ≠ ⟨v.val.val, v.val.property.1⟩ := fun h => v.val.property.2 (congrArg Subtype.val h ▸ hsb)
      -- `s` (= `b`) is an internal vertex of simple path `p`, so it has two distinct neighbors in `p.support`
      let p1 := p.takeUntil s hs
      let p2 := p.dropUntil s hs
      cases hr1 : p1.reverse with
      | nil =>
        exfalso
        have := congrArg Walk.length hr1
        simp only [Walk.length_reverse, Walk.length_nil] at this
        exact hsu (Walk.eq_of_length_eq_zero this).symm
      | @cons _ q1 _ hadj1 rest1 =>
        cases hr2 : p2 with
        | nil =>
          exfalso
          have := congrArg Walk.length hr2
          simp only [Walk.length_nil] at this
          exact hsv (Walk.eq_of_length_eq_zero this)
        | @cons _ q2 _ hadj2 rest2 =>
          have hq1_mem : q1 ∈ p.support := by
            have h1 : q1 ∈ p1.support := by
              have hm : q1 ∈ p1.reverse.support := by
                rw [hr1, Walk.support_cons]
                exact List.mem_cons_of_mem _ (Walk.start_mem_support rest1)
              rwa [Walk.support_reverse, List.mem_reverse] at hm
            exact Walk.support_takeUntil_subset_support p hs h1
          have hq2_mem : q2 ∈ p.support := by
            have h2 : q2 ∈ p2.support := by
              rw [hr2, Walk.support_cons]
              exact List.mem_cons_of_mem _ (Walk.start_mem_support rest2)
            exact Walk.support_dropUntil_subset_support p hs h2
          have hq1_y : q1.val = y := by
            rcases hNb q1.val (hsb ▸ hadj1) with h | h | h
            · exact absurd h (hno_w q1 hq1_mem)
            · exact absurd h q1.property
            · exact h
          have hq2_y : q2.val = y := by
            rcases hNb q2.val (hsb ▸ hadj2) with h | h | h
            · exact absurd h (hno_w q2 hq2_mem)
            · exact absurd h q2.property
            · exact h
          have hq12 : q1 = q2 := Subtype.ext (hq1_y.trans hq2_y.symm)
          subst hq12
          have hcat : p1.append p2 = p := Walk.take_spec p hs
          have hnd' : (p1.append p2).support.Nodup := hcat.symm ▸ hp_nd
          rw [Walk.support_append] at hnd'
          have hq1_tail : q1 ∈ p2.support.tail := by
            rw [hr2, Walk.support_cons, List.tail_cons]
            exact Walk.start_mem_support rest2
          have hq1_p1 : q1 ∈ p1.support := by
            have hm : q1 ∈ p1.reverse.support := by
              rw [hr1, Walk.support_cons]
              exact List.mem_cons_of_mem _ (Walk.start_mem_support rest1)
            rwa [Walk.support_reverse, List.mem_reverse] at hm
          exact (List.nodup_append.mp hnd').2.2 q1 hq1_p1 q1 hq1_tail rfl
    -- Lift `p` directly into `G'.induce {z}ᶜ`!
    have hwalk : ∀ {s t : ({a}ᶜ : Set V)} (q : (G.induce ({a}ᶜ : Set V)).Walk s t),
        (∀ r ∈ q.support, r.val ≠ w ∧ r.val ≠ b) →
        ∀ (hs : s.val ≠ w ∧ s.val ≠ b) (ht : t.val ≠ w ∧ t.val ≠ b),
          (G'.induce ({z}ᶜ : Set (TriVert a b))).Reachable
            ⟨⟨s.val, s.property, hs.2⟩, fun h => hs.1 (congrArg Subtype.val h |>.trans hzw)⟩
            ⟨⟨t.val, t.property, ht.2⟩, fun h => ht.1 (congrArg Subtype.val h |>.trans hzw)⟩ := by
      intro s t q
      induction q with
      | nil => intro _ _ _; exact Reachable.refl _
      | @cons s r t hadj q' ih =>
        intro hall hs ht
        have hr : r.val ≠ w ∧ r.val ≠ b := hall r (by simp)
        have hadj' : (G'.induce ({z}ᶜ : Set (TriVert a b))).Adj
            ⟨⟨s.val, s.property, hs.2⟩, fun h => hs.1 (congrArg Subtype.val h |>.trans hzw)⟩
            ⟨⟨r.val, r.property, hr.2⟩, fun h => hr.1 (congrArg Subtype.val h |>.trans hzw)⟩ :=
          Or.inl ⟨hs.1, hr.1, hadj⟩
        exact (Adj.reachable hadj').trans
          (ih (fun o ho => hall o (List.mem_cons_of_mem _ ho)) hr ht)
    exact hwalk p hno_wb ⟨huw, u.val.property.2⟩ ⟨hvw, v.val.property.2⟩
  · -- Deleting `z ≠ w*` from `G'`: push a walk in `G - z.val` along `triProj`!
    have hzu : u.val.val ≠ z.val := fun h => u.property (Subtype.ext h)
    have hzv : v.val.val ≠ z.val := fun h => v.property (Subtype.ext h)
    obtain ⟨p⟩ := h2c.2.2 z.val ⟨u.val.val, hzu⟩ ⟨v.val.val, hzv⟩
    have hproj_ne : ∀ r : ({z.val}ᶜ : Set V), triProj w a b hwa hwb r.val ≠ z := by
      intro r h
      unfold triProj at h
      split_ifs at h with hr
      · exact r.property (congrArg Subtype.val h)
      · exact hzw (congrArg Subtype.val h).symm
    have hwalk : ∀ {s t : ({z.val}ᶜ : Set V)} (q : (G.induce ({z.val}ᶜ : Set V)).Walk s t),
        (G'.induce ({z}ᶜ : Set (TriVert a b))).Reachable
          ⟨triProj w a b hwa hwb s.val, hproj_ne s⟩
          ⟨triProj w a b hwa hwb t.val, hproj_ne t⟩ := by
      intro s t q
      induction q with
      | nil => exact Reachable.refl _
      | @cons s r t hadj q' ih =>
        rcases triProj_adj_or_eq hwa hwb hxw hyw hNw hNa hNb hadj with heq | hadj'
        · have hsub : (⟨triProj w a b hwa hwb s.val, hproj_ne s⟩ : ({z}ᶜ : Set (TriVert a b))) =
              ⟨triProj w a b hwa hwb r.val, hproj_ne r⟩ := Subtype.ext heq
          rw [hsub]; exact ih
        · exact (Adj.reachable (show (G'.induce ({z}ᶜ : Set (TriVert a b))).Adj
              ⟨triProj w a b hwa hwb s.val, hproj_ne s⟩
              ⟨triProj w a b hwa hwb r.val, hproj_ne r⟩ from hadj')).trans ih
    have hr := hwalk p
    have hu_eq : (⟨triProj w a b hwa hwb u.val.val, hproj_ne ⟨u.val.val, hzu⟩⟩ :
        ({z}ᶜ : Set (TriVert a b))) = u := Subtype.ext (triProj_val_eq hwa hwb u.val)
    have hv_eq : (⟨triProj w a b hwa hwb v.val.val, hproj_ne ⟨v.val.val, hzv⟩⟩ :
        ({z}ᶜ : Set (TriVert a b))) = v := Subtype.ext (triProj_val_eq hwa hwb v.val)
    rwa [hu_eq, hv_eq] at hr

/-- Vertex degrees are IDENTICAL after contracting a `{2, 3, 3}`-triangle (`x ≠ y`). -/
lemma degree_contractTri233 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {w a b x y : V} (hwa : G.Adj w a) (hwb : G.Adj w b) (hab : a ≠ b)
    (hax : G.Adj a x) (hby : G.Adj b y)
    (hxw : x ≠ w) (hyw : y ≠ w) (hxy : x ≠ y)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hNw : ∀ z, G.Adj w z → z = a ∨ z = b)
    (hNa : ∀ z, G.Adj a z → z = w ∨ z = b ∨ z = x)
    (hNb : ∀ z, G.Adj b z → z = w ∨ z = a ∨ z = y)
    (u : TriVert a b) :
    letI := Classical.decRel (contractTri233 G w a b x y hxw hyw).Adj
    (contractTri233 G w a b x y hxw hyw).degree u = G.degree u.val := by
  classical
  let G' := contractTri233 G w a b x y hxw hyw
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  by_cases huw : u.val = w
  · have hN1 : G'.neighborFinset u = {⟨x, hxa, hxb⟩, ⟨y, hya, hyb⟩} := by
      ext v
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hv
        rcases hv with ⟨huw', _, _⟩ | ⟨_, hx | hy⟩ | ⟨_, hx | hy⟩
        · exact absurd huw huw'
        · left; exact Subtype.ext hx
        · right; exact Subtype.ext hy
        · exact absurd (huw.symm.trans hx).symm hxw
        · exact absurd (huw.symm.trans hy).symm hyw
      · rintro (rfl | rfl)
        · exact Or.inr (Or.inl ⟨huw, Or.inl rfl⟩)
        · exact Or.inr (Or.inl ⟨huw, Or.inr rfl⟩)
    have hN2 : G.neighborFinset u.val = {a, b} := by
      ext z
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, huw]
      exact ⟨hNw z, fun h => h.elim (fun h => h ▸ hwa) (fun h => h ▸ hwb)⟩
    rw [hN1, hN2, Finset.card_pair (fun h => hxy (congrArg Subtype.val h)), Finset.card_pair hab]
  · -- `u.val ∉ {w, a, b}`: explicit bijection `G'.neighborFinset u ≃ G.neighborFinset u.val`!
    -- Send `w* ↦ a` if `u.val = x`, `w* ↦ b` if `u.val = y`, and `v ↦ v.val` otherwise!
    let f : TriVert a b → V := fun v =>
      if v.val = w then (if u.val = x then a else b) else v.val
    refine Finset.card_bij (fun v _ => f v) ?_ ?_ ?_
    · intro v hv
      rw [mem_neighborFinset] at hv ⊢
      rcases hv with ⟨_, hvw, huv⟩ | ⟨huw', _⟩ | ⟨hvw, hux | huy⟩
      · simp only [f, hvw, ↓reduceIte]; exact huv
      · exact absurd huw' huw
      · simp only [f, hvw, hux, ↓reduceIte]; exact hax.symm
      · have hux : u.val ≠ x := fun h => hxy (h.symm.trans huy)
        simp only [f, hvw, hux, ↓reduceIte]; rw [huy]; exact hby.symm
    · intro v₁ hv₁ v₂ hv₂ hfeq
      rw [mem_neighborFinset] at hv₁ hv₂
      by_cases h1 : v₁.val = w <;> by_cases h2 : v₂.val = w
      · exact Subtype.ext (h1.trans h2.symm)
      · exfalso
        simp only [f, h1, h2, ↓reduceIte] at hfeq
        split_ifs at hfeq
        · exact v₂.property.1 hfeq.symm
        · exact v₂.property.2 hfeq.symm
      · exfalso
        simp only [f, h1, h2, ↓reduceIte] at hfeq
        split_ifs at hfeq
        · exact v₁.property.1 hfeq
        · exact v₁.property.2 hfeq
      · simp only [f, h1, h2, ↓reduceIte] at hfeq
        exact Subtype.ext hfeq
    · intro z hz
      rw [mem_neighborFinset] at hz
      by_cases hza : z = a
      · subst hza
        have hux : u.val = x := by
          rcases hNa u.val hz.symm with h | h | h
          · exact absurd h huw
          · exact absurd h u.property.2
          · exact h
        refine ⟨⟨w, hwa.ne, hwb.ne⟩, ?_, ?_⟩
        · rw [mem_neighborFinset]; exact Or.inr (Or.inr ⟨rfl, Or.inl hux⟩)
        · simp [f, hux]
      · by_cases hzb : z = b
        · subst hzb
          have huy : u.val = y := by
            rcases hNb u.val hz.symm with h | h | h
            · exact absurd h huw
            · exact absurd h u.property.1
            · exact h
          have hux : u.val ≠ x := fun h => hxy (h.symm.trans huy)
          refine ⟨⟨w, hwa.ne, hwb.ne⟩, ?_, ?_⟩
          · rw [mem_neighborFinset]; exact Or.inr (Or.inr ⟨rfl, Or.inr huy⟩)
          · simp [f, hux]
        · have hzw : z ≠ w := by
            intro h; subst h
            rcases hNw u.val hz.symm with h1 | h2
            · exact u.property.1 h1
            · exact u.property.2 h2
          refine ⟨⟨z, hza, hzb⟩, ?_, ?_⟩
          · rw [mem_neighborFinset]; exact Or.inl ⟨huw, hzw, hz⟩
          · simp [f, hzw]

/-! ## 2. Exact `PathPiece` Lifts & Unconditional `PTree` Closure for `{2, 3, 3}`-Triangles -/

/-- Lift a walk in `contractTri233 G w a b x y` avoiding `w*` directly into `G`. -/
def liftWalkAvoidingW {V : Type*} {G : SimpleGraph V} {w a b x y : V}
    (hwa : w ≠ a) (hwb : w ≠ b) {hxw : x ≠ w} {hyw : y ≠ w} :
    ∀ {u v : TriVert a b} (p : (contractTri233 G w a b x y hxw hyw).Walk u v),
      (⟨w, hwa, hwb⟩ : TriVert a b) ∉ p.support → G.Walk u.val v.val
  | _, _, Walk.nil, _ => Walk.nil
  | u, _, Walk.cons (v := r) h p', hnot =>
    have huw : u.val ≠ w := fun heq => hnot (by
      rw [Walk.support_cons, show (⟨w, hwa, hwb⟩ : TriVert a b) = u from Subtype.ext heq.symm]
      exact List.mem_cons_self)
    have hnot' : (⟨w, hwa, hwb⟩ : TriVert a b) ∉ p'.support :=
      fun hm => hnot (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hm)
    have hrw : r.val ≠ w := fun heq => hnot' (by
      have hsm := Walk.start_mem_support p'
      exact (Subtype.ext heq.symm : (⟨w, hwa, hwb⟩ : TriVert a b) = r) ▸ hsm)
    have hadj : G.Adj u.val r.val := by
      rcases h with ⟨_, _, hadj⟩ | ⟨hu, _⟩ | ⟨hr, _⟩
      · exact hadj
      · exact absurd hu huw
      · exact absurd hr hrw
    Walk.cons hadj (liftWalkAvoidingW hwa hwb p' hnot')

lemma liftWalkAvoidingW_support {V : Type*} {G : SimpleGraph V} {w a b x y : V}
    (hwa : w ≠ a) (hwb : w ≠ b) {hxw : x ≠ w} {hyw : y ≠ w} :
    ∀ {u v : TriVert a b} (p : (contractTri233 G w a b x y hxw hyw).Walk u v)
      (hnot : (⟨w, hwa, hwb⟩ : TriVert a b) ∉ p.support),
      (liftWalkAvoidingW hwa hwb p hnot).support = p.support.map Subtype.val
  | _, _, Walk.nil, _ => rfl
  | _, _, Walk.cons _ p', hnot => by
    simp only [liftWalkAvoidingW, Walk.support_cons, List.map_cons]
    congr 1
    exact liftWalkAvoidingW_support hwa hwb p' _

lemma liftWalkAvoidingW_edges {V : Type*} {G : SimpleGraph V} {w a b x y : V}
    (hwa : w ≠ a) (hwb : w ≠ b) {hxw : x ≠ w} {hyw : y ≠ w} :
    ∀ {u v : TriVert a b} (p : (contractTri233 G w a b x y hxw hyw).Walk u v)
      (hnot : (⟨w, hwa, hwb⟩ : TriVert a b) ∉ p.support),
      (liftWalkAvoidingW hwa hwb p hnot).edges = p.edges.map (Sym2.map Subtype.val)
  | _, _, Walk.nil, _ => rfl
  | _, _, Walk.cons _ p', hnot => by
    simp only [liftWalkAvoidingW, Walk.edges_cons, List.map_cons, Sym2.map_mk]
    congr 1
    exact liftWalkAvoidingW_edges hwa hwb p' _

lemma liftWalkAvoidingW_isPath {V : Type*} {G : SimpleGraph V} {w a b x y : V}
    (hwa : w ≠ a) (hwb : w ≠ b) {hxw : x ≠ w} {hyw : y ≠ w}
    {u v : TriVert a b} {p : (contractTri233 G w a b x y hxw hyw).Walk u v}
    (hp : p.IsPath) (hnot : (⟨w, hwa, hwb⟩ : TriVert a b) ∉ p.support) :
    (liftWalkAvoidingW hwa hwb p hnot).IsPath := by
  rw [Walk.isPath_def, liftWalkAvoidingW_support]
  exact hp.support_nodup.map Subtype.val_injective

lemma liftWalkAvoidingW_edgeSet {V : Type*} {G : SimpleGraph V} {w a b x y : V}
    (hwa : w ≠ a) (hwb : w ≠ b) {hxw : x ≠ w} {hyw : y ≠ w}
    {u v : TriVert a b} (p : (contractTri233 G w a b x y hxw hyw).Walk u v)
    (hnot : (⟨w, hwa, hwb⟩ : TriVert a b) ∉ p.support) :
    (liftWalkAvoidingW hwa hwb p hnot).toSubgraph.edgeSet =
      Sym2.map Subtype.val '' p.toSubgraph.edgeSet := by
  ext e
  simp only [Walk.mem_edges_toSubgraph, Set.mem_image, liftWalkAvoidingW_edges, List.mem_map]

lemma liftWalkAvoidingW_notMem_wab {V : Type*} {G : SimpleGraph V} {w a b x y : V}
    (hwa : w ≠ a) (hwb : w ≠ b) {hxw : x ≠ w} {hyw : y ≠ w}
    {u v : TriVert a b} (p : (contractTri233 G w a b x y hxw hyw).Walk u v)
    (hnot : (⟨w, hwa, hwb⟩ : TriVert a b) ∉ p.support) :
    w ∉ (liftWalkAvoidingW hwa hwb p hnot).support ∧
    a ∉ (liftWalkAvoidingW hwa hwb p hnot).support ∧
    b ∉ (liftWalkAvoidingW hwa hwb p hnot).support := by
  rw [liftWalkAvoidingW_support]
  refine ⟨?_, ?_, ?_⟩
  · intro hm; rcases List.mem_map.mp hm with ⟨z, hz, hzw⟩
    exact hnot ((Subtype.ext hzw.symm : (⟨w, hwa, hwb⟩ : TriVert a b) = z) ▸ hz)
  · intro hm; rcases List.mem_map.mp hm with ⟨z, _, hza⟩
    exact z.property.1 hza
  · intro hm; rcases List.mem_map.mp hm with ⟨z, _, hzb⟩
    exact z.property.2 hzb

/-- Lift a list of `PathPiece`s in `contractTri233` avoiding `w*` into `G`. -/
def liftListAvoidingW {V : Type*} {G : SimpleGraph V} {w a b x y : V}
    (hwa : w ≠ a) (hwb : w ≠ b) {hxw : x ≠ w} {hyw : y ≠ w} :
    ∀ (L : List (PathPiece (contractTri233 G w a b x y hxw hyw))),
      (∀ P ∈ L, (⟨w, hwa, hwb⟩ : TriVert a b) ∉ P.walk.support) → List (PathPiece G)
  | [], _ => []
  | P :: L', hall =>
    let hP := hall P List.mem_cons_self
    let hL' := fun Q hQ => hall Q (List.mem_cons_of_mem _ hQ)
    ⟨P.fst.val, P.snd.val, liftWalkAvoidingW hwa hwb P.walk hP,
      liftWalkAvoidingW_isPath hwa hwb P.isPath hP, fun h => P.ne_ends (Subtype.ext h)⟩ ::
      liftListAvoidingW hwa hwb L' hL'

lemma liftListAvoidingW_length {V : Type*} {G : SimpleGraph V} {w a b x y : V}
    (hwa : w ≠ a) (hwb : w ≠ b) {hxw : x ≠ w} {hyw : y ≠ w} :
    ∀ (L : List (PathPiece (contractTri233 G w a b x y hxw hyw)))
      (hall : ∀ P ∈ L, (⟨w, hwa, hwb⟩ : TriVert a b) ∉ P.walk.support),
      (liftListAvoidingW hwa hwb L hall).length = L.length
  | [], _ => rfl
  | _ :: L', hall => by
    simp only [liftListAvoidingW, List.length_cons]
    congr 1
    exact liftListAvoidingW_length hwa hwb L' _

lemma liftListAvoidingW_edgeUnion {V : Type*} {G : SimpleGraph V} {w a b x y : V}
    (hwa : w ≠ a) (hwb : w ≠ b) {hxw : x ≠ w} {hyw : y ≠ w} :
    ∀ (L : List (PathPiece (contractTri233 G w a b x y hxw hyw)))
      (hall : ∀ P ∈ L, (⟨w, hwa, hwb⟩ : TriVert a b) ∉ P.walk.support),
      edgeUnion (liftListAvoidingW hwa hwb L hall) = Sym2.map Subtype.val '' edgeUnion L
  | [], _ => by simp [liftListAvoidingW, edgeUnion_nil]
  | P :: L', hall => by
    rw [liftListAvoidingW, edgeUnion_cons, edgeUnion_cons, Set.image_union,
      liftWalkAvoidingW_edgeSet, liftListAvoidingW_edgeUnion hwa hwb L']

lemma liftListAvoidingW_pairwise {V : Type*} {G : SimpleGraph V} {w a b x y : V}
    (hwa : w ≠ a) (hwb : w ≠ b) {hxw : x ≠ w} {hyw : y ≠ w} :
    ∀ (L : List (PathPiece (contractTri233 G w a b x y hxw hyw)))
      (hall : ∀ P ∈ L, (⟨w, hwa, hwb⟩ : TriVert a b) ∉ P.walk.support),
      PairwiseEdgeDisj L → PairwiseEdgeDisj (liftListAvoidingW hwa hwb L hall)
  | [], _, _ => List.Pairwise.nil
  | P :: L', hall, hpd => by
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
    rw [liftListAvoidingW, PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨?_, liftListAvoidingW_pairwise hwa hwb L' _ hpd.2⟩
    intro Q hQ
    have hmem_map : ∀ (M : List (PathPiece (contractTri233 G w a b x y hxw hyw)))
        (hm : ∀ R ∈ M, (⟨w, hwa, hwb⟩ : TriVert a b) ∉ R.walk.support),
        ∀ R' ∈ liftListAvoidingW hwa hwb M hm,
          ∃ R ∈ M, R'.walk.toSubgraph.edgeSet = Sym2.map Subtype.val '' R.walk.toSubgraph.edgeSet := by
      intro M; induction M with
      | nil => intro _ _ h; cases h
      | cons A M' ih =>
        intro hm R' hR'
        rcases List.mem_cons.mp hR' with rfl | hR'M
        · exact ⟨A, List.mem_cons_self, liftWalkAvoidingW_edgeSet hwa hwb A.walk _⟩
        · obtain ⟨R, hRM, hReq⟩ := ih _ R' hR'M
          exact ⟨R, List.mem_cons_of_mem _ hRM, hReq⟩
    obtain ⟨R, hRL', hReq⟩ := hmem_map L' _ Q hQ
    change Disjoint (liftWalkAvoidingW hwa hwb P.walk _).toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet
    rw [liftWalkAvoidingW_edgeSet, hReq]
    exact (Set.disjoint_image_iff (Sym2.map.injective Subtype.val_injective)).mpr (hpd.1 R hRL')

lemma liftListAvoidingW_endCount_val {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w a b x y : V} (hwa : w ≠ a) (hwb : w ≠ b) {hxw : x ≠ w} {hyw : y ≠ w} :
    ∀ (L : List (PathPiece (contractTri233 G w a b x y hxw hyw)))
      (hall : ∀ P ∈ L, (⟨w, hwa, hwb⟩ : TriVert a b) ∉ P.walk.support) (z : TriVert a b),
      endCount (liftListAvoidingW hwa hwb L hall) z.val = endCount L z
  | [], _, _ => by simp [liftListAvoidingW, endCount_nil]
  | P :: L', hall, z => by
    rw [liftListAvoidingW, endCount_cons, endCount_cons, liftListAvoidingW_endCount_val hwa hwb L' _ z]
    have h1 : (z.val = P.fst.val ∨ z.val = P.snd.val) ↔ (z = P.fst ∨ z = P.snd) := by
      simp [Subtype.ext_iff]
    simp [h1]

lemma liftListAvoidingW_endCount_wab {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w a b x y : V} (hwa : w ≠ a) (hwb : w ≠ b) {hxw : x ≠ w} {hyw : y ≠ w} :
    ∀ (L : List (PathPiece (contractTri233 G w a b x y hxw hyw)))
      (hall : ∀ P ∈ L, (⟨w, hwa, hwb⟩ : TriVert a b) ∉ P.walk.support),
      endCount (liftListAvoidingW hwa hwb L hall) w = 0 ∧
      endCount (liftListAvoidingW hwa hwb L hall) a = 0 ∧
      endCount (liftListAvoidingW hwa hwb L hall) b = 0
  | [], _ => by simp [liftListAvoidingW, endCount_nil]
  | P :: L', hall => by
    have hP := hall P List.mem_cons_self
    have hwf : w ≠ P.fst.val := by
      intro h; apply hP
      rw [show (⟨w, hwa, hwb⟩ : TriVert a b) = P.fst from Subtype.ext h]
      exact Walk.start_mem_support P.walk
    have hws : w ≠ P.snd.val := by
      intro h; apply hP
      rw [show (⟨w, hwa, hwb⟩ : TriVert a b) = P.snd from Subtype.ext h]
      exact Walk.end_mem_support P.walk
    have hrest := liftListAvoidingW_endCount_wab hwa hwb L' (fun Q hQ => hall Q (List.mem_cons_of_mem _ hQ))
    refine ⟨?_, ?_, ?_⟩
    · rw [liftListAvoidingW, endCount_cons, hrest.1]; simp [hwf, hws]
    · rw [liftListAvoidingW, endCount_cons, hrest.2.1]; simp [P.fst.property.1.symm, P.snd.property.1.symm]
    · rw [liftListAvoidingW, endCount_cons, hrest.2.2]; simp [P.fst.property.2.symm, P.snd.property.2.symm]

/-- Helper: every vertex in the support of a non-nil walk has an incident edge in `p.edges`. -/
private lemma exists_edge_incident_of_not_nil {W : Type*} {H : SimpleGraph W} :
    ∀ {u v : W} (p : H.Walk u v), p.length ≠ 0 → ∀ {z : W}, z ∈ p.support →
      ∃ r : W, s(z, r) ∈ p.edges
  | _, _, Walk.nil, hlen, _, _ => absurd rfl hlen
  | u, _, Walk.cons (v := b) _ p', _, z, hz => by
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ⟨b, by rw [Walk.edges_cons]; exact List.mem_cons_self⟩
    · cases p' with
      | nil =>
        rw [Walk.support_nil, List.mem_singleton] at hz'
        subst hz'
        exact ⟨u, by rw [Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self⟩
      | @cons _ c _ hadj2 p'' =>
        obtain ⟨r, hr⟩ := exists_edge_incident_of_not_nil (Walk.cons hadj2 p'')
          (by simp) hz'
        exact ⟨r, List.mem_cons_of_mem _ hr⟩

/-- An internal vertex of a simple path has two distinct incident edges in `p.edges`. -/
private lemma exists_two_edges_of_internal' {W : Type*} {H : SimpleGraph W} :
    ∀ {u v : W} (p : H.Walk u v), p.IsPath →
      ∀ {z : W}, z ∈ p.support → z ≠ u → z ≠ v →
        ∃ r₁ r₂ : W, r₁ ≠ r₂ ∧ s(z, r₁) ∈ p.edges ∧ s(z, r₂) ∈ p.edges
  | _, _, Walk.nil, _, _, hz, hzu, _ => by
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact absurd hz hzu
  | u, v, Walk.cons (v := b) h_ub p', hp, z, hz, hzu, hzv => by
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rw [Walk.support_cons, List.mem_cons] at hz
    have hz' : z ∈ p'.support := hz.resolve_left hzu
    by_cases hzb : z = b
    · subst hzb
      cases p' with
      | nil => exact absurd rfl hzv
      | @cons _ c _ h_zc p'' =>
        refine ⟨u, c, ?_, ?_, ?_⟩
        · intro huc; subst huc; exact hnd.1 (by simp)
        · rw [Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self
        · rw [Walk.edges_cons, Walk.edges_cons]
          exact List.mem_cons_of_mem _ List.mem_cons_self
    · obtain ⟨r₁, r₂, hr12, h1, h2⟩ :=
        exists_two_edges_of_internal' p' hp.of_cons hz' hzb hzv
      exact ⟨r₁, r₂, hr12, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- An endpoint of a simple path has ONLY ONE incident edge in the path. -/
private lemma eq_of_mem_edges_start_isPath {W : Type*} {H : SimpleGraph W}
    {u v : W} {p : H.Walk u v} (hp : p.IsPath) {r₁ r₂ : W}
    (h1 : s(u, r₁) ∈ p.edges) (h2 : s(u, r₂) ∈ p.edges) : r₁ = r₂ := by
  cases p with
  | nil => simp at h1
  | @cons _ b _ hadj p' =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    have hget : ∀ {r : W}, s(u, r) ∈ (Walk.cons hadj p').edges → r = b := by
      intro r hr
      rw [Walk.edges_cons, List.mem_cons] at hr
      rcases hr with heq | hmem
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd rfl hadj.ne
      · exact absurd (Walk.fst_mem_support_of_mem_edges p' hmem) hnd.1
    exact (hget h1).trans (hget h2).symm

/-- For `w*` of degree 2 in `contractTri233`, every path decomposition has `endCount L' w* = 0` or `2`. -/
lemma endCount_w_eq_zero_or_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w a b x y : V} (hwa : w ≠ a) (hwb : w ≠ b) {hxw : x ≠ w} {hyw : y ≠ w}
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    {L' : List (PathPiece (contractTri233 G w a b x y hxw hyw))}
    (hDec' : IsPathListDecomp (contractTri233 G w a b x y hxw hyw) L') :
    endCount L' ⟨w, hwa, hwb⟩ = 0 ∨ endCount L' ⟨w, hwa, hwb⟩ = 2 := by
  let G' := contractTri233 G w a b x y hxw hyw
  let w' : TriVert a b := ⟨w, hwa, hwb⟩
  let x' : TriVert a b := ⟨x, hxa, hxb⟩
  let y' : TriVert a b := ⟨y, hya, hyb⟩
  have hwx' : G'.Adj w' x' := Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
  have hwy' : G'.Adj w' y' := Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
  have hN_w' : ∀ z : TriVert a b, G'.Adj w' z → z = x' ∨ z = y' := by
    intro z hz
    rcases hz with ⟨hnw, _, _⟩ | ⟨_, hx | hy⟩ | ⟨_, hwx | hwy⟩
    · exact absurd rfl hnw
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr (Subtype.ext hy)
    · exact absurd hwx.symm hxw
    · exact absurd hwy.symm hyw
  have hmem_x : s(w', x') ∈ edgeUnion L' := by rw [hDec'.2]; exact hwx'
  simp only [edgeUnion, Set.mem_iUnion] at hmem_x
  rcases hmem_x with ⟨P0, hP0, he0⟩
  have hpos_x : 0 < L'.countP (fun P => decide (s(w', x') ∈ P.walk.edges)) :=
    List.countP_pos_iff.mpr ⟨P0, hP0, by simpa [Walk.mem_edges_toSubgraph] using he0⟩
  obtain ⟨Px, L1, hPx_x, _, _, hpd1, hunion1, _, hend1⟩ := extract_piece L' _ hpos_x
  obtain ⟨hpd_L1, hdisj_Px⟩ := hpd1 hDec'.1
  have hPx_ex : s(w', x') ∈ Px.walk.edges := by simpa using hPx_x
  by_cases hPx_ey : s(w', y') ∈ Px.walk.edges
  · left
    have hnot_end_Px : ¬ (w' = Px.fst ∨ w' = Px.snd) := by
      rintro (h | h)
      · have := eq_of_mem_edges_start_isPath Px.isPath (h ▸ hPx_ex) (h ▸ hPx_ey)
        exact hxy (congrArg Subtype.val this)
      · have hrev_x : s(w', x') ∈ Px.walk.reverse.edges := by
          rw [Walk.edges_reverse, List.mem_reverse]; exact hPx_ex
        have hrev_y : s(w', y') ∈ Px.walk.reverse.edges := by
          rw [Walk.edges_reverse, List.mem_reverse]; exact hPx_ey
        have := eq_of_mem_edges_start_isPath Px.isPath.reverse (h ▸ hrev_x) (h ▸ hrev_y)
        exact hxy (congrArg Subtype.val this)
    have hL1_zero : endCount L1 w' = 0 := by
      rw [endCount, List.countP_eq_zero]
      intro Q hQL1 hQend
      have hw_supp : w' ∈ Q.walk.support := by
        rcases of_decide_eq_true hQend with h | h
        · rw [h]; exact Walk.start_mem_support Q.walk
        · rw [h]; exact Walk.end_mem_support Q.walk
      have hlen : Q.walk.length ≠ 0 := fun h => Q.ne_ends (Walk.eq_of_length_eq_zero h)
      obtain ⟨r, hr⟩ := exists_edge_incident_of_not_nil Q.walk hlen hw_supp
      have hrG' : G'.Adj w' r := Walk.adj_of_mem_edges Q.walk hr
      have hrU : s(w', r) ∈ edgeUnion L1 :=
        Set.mem_iUnion₂.mpr ⟨Q, hQL1, by rwa [Walk.mem_edges_toSubgraph]⟩
      rw [Set.disjoint_left] at hdisj_Px
      rcases hN_w' r hrG' with rfl | rfl
      · exact hdisj_Px (by rwa [Walk.mem_edges_toSubgraph]) hrU
      · exact hdisj_Px (by rwa [Walk.mem_edges_toSubgraph]) hrU
    have h1 := hend1 w'
    simp only [hnot_end_Px, ↓reduceIte, zero_add, hL1_zero] at h1
    exact h1
  · right
    have hmem_y : s(w', y') ∈ edgeUnion L1 := by
      have hyU : s(w', y') ∈ edgeUnion L' := by rw [hDec'.2]; exact hwy'
      rw [hunion1, Set.mem_union] at hyU
      exact hyU.resolve_left (by rwa [Walk.mem_edges_toSubgraph])
    simp only [edgeUnion, Set.mem_iUnion] at hmem_y
    rcases hmem_y with ⟨P1, hP1, he1⟩
    have hpos_y : 0 < L1.countP (fun P => decide (s(w', y') ∈ P.walk.edges)) :=
      List.countP_pos_iff.mpr ⟨P1, hP1, by simpa [Walk.mem_edges_toSubgraph] using he1⟩
    obtain ⟨Py, Lrest, hPy_y, _, hPyL1, hpd2, hunion2, _, hend2⟩ := extract_piece L1 _ hpos_y
    obtain ⟨_, hdisj_Py⟩ := hpd2 hpd_L1
    have hPy_ey : s(w', y') ∈ Py.walk.edges := by simpa using hPy_y
    have hPy_not_ex : s(w', x') ∉ Py.walk.edges := by
      intro hm
      have hU : s(w', x') ∈ edgeUnion L1 :=
        Set.mem_iUnion₂.mpr ⟨Py, hPyL1, by rwa [Walk.mem_edges_toSubgraph]⟩
      exact Set.disjoint_left.mp hdisj_Px (by rwa [Walk.mem_edges_toSubgraph]) hU
    have hPx_end : w' = Px.fst ∨ w' = Px.snd := by
      by_contra hnot
      push Not at hnot
      have hw_supp : w' ∈ Px.walk.support := Walk.fst_mem_support_of_mem_edges Px.walk hPx_ex
      obtain ⟨r₁, r₂, hr12, hr1, hr2⟩ :=
        exists_two_edges_of_internal' Px.walk Px.isPath hw_supp hnot.1 hnot.2
      rcases hN_w' r₁ (Walk.adj_of_mem_edges Px.walk hr1) with rfl | rfl <;>
        rcases hN_w' r₂ (Walk.adj_of_mem_edges Px.walk hr2) with rfl | rfl
      · exact hr12 rfl
      · exact hPx_ey hr2
      · exact hPx_ey hr1
      · exact hr12 rfl
    have hPy_end : w' = Py.fst ∨ w' = Py.snd := by
      by_contra hnot
      push Not at hnot
      have hw_supp : w' ∈ Py.walk.support := Walk.fst_mem_support_of_mem_edges Py.walk hPy_ey
      obtain ⟨r₁, r₂, hr12, hr1, hr2⟩ :=
        exists_two_edges_of_internal' Py.walk Py.isPath hw_supp hnot.1 hnot.2
      rcases hN_w' r₁ (Walk.adj_of_mem_edges Py.walk hr1) with rfl | rfl <;>
        rcases hN_w' r₂ (Walk.adj_of_mem_edges Py.walk hr2) with rfl | rfl
      · exact hr12 rfl
      · exact hPy_not_ex hr1
      · exact hPy_not_ex hr2
      · exact hr12 rfl
    have hLrest_zero : endCount Lrest w' = 0 := by
      rw [endCount, List.countP_eq_zero]
      intro Q hQL hQend
      have hw_supp : w' ∈ Q.walk.support := by
        rcases of_decide_eq_true hQend with h | h
        · rw [h]; exact Walk.start_mem_support Q.walk
        · rw [h]; exact Walk.end_mem_support Q.walk
      have hlen : Q.walk.length ≠ 0 := fun h => Q.ne_ends (Walk.eq_of_length_eq_zero h)
      obtain ⟨r, hr⟩ := exists_edge_incident_of_not_nil Q.walk hlen hw_supp
      have hrG' : G'.Adj w' r := Walk.adj_of_mem_edges Q.walk hr
      have hrU : s(w', r) ∈ edgeUnion Lrest :=
        Set.mem_iUnion₂.mpr ⟨Q, hQL, by rwa [Walk.mem_edges_toSubgraph]⟩
      rcases hN_w' r hrG' with rfl | rfl
      · exact Set.disjoint_left.mp hdisj_Px (by rwa [Walk.mem_edges_toSubgraph])
          (by rw [hunion2]; exact Or.inr hrU)
      · exact Set.disjoint_left.mp hdisj_Py (by rwa [Walk.mem_edges_toSubgraph]) hrU
    have h1 := hend1 w'
    have h2 := hend2 w'
    simp only [hPx_end, hPy_end, ↓reduceIte, hLrest_zero, add_zero] at h1 h2
    exact h1.trans (by rw [h2])

/-- Given `IsPathListDecomp G' L'` with `endCount L' w* = 2`, peel off the two paths ending at `w*`
and split off their terminal edges `s(w*, x*)` and `s(w*, y*)`. -/
private lemma peel_two_at_w {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w a b x y : V} (hwa : w ≠ a) (hwb : w ≠ b) {hxw : x ≠ w} {hyw : y ≠ w}
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    {L' : List (PathPiece (contractTri233 G w a b x y hxw hyw))}
    (hDec' : IsPathListDecomp (contractTri233 G w a b x y hxw hyw) L')
    (hew2 : endCount L' ⟨w, hwa, hwb⟩ = 2) :
    let G' := contractTri233 G w a b x y hxw hyw
    let w' : TriVert a b := ⟨w, hwa, hwb⟩
    let x' : TriVert a b := ⟨x, hxa, hxb⟩
    let y' : TriVert a b := ⟨y, hya, hyb⟩
    ∃ (u v : TriVert a b) (px0 : G'.Walk u x') (py0 : G'.Walk y' v) (Lrest : List (PathPiece G')),
      px0.IsPath ∧ w' ∉ px0.support ∧
      py0.IsPath ∧ w' ∉ py0.support ∧
      (∀ Q ∈ Lrest, w' ∉ Q.walk.support) ∧
      PairwiseEdgeDisj Lrest ∧
      Disjoint px0.toSubgraph.edgeSet py0.toSubgraph.edgeSet ∧
      Disjoint px0.toSubgraph.edgeSet (edgeUnion Lrest) ∧
      Disjoint py0.toSubgraph.edgeSet (edgeUnion Lrest) ∧
      G'.edgeSet = insert s(w', x') (insert s(w', y')
        (px0.toSubgraph.edgeSet ∪ py0.toSubgraph.edgeSet ∪ edgeUnion Lrest)) ∧
      L'.length = Lrest.length + 2 ∧
      (∀ z : TriVert a b, z ≠ w' →
        endCount L' z = (if z = u then 1 else 0) + (if z = v then 1 else 0) + endCount Lrest z) := by
  intro G' w' x' y'
  have hwx' : G'.Adj w' x' := Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
  have hwy' : G'.Adj w' y' := Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
  have hN_w' : ∀ z : TriVert a b, G'.Adj w' z → z = x' ∨ z = y' := by
    intro z hz
    rcases hz with ⟨hnw, _, _⟩ | ⟨_, hx | hy⟩ | ⟨_, hwx | hwy⟩
    · exact absurd rfl hnw
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr (Subtype.ext hy)
    · exact absurd hwx.symm hxw
    · exact absurd hwy.symm hyw
  -- Extract `Px` containing `s(w', x')`
  have hmem_x : s(w', x') ∈ edgeUnion L' := by rw [hDec'.2]; exact hwx'
  simp only [edgeUnion, Set.mem_iUnion] at hmem_x
  rcases hmem_x with ⟨P0, hP0, he0⟩
  have hpos_x : 0 < L'.countP (fun P => decide (s(w', x') ∈ P.walk.edges)) :=
    List.countP_pos_iff.mpr ⟨P0, hP0, by simpa [Walk.mem_edges_toSubgraph] using he0⟩
  obtain ⟨Px, L1, hPx_x, _, _, hpd1, hunion1, hlen1, hend1⟩ := extract_piece L' _ hpos_x
  obtain ⟨hpd_L1, hdisj_Px⟩ := hpd1 hDec'.1
  have hPx_ex : s(w', x') ∈ Px.walk.edges := by simpa using hPx_x
  -- Show `s(w', y') ∉ Px.walk.edges` (else `endCount L' w' = 0 ≠ 2`)
  have hPx_not_ey : s(w', y') ∉ Px.walk.edges := by
    intro hPx_ey
    have hnot_end_Px : ¬ (w' = Px.fst ∨ w' = Px.snd) := by
      rintro (h | h)
      · exact hxy (congrArg Subtype.val (eq_of_mem_edges_start_isPath Px.isPath (h ▸ hPx_ex) (h ▸ hPx_ey)))
      · have hrx : s(w', x') ∈ Px.walk.reverse.edges := by rw [Walk.edges_reverse, List.mem_reverse]; exact hPx_ex
        have hry : s(w', y') ∈ Px.walk.reverse.edges := by rw [Walk.edges_reverse, List.mem_reverse]; exact hPx_ey
        exact hxy (congrArg Subtype.val (eq_of_mem_edges_start_isPath Px.isPath.reverse (h ▸ hrx) (h ▸ hry)))
    have hL1_zero : endCount L1 w' = 0 := by
      rw [endCount, List.countP_eq_zero]
      intro Q hQL1 hQend
      have hw_supp : w' ∈ Q.walk.support := by
        rcases of_decide_eq_true hQend with h | h
        · rw [h]; exact Walk.start_mem_support Q.walk
        · rw [h]; exact Walk.end_mem_support Q.walk
      obtain ⟨r, hr⟩ := exists_edge_incident_of_not_nil Q.walk
        (fun h => Q.ne_ends (Walk.eq_of_length_eq_zero h)) hw_supp
      have hrU : s(w', r) ∈ edgeUnion L1 :=
        Set.mem_iUnion₂.mpr ⟨Q, hQL1, by rwa [Walk.mem_edges_toSubgraph]⟩
      rcases hN_w' r (Walk.adj_of_mem_edges Q.walk hr) with rfl | rfl
      · exact Set.disjoint_left.mp hdisj_Px (by rwa [Walk.mem_edges_toSubgraph]) hrU
      · exact Set.disjoint_left.mp hdisj_Px (by rwa [Walk.mem_edges_toSubgraph]) hrU
    have h1 := hend1 w'
    simp only [hnot_end_Px, ↓reduceIte, zero_add, hL1_zero] at h1
    rw [hew2] at h1; omega
  -- Extract `Py` containing `s(w', y')` from `L1`
  have hmem_y : s(w', y') ∈ edgeUnion L1 := by
    have hyU : s(w', y') ∈ edgeUnion L' := by rw [hDec'.2]; exact hwy'
    rw [hunion1, Set.mem_union] at hyU
    exact hyU.resolve_left (by rwa [Walk.mem_edges_toSubgraph])
  simp only [edgeUnion, Set.mem_iUnion] at hmem_y
  rcases hmem_y with ⟨P1, hP1, he1⟩
  have hpos_y : 0 < L1.countP (fun P => decide (s(w', y') ∈ P.walk.edges)) :=
    List.countP_pos_iff.mpr ⟨P1, hP1, by simpa [Walk.mem_edges_toSubgraph] using he1⟩
  obtain ⟨Py, Lrest, hPy_y, _, hPyL1, hpd2, hunion2, hlen2, hend2⟩ := extract_piece L1 _ hpos_y
  obtain ⟨hpd_rest, hdisj_Py⟩ := hpd2 hpd_L1
  have hPy_ey : s(w', y') ∈ Py.walk.edges := by simpa using hPy_y
  have hPy_not_ex : s(w', x') ∉ Py.walk.edges := by
    intro hm
    exact Set.disjoint_left.mp hdisj_Px (by rwa [Walk.mem_edges_toSubgraph])
      (Set.mem_iUnion₂.mpr ⟨Py, hPyL1, by rwa [Walk.mem_edges_toSubgraph]⟩)
  -- `w'` is an endpoint of both `Px` and `Py`
  have hPx_end : w' = Px.fst ∨ w' = Px.snd := by
    by_contra hnot; push Not at hnot
    obtain ⟨r₁, r₂, hr12, hr1, hr2⟩ := exists_two_edges_of_internal' Px.walk Px.isPath
      (Walk.fst_mem_support_of_mem_edges Px.walk hPx_ex) hnot.1 hnot.2
    rcases hN_w' r₁ (Walk.adj_of_mem_edges Px.walk hr1) with rfl | rfl <;>
      rcases hN_w' r₂ (Walk.adj_of_mem_edges Px.walk hr2) with rfl | rfl
    · exact hr12 rfl
    · exact hPx_not_ey hr2
    · exact hPx_not_ey hr1
    · exact hr12 rfl
  have hPy_end : w' = Py.fst ∨ w' = Py.snd := by
    by_contra hnot; push Not at hnot
    obtain ⟨r₁, r₂, hr12, hr1, hr2⟩ := exists_two_edges_of_internal' Py.walk Py.isPath
      (Walk.fst_mem_support_of_mem_edges Py.walk hPy_ey) hnot.1 hnot.2
    rcases hN_w' r₁ (Walk.adj_of_mem_edges Py.walk hr1) with rfl | rfl <;>
      rcases hN_w' r₂ (Walk.adj_of_mem_edges Py.walk hr2) with rfl | rfl
    · exact hr12 rfl
    · exact hPy_not_ex hr1
    · exact hPy_not_ex hr2
    · exact hr12 rfl
  -- Orient `Px` to start at `w'` (we'll reverse `px0` at the end!) and `Py` to start at `w'`!
  obtain ⟨Px', hPx'_fst, hPx'_e, hPx'_end⟩ := orient_fst Px w' hPx_end
  obtain ⟨Py', hPy'_fst, hPy'_e, hPy'_end⟩ := orient_fst Py w' hPy_end
  have hPx'_ex : s(w', x') ∈ Px'.walk.edges := by
    rw [← Walk.mem_edges_toSubgraph, hPx'_e, Walk.mem_edges_toSubgraph]; exact hPx_ex
  have hPy'_ey : s(w', y') ∈ Py'.walk.edges := by
    rw [← Walk.mem_edges_toSubgraph, hPy'_e, Walk.mem_edges_toSubgraph]; exact hPy_ey
  -- Peel first edge off `Px'` (which must be `w' → x'`) and `Py'` (which must be `w' → y'`)!
  have hpeel : ∀ (P : PathPiece G') (t : TriVert a b),
      P.fst = w' → s(w', t) ∈ P.walk.edges →
      ∃ (q : G'.Walk t P.snd),
        q.IsPath ∧ w' ∉ q.support ∧
        P.walk.toSubgraph.edgeSet = insert s(w', t) q.toSubgraph.edgeSet := by
    intro P t hfst het
    rcases P with ⟨p1, p2, pw, hpw, hpne⟩
    dsimp only at hfst het ⊢
    subst hfst
    cases pw with
    | nil => exact absurd rfl hpne
    | @cons _ r _ hadj q =>
      have hrt : r = t := by
        have h1 : s(w', r) ∈ (Walk.cons hadj q).edges := by
          rw [Walk.edges_cons]; exact List.mem_cons_self
        exact eq_of_mem_edges_start_isPath hpw h1 het
      subst hrt
      have hnd := hpw.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      refine ⟨q, hpw.of_cons, hnd.1, ?_⟩
      ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
  obtain ⟨px_rev, hpx_rev_path, hpx_rev_notw, hpx_rev_edges⟩ := hpeel Px' x' hPx'_fst hPx'_ex
  obtain ⟨py0, hpy0_path, hpy0_notw, hpy0_edges⟩ := hpeel Py' y' hPy'_fst hPy'_ey
  let px0 : G'.Walk Px'.snd x' := px_rev.reverse
  have hpx0_path : px0.IsPath := hpx_rev_path.reverse
  have hpx0_notw : w' ∉ px0.support := by
    rwa [Walk.support_reverse, List.mem_reverse]
  have hpx0_edges : Px.walk.toSubgraph.edgeSet = insert s(w', x') px0.toSubgraph.edgeSet := by
    rw [← hPx'_e, hpx_rev_edges, Walk.toSubgraph_reverse]
  have hpy0_edges' : Py.walk.toSubgraph.edgeSet = insert s(w', y') py0.toSubgraph.edgeSet := by
    rw [← hPy'_e, hpy0_edges]
  -- `Lrest` avoids `w'` completely
  have hLrest_notw : ∀ Q ∈ Lrest, w' ∉ Q.walk.support := by
    intro Q hQL hw_supp
    obtain ⟨r, hr⟩ := exists_edge_incident_of_not_nil Q.walk
      (fun h => Q.ne_ends (Walk.eq_of_length_eq_zero h)) hw_supp
    have hrU : s(w', r) ∈ edgeUnion Lrest :=
      Set.mem_iUnion₂.mpr ⟨Q, hQL, by rwa [Walk.mem_edges_toSubgraph]⟩
    rcases hN_w' r (Walk.adj_of_mem_edges Q.walk hr) with rfl | rfl
    · exact Set.disjoint_left.mp hdisj_Px (by rwa [Walk.mem_edges_toSubgraph])
        (by rw [hunion2]; exact Or.inr hrU)
    · exact Set.disjoint_left.mp hdisj_Py (by rwa [Walk.mem_edges_toSubgraph]) hrU
  -- Disjointness relations
  have hdisj_Px_Py : Disjoint Px.walk.toSubgraph.edgeSet Py.walk.toSubgraph.edgeSet :=
    hdisj_Px.mono_right (by rw [hunion2]; exact Set.subset_union_left)
  have hdisj_Px_rest : Disjoint Px.walk.toSubgraph.edgeSet (edgeUnion Lrest) :=
    hdisj_Px.mono_right (by rw [hunion2]; exact Set.subset_union_right)
  refine ⟨Px'.snd, Py'.snd, px0, py0, Lrest, hpx0_path, hpx0_notw, hpy0_path, hpy0_notw,
    hLrest_notw, hpd_rest, ?_, ?_, ?_, ?_, by omega, ?_⟩
  · exact hdisj_Px_Py.mono (by rw [hpx0_edges]; exact Set.subset_insert _ _)
      (by rw [hpy0_edges']; exact Set.subset_insert _ _)
  · exact hdisj_Px_rest.mono_left (by rw [hpx0_edges]; exact Set.subset_insert _ _)
  · exact hdisj_Py.mono_left (by rw [hpy0_edges']; exact Set.subset_insert _ _)
  · rw [← hDec'.2, hunion1, hunion2, hpx0_edges, hpy0_edges']
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff]
    constructor
    · rintro ((rfl | hpx) | ((rfl | hpy) | hr))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (Or.inl hpx)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (Or.inr hpy)))
      · exact Or.inr (Or.inr (Or.inr hr))
    · rintro (rfl | rfl | (hpx | hpy) | hr)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inr hpx)
      · exact Or.inr (Or.inl (Or.inr hpy))
      · exact Or.inr (Or.inr hr)
  · intro z hzw
    have h1 := hend1 z
    have h2 := hend2 z
    have hPx_iff : (z = Px.fst ∨ z = Px.snd) ↔ z = Px'.snd := by
      rw [← hPx'_end.2, hPx'_fst]; simp [hzw]
    have hPy_iff : (z = Py.fst ∨ z = Py.snd) ↔ z = Py'.snd := by
      rw [← hPy'_end.2, hPy'_fst]; simp [hzw]
    simp only [hPx_iff, hPy_iff] at h1 h2
    omega

/-- Helper: if `e ∈ p.toSubgraph.edgeSet` and `z ∈ e`, then `z ∈ p.support`. -/
private lemma mem_support_of_mem_edgeSet {W : Type*} {H : SimpleGraph W}
    {u v : W} (p : H.Walk u v) {e : Sym2 W} (he : e ∈ p.toSubgraph.edgeSet) {z : W} (hz : z ∈ e) :
    z ∈ p.support := by
  induction e using Sym2.ind with | _ r s =>
  rw [Walk.mem_edges_toSubgraph] at he
  simp only [Sym2.mem_iff] at hz
  rcases hz with rfl | rfl
  · exact Walk.fst_mem_support_of_mem_edges p he
  · exact Walk.snd_mem_support_of_mem_edges p he

/-- Helper: build the edge set of a 3-edge / 2-edge tail walk cleanly. -/
private lemma isPath_append_tail {V : Type*} {G : SimpleGraph V} {u x v : V}
    {p : G.Walk u x} {q : G.Walk x v} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ z ∈ q.support.tail, z ∉ p.support) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  refine List.nodup_append.mpr ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro r hrp s hsq hrs
  subst hrs
  exact hdisj r hsq hrp

/-- **Lift A (`e_a = 1, e_b = 1, e_w = 0`, `|L| ≤ |L'| + 1`)** from ANY `IsPathListDecomp G' L'`. -/
theorem liftTri233_A {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w a b x y : V} (hwa : G.Adj w a) (hwb : G.Adj w b) (hab : G.Adj a b)
    (hax : G.Adj a x) (hby : G.Adj b y)
    (hxw : x ≠ w) (hyw : y ≠ w) (hxy : x ≠ y)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hNw : ∀ z, G.Adj w z → z = a ∨ z = b)
    (hNa : ∀ z, G.Adj a z → z = w ∨ z = b ∨ z = x)
    (hNb : ∀ z, G.Adj b z → z = w ∨ z = a ∨ z = y)
    {L' : List (PathPiece (contractTri233 G w a b x y hxw hyw))}
    (hDec' : IsPathListDecomp (contractTri233 G w a b x y hxw hyw) L') :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length ≤ L'.length + 1 ∧
      endCount L a = 1 ∧ endCount L b = 1 ∧ endCount L w = 0 ∧
      ∀ z : TriVert a b, z ≠ ⟨w, hwa.ne, hwb.ne⟩ → endCount L z.val = endCount L' z := by
  let G' := contractTri233 G w a b x y hxw hyw
  let w' : TriVert a b := ⟨w, hwa.ne, hwb.ne⟩
  let x' : TriVert a b := ⟨x, hxa, hxb⟩
  let y' : TriVert a b := ⟨y, hya, hyb⟩
  -- Reduce to `endCount L₁ w' = 2` (splitting at `w'` if `endCount L' w' = 0`)!
  suffices hfrom2 : ∀ (L₁ : List (PathPiece G')), IsPathListDecomp G' L₁ → endCount L₁ w' = 2 →
      ∃ L : List (PathPiece G),
        IsPathListDecomp G L ∧
        L.length = L₁.length ∧
        endCount L a = 1 ∧ endCount L b = 1 ∧ endCount L w = 0 ∧
        ∀ z : TriVert a b, z ≠ w' → endCount L z.val = endCount L₁ z by
    rcases endCount_w_eq_zero_or_two hwa.ne hwb.ne hxy hxa hxb hya hyb hDec' with hew0 | hew2
    · have hwx' : G'.Adj w' x' := Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      obtain ⟨L₁, hDec₁, hew₁, hother₁⟩ := exists_split_at_internal hDec' hwx' hew0
      have hlen₁ : L₁.length = L'.length + 1 := by
        have hs1 := sum_endCount_eq_two_mul_length L₁
        have hs' := sum_endCount_eq_two_mul_length L'
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w')] at hs1 hs'
        have hseq : ∑ z ∈ Finset.univ.erase w', endCount L₁ z =
            ∑ z ∈ Finset.univ.erase w', endCount L' z :=
          Finset.sum_congr rfl fun z hz => hother₁ z (Finset.mem_erase.mp hz).1
        rw [hseq, hew₁] at hs1
        rw [hew0] at hs'
        omega
      obtain ⟨L, hDec, hlen, ha, hb, hw, hoth⟩ := hfrom2 L₁ hDec₁ hew₁
      exact ⟨L, hDec, by omega, ha, hb, hw, fun z hz => (hoth z hz).trans (hother₁ z hz)⟩
    · obtain ⟨L, hDec, hlen, ha, hb, hw, hoth⟩ := hfrom2 L' hDec' hew2
      exact ⟨L, hDec, by omega, ha, hb, hw, hoth⟩
  intro L₁ hDec₁ hew2
  obtain ⟨u, v, px0, py0, Lrest, hpx0_path, hpx0_notw, hpy0_path, hpy0_notw,
    hLrest_notw, hpd_rest, hdisj_xy, hdisj_xr, hdisj_yr, hedgeG', hlen₁, hend₁⟩ :=
    peel_two_at_w hwa.ne hwb.ne hxy hxa hxb hya hyb hDec₁ hew2
  -- Lift `px0`, `py0`, and `Lrest` into `G`
  let gx0 : G.Walk u.val x := liftWalkAvoidingW hwa.ne hwb.ne px0 hpx0_notw
  let gy0 : G.Walk y v.val := liftWalkAvoidingW hwa.ne hwb.ne py0 hpy0_notw
  have hgx0_path : gx0.IsPath := liftWalkAvoidingW_isPath hwa.ne hwb.ne hpx0_path hpx0_notw
  have hgy0_path : gy0.IsPath := liftWalkAvoidingW_isPath hwa.ne hwb.ne hpy0_path hpy0_notw
  have hgx0_wab := liftWalkAvoidingW_notMem_wab hwa.ne hwb.ne px0 hpx0_notw
  have hgy0_wab := liftWalkAvoidingW_notMem_wab hwa.ne hwb.ne py0 hpy0_notw
  -- Build `Qa : u → ... → x → a → w → b` and `Qb : a → b → y → ... → v`
  let tailA : G.Walk x b := Walk.cons hax.symm (Walk.cons hwa.symm (Walk.cons hwb Walk.nil))
  have htailA_path : tailA.IsPath := by
    rw [Walk.isPath_def]
    simp [tailA, hxa, hxw, hxb, hwa.ne.symm, hab.ne, hwb.ne]
  have hQa_path : (gx0.append tailA).IsPath := by
    refine isPath_append_tail hgx0_path htailA_path ?_
    intro z hz
    simp only [tailA, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hgx0_wab.2.1
    · exact hgx0_wab.1
    · exact hgx0_wab.2.2
  let Qa : PathPiece G := ⟨u.val, b, gx0.append tailA, hQa_path, u.property.2⟩
  let headB : G.Walk a v.val := Walk.cons hab (Walk.cons hby gy0)
  have hQb_path : headB.IsPath := by
    rw [Walk.isPath_def]
    simp only [headB, Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hab.ne, hgy0_wab.2.1⟩, hgy0_wab.2.2, hgy0_path.support_nodup⟩
  let Qb : PathPiece G := ⟨a, v.val, headB, hQb_path, v.property.1.symm⟩
  let LrestG := liftListAvoidingW hwa.ne hwb.ne Lrest hLrest_notw
  -- Edge sets of `Qa` and `Qb`
  have hQa_edges : Qa.walk.toSubgraph.edgeSet =
      (Sym2.map Subtype.val '' px0.toSubgraph.edgeSet) ∪ {s(x, a), s(a, w), s(w, b)} := by
    ext e
    simp only [Qa, tailA, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons,
      Walk.edges_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← Walk.mem_edges_toSubgraph, liftWalkAvoidingW_edgeSet]
  have hQb_edges : Qb.walk.toSubgraph.edgeSet =
      {s(a, b), s(b, y)} ∪ (Sym2.map Subtype.val '' py0.toSubgraph.edgeSet) := by
    ext e
    simp only [Qb, headB, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← Walk.mem_edges_toSubgraph, liftWalkAvoidingW_edgeSet]
    tauto
  have hrest_edges : edgeUnion LrestG = Sym2.map Subtype.val '' edgeUnion Lrest :=
    liftListAvoidingW_edgeUnion hwa.ne hwb.ne Lrest hLrest_notw
  -- Helper: any mapped edge from `G'` avoiding `w'` contains none of `{w, a, b}`
  have hno_wab_img : ∀ (S : Set (Sym2 (TriVert a b))),
      (∀ e ∈ S, w' ∉ e) → ∀ e ∈ Sym2.map Subtype.val '' S, w ∉ e ∧ a ∉ e ∧ b ∉ e := by
    intro S hS e he
    rcases he with ⟨e0, he0, rfl⟩
    induction e0 using Sym2.ind with | _ p q =>
    have hpw : p.val ≠ w := fun h => hS s(p, q) he0 (by
      rw [Sym2.mem_iff]; left; exact Subtype.ext h.symm)
    have hqw : q.val ≠ w := fun h => hS s(p, q) he0 (by
      rw [Sym2.mem_iff]; right; exact Subtype.ext h.symm)
    simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
    exact ⟨⟨hpw.symm, hqw.symm⟩, ⟨p.property.1.symm, q.property.1.symm⟩,
      ⟨p.property.2.symm, q.property.2.symm⟩⟩
  have hpx0_no_w : ∀ e ∈ px0.toSubgraph.edgeSet, w' ∉ e :=
    fun _ he hwe => hpx0_notw (mem_support_of_mem_edgeSet px0 he hwe)
  have hpy0_no_w : ∀ e ∈ py0.toSubgraph.edgeSet, w' ∉ e :=
    fun _ he hwe => hpy0_notw (mem_support_of_mem_edgeSet py0 he hwe)
  have hrest_no_w : ∀ e ∈ edgeUnion Lrest, w' ∉ e := by
    intro e he hwe
    simp only [edgeUnion, Set.mem_iUnion] at he
    rcases he with ⟨Q, hQL, heQ⟩
    exact hLrest_notw Q hQL (mem_support_of_mem_edgeSet Q.walk heQ hwe)
  have hinj_s : Function.Injective (Sym2.map (Subtype.val : TriVert a b → V)) :=
    Sym2.map.injective Subtype.val_injective
  -- Distinctness of the 5 triangle-gadget edges `{xa, aw, wb, ab, by}`
  have h5_disj : Disjoint ({s(x, a), s(a, w), s(w, b)} : Set (Sym2 V)) {s(a, b), s(b, y)} := by
    rw [Set.disjoint_left]
    intro e he1 he2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
    rcases he1 with rfl | rfl | rfl <;> rcases he2 with h | h <;>
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxa h1
      · exact hxb h1
    · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hxb h1
      · exact hab.ne h2
    · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hwb.ne h2
      · exact hab.ne h1
    · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hab.ne h1
      · exact hwb.ne h2
    · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hwa.ne h1
      · exact hwb.ne h1
    · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hwb.ne h1
      · exact hyw h1.symm
  -- Pairwise disjointness of `Qa :: Qb :: LrestG`
  have hpd_L : PairwiseEdgeDisj (Qa :: Qb :: LrestG) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, liftListAvoidingW_pairwise hwa.ne hwb.ne Lrest hLrest_notw hpd_rest⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQR
      · rw [hQa_edges, hQb_edges, Set.disjoint_union_left, Set.disjoint_union_right,
          Set.disjoint_union_right]
        refine ⟨⟨?_, (Set.disjoint_image_iff hinj_s).mpr hdisj_xy⟩, ⟨h5_disj, ?_⟩⟩
        · rw [Set.disjoint_left]; intro e he1 he2
          have h := hno_wab_img _ hpx0_no_w e he1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he2
          rcases he2 with rfl | rfl
          · exact h.2.1 (by simp)
          · exact h.2.2 (by simp)
        · rw [Set.disjoint_left]; intro e he1 he2
          have h := hno_wab_img _ hpy0_no_w e he2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1
          rcases he1 with rfl | rfl | rfl
          · exact h.2.1 (by simp)
          · exact h.2.1 (by simp)
          · exact h.2.2 (by simp)
      · have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion LrestG :=
          fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
        refine Disjoint.mono_right hQsub ?_
        rw [hQa_edges, hrest_edges, Set.disjoint_union_left]
        refine ⟨(Set.disjoint_image_iff hinj_s).mpr hdisj_xr, ?_⟩
        rw [Set.disjoint_left]; intro e he1 he2
        have h := hno_wab_img _ hrest_no_w e he2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1
        rcases he1 with rfl | rfl | rfl
        · exact h.2.1 (by simp)
        · exact h.2.1 (by simp)
        · exact h.2.2 (by simp)
    · intro Q hQR
      have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion LrestG :=
        fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
      refine Disjoint.mono_right hQsub ?_
      rw [hQb_edges, hrest_edges, Set.disjoint_union_left]
      refine ⟨?_, (Set.disjoint_image_iff hinj_s).mpr hdisj_yr⟩
      rw [Set.disjoint_left]; intro e he1 he2
      have h := hno_wab_img _ hrest_no_w e he2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1
      rcases he1 with rfl | rfl
      · exact h.2.1 (by simp)
      · exact h.2.2 (by simp)
  -- Edge union equals `G.edgeSet`
  have hunion_L : edgeUnion (Qa :: Qb :: LrestG) = G.edgeSet := by
    rw [edgeUnion_cons, edgeUnion_cons, hQa_edges, hQb_edges, hrest_edges]
    ext e
    induction e using Sym2.ind with | _ p q =>
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
    have hlifted : ∀ (S : Set (Sym2 (TriVert a b))),
        (∀ e0 ∈ S, w' ∉ e0) → (∀ e0 ∈ S, e0 ∈ G'.edgeSet) →
        s(p, q) ∈ Sym2.map Subtype.val '' S → G.Adj p q := by
      intro S hSw hSG he
      rcases he with ⟨e0, he0, heq⟩
      have heG' := hSG e0 he0
      induction e0 using Sym2.ind with | _ r s =>
      have hnw := hSw s(r, s) he0
      have hrw : r.val ≠ w := fun h => hnw (by rw [Sym2.mem_iff]; left; exact Subtype.ext h.symm)
      have hsw : s.val ≠ w := fun h => hnw (by rw [Sym2.mem_iff]; right; exact Subtype.ext h.symm)
      have hrsG : G.Adj r.val s.val := by
        rcases heG' with ⟨_, _, hadj⟩ | ⟨hr, _⟩ | ⟨hs, _⟩
        · exact hadj
        · exact absurd hr hrw
        · exact absurd hs hsw
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hrsG
      · exact hrsG.symm
    constructor
    · rintro ((hpx | hxa_e | haw_e | hwb_e) | ((hab_e | hby_e) | hpy) | hrest)
      · exact hlifted _ hpx0_no_w (fun _ h => by rw [hedgeG']; exact Or.inr (Or.inr (Or.inl (Or.inl h)))) hpx
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hxa_e
        rcases hxa_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hax.symm; exact hax
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at haw_e
        rcases haw_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hwa.symm; exact hwa
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hwb_e
        rcases hwb_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hwb; exact hwb.symm
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hab_e
        rcases hab_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact hab.symm
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hby_e
        rcases hby_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hby; exact hby.symm
      · exact hlifted _ hpy0_no_w (fun _ h => by rw [hedgeG']; exact Or.inr (Or.inr (Or.inl (Or.inr h)))) hpy
      · exact hlifted _ hrest_no_w (fun _ h => by rw [hedgeG']; exact Or.inr (Or.inr (Or.inr h))) hrest
    · intro hpq
      by_cases hpa : p = a
      · subst hpa
        rcases hNa q hpq with rfl | rfl | rfl
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inl (Or.inl (Or.inl rfl)))
        · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
      · by_cases hqa : q = a
        · subst hqa
          rcases hNa p hpq.symm with rfl | rfl | rfl
          · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
          · exact Or.inr (Or.inl (Or.inl (Or.inl Sym2.eq_swap)))
          · exact Or.inl (Or.inr (Or.inl rfl))
        · by_cases hpb : p = b
          · subst hpb
            rcases hNb q hpq with rfl | rfl | rfl
            · exact Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
            · exact absurd rfl hqa
            · exact Or.inr (Or.inl (Or.inl (Or.inr rfl)))
          · by_cases hqb : q = b
            · subst hqb
              rcases hNb p hpq.symm with rfl | rfl | rfl
              · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
              · exact absurd rfl hpa
              · exact Or.inr (Or.inl (Or.inl (Or.inr Sym2.eq_swap)))
            · have hpw : p ≠ w := by
                intro h; subst h; rcases hNw q hpq with rfl | rfl
                · exact hqa rfl
                · exact hqb rfl
              have hqw : q ≠ w := by
                intro h; subst h; rcases hNw p hpq.symm with rfl | rfl
                · exact hpa rfl
                · exact hpb rfl
              let p' : TriVert a b := ⟨p, hpa, hpb⟩
              let q' : TriVert a b := ⟨q, hqa, hqb⟩
              have heG' : s(p', q') ∈ G'.edgeSet := Or.inl ⟨hpw, hqw, hpq⟩
              rw [hedgeG'] at heG'
              have hne_wx : s(p', q') ≠ s(w', x') := by
                intro h; have : w' ∈ s(p', q') := h ▸ by simp
                simp only [Sym2.mem_iff] at this
                rcases this with h1 | h1
                · exact hpw (congrArg Subtype.val h1).symm
                · exact hqw (congrArg Subtype.val h1).symm
              have hne_wy : s(p', q') ≠ s(w', y') := by
                intro h; have : w' ∈ s(p', q') := h ▸ by simp
                simp only [Sym2.mem_iff] at this
                rcases this with h1 | h1
                · exact hpw (congrArg Subtype.val h1).symm
                · exact hqw (congrArg Subtype.val h1).symm
              simp only [Set.mem_insert_iff, Set.mem_union] at heG'
              rcases heG' with h | h | (h1 | h2) | h3
              · exact absurd h hne_wx
              · exact absurd h hne_wy
              · exact Or.inl (Or.inl ⟨s(p', q'), h1, rfl⟩)
              · exact Or.inr (Or.inl (Or.inr ⟨s(p', q'), h2, rfl⟩))
              · exact Or.inr (Or.inr ⟨s(p', q'), h3, rfl⟩)
  -- Endpoint counts
  have huw : u.val ≠ w := fun h => hpx0_notw ((Subtype.ext h.symm : w' = u) ▸ Walk.start_mem_support px0)
  have hvw : v.val ≠ w := fun h => hpy0_notw ((Subtype.ext h.symm : w' = v) ▸ Walk.end_mem_support py0)
  have hrest_wab := liftListAvoidingW_endCount_wab hwa.ne hwb.ne Lrest hLrest_notw
  refine ⟨Qa :: Qb :: LrestG, ⟨hpd_L, hunion_L⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [LrestG, liftListAvoidingW_length, hlen₁]
  · rw [endCount_cons, endCount_cons, hrest_wab.2.1]
    simp [Qa, Qb, u.property.1.symm, hab.ne]
  · rw [endCount_cons, endCount_cons, hrest_wab.2.2]
    simp [Qa, Qb, hab.ne.symm, v.property.2.symm]
  · rw [endCount_cons, endCount_cons, hrest_wab.1]
    simp [Qa, Qb, huw.symm, hwb.ne, hwa.ne, hvw.symm]
  · intro z hzw
    rw [endCount_cons, endCount_cons, liftListAvoidingW_endCount_val hwa.ne hwb.ne Lrest hLrest_notw z, hend₁ z hzw]
    have hzu : (z.val = u.val) ↔ (z = u) := ⟨Subtype.ext, congrArg Subtype.val⟩
    have hzv : (z.val = v.val) ↔ (z = v) := ⟨Subtype.ext, congrArg Subtype.val⟩
    simp [Qa, Qb, z.property.1, z.property.2, hzu, hzv]
    omega

/-- **Lift B (`e_a = 1, e_b = 1, e_w = 2`)** from ANY `IsPathListDecomp G' L'`. -/
theorem liftTri233_B {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w a b x y : V} (hwa : G.Adj w a) (hwb : G.Adj w b) (hab : G.Adj a b)
    (hax : G.Adj a x) (hby : G.Adj b y)
    (hxw : x ≠ w) (hyw : y ≠ w) (hxy : x ≠ y)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hNw : ∀ z, G.Adj w z → z = a ∨ z = b)
    (hNa : ∀ z, G.Adj a z → z = w ∨ z = b ∨ z = x)
    (hNb : ∀ z, G.Adj b z → z = w ∨ z = a ∨ z = y)
    {L' : List (PathPiece (contractTri233 G w a b x y hxw hyw))}
    (hDec' : IsPathListDecomp (contractTri233 G w a b x y hxw hyw) L') :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L a = 1 ∧ endCount L b = 1 ∧ endCount L w = 2 ∧
      ∀ z : TriVert a b, z ≠ ⟨w, hwa.ne, hwb.ne⟩ → endCount L z.val = endCount L' z := by
  let G' := contractTri233 G w a b x y hxw hyw
  let w' : TriVert a b := ⟨w, hwa.ne, hwb.ne⟩
  let x' : TriVert a b := ⟨x, hxa, hxb⟩
  let y' : TriVert a b := ⟨y, hya, hyb⟩
  suffices hfrom2 : ∀ (L₁ : List (PathPiece G')), IsPathListDecomp G' L₁ → endCount L₁ w' = 2 →
      ∃ L : List (PathPiece G),
        IsPathListDecomp G L ∧
        endCount L a = 1 ∧ endCount L b = 1 ∧ endCount L w = 2 ∧
        ∀ z : TriVert a b, z ≠ w' → endCount L z.val = endCount L₁ z by
    rcases endCount_w_eq_zero_or_two hwa.ne hwb.ne hxy hxa hxb hya hyb hDec' with hew0 | hew2
    · have hwx' : G'.Adj w' x' := Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      obtain ⟨L₁, hDec₁, hew₁, hother₁⟩ := exists_split_at_internal hDec' hwx' hew0
      obtain ⟨L, hDec, ha, hb, hw, hoth⟩ := hfrom2 L₁ hDec₁ hew₁
      exact ⟨L, hDec, ha, hb, hw, fun z hz => (hoth z hz).trans (hother₁ z hz)⟩
    · exact hfrom2 L' hDec' hew2
  intro L₁ hDec₁ hew2
  obtain ⟨u, v, px0, py0, Lrest, hpx0_path, hpx0_notw, hpy0_path, hpy0_notw,
    hLrest_notw, hpd_rest, hdisj_xy, hdisj_xr, hdisj_yr, hedgeG', _, hend₁⟩ :=
    peel_two_at_w hwa.ne hwb.ne hxy hxa hxb hya hyb hDec₁ hew2
  let gx0 : G.Walk u.val x := liftWalkAvoidingW hwa.ne hwb.ne px0 hpx0_notw
  let gy0 : G.Walk y v.val := liftWalkAvoidingW hwa.ne hwb.ne py0 hpy0_notw
  have hgx0_path : gx0.IsPath := liftWalkAvoidingW_isPath hwa.ne hwb.ne hpx0_path hpx0_notw
  have hgy0_path : gy0.IsPath := liftWalkAvoidingW_isPath hwa.ne hwb.ne hpy0_path hpy0_notw
  have hgx0_wab := liftWalkAvoidingW_notMem_wab hwa.ne hwb.ne px0 hpx0_notw
  have hgy0_wab := liftWalkAvoidingW_notMem_wab hwa.ne hwb.ne py0 hpy0_notw
  have huw : u.val ≠ w := fun h => hpx0_notw ((Subtype.ext h.symm : w' = u) ▸ Walk.start_mem_support px0)
  have hvw : v.val ≠ w := fun h => hpy0_notw ((Subtype.ext h.symm : w' = v) ▸ Walk.end_mem_support py0)
  -- Build `Qa : u → ... → x → a → w`, `Qb : w → b → y → ... → v`, `Qab : a → b`
  let tailA : G.Walk x w := Walk.cons hax.symm (Walk.cons hwa.symm Walk.nil)
  have htailA_path : tailA.IsPath := by
    rw [Walk.isPath_def]; simp [tailA, hxa, hxw, hwa.ne.symm]
  have hQa_path : (gx0.append tailA).IsPath := by
    refine isPath_append_tail hgx0_path htailA_path ?_
    intro z hz
    simp only [tailA, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hgx0_wab.2.1
    · exact hgx0_wab.1
  let Qa : PathPiece G := ⟨u.val, w, gx0.append tailA, hQa_path, huw⟩
  let headB : G.Walk w v.val := Walk.cons hwb (Walk.cons hby gy0)
  have hQb_path : headB.IsPath := by
    rw [Walk.isPath_def]
    simp only [headB, Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hwb.ne, hgy0_wab.1⟩, hgy0_wab.2.2, hgy0_path.support_nodup⟩
  let Qb : PathPiece G := ⟨w, v.val, headB, hQb_path, hvw.symm⟩
  let Qab : PathPiece G := ⟨a, b, Walk.cons hab Walk.nil,
    by rw [Walk.isPath_def]; simp [hab.ne], hab.ne⟩
  let LrestG := liftListAvoidingW hwa.ne hwb.ne Lrest hLrest_notw
  have hQa_edges : Qa.walk.toSubgraph.edgeSet =
      (Sym2.map Subtype.val '' px0.toSubgraph.edgeSet) ∪ {s(x, a), s(a, w)} := by
    ext e
    simp only [Qa, tailA, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons,
      Walk.edges_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← Walk.mem_edges_toSubgraph, liftWalkAvoidingW_edgeSet]
  have hQb_edges : Qb.walk.toSubgraph.edgeSet =
      {s(w, b), s(b, y)} ∪ (Sym2.map Subtype.val '' py0.toSubgraph.edgeSet) := by
    ext e
    simp only [Qb, headB, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← Walk.mem_edges_toSubgraph, liftWalkAvoidingW_edgeSet]
    tauto
  have hQab_edges : Qab.walk.toSubgraph.edgeSet = {s(a, b)} := by
    ext e; simp [Qab]
  have hrest_edges : edgeUnion LrestG = Sym2.map Subtype.val '' edgeUnion Lrest :=
    liftListAvoidingW_edgeUnion hwa.ne hwb.ne Lrest hLrest_notw
  have hno_wab_img : ∀ (S : Set (Sym2 (TriVert a b))),
      (∀ e ∈ S, w' ∉ e) → ∀ e ∈ Sym2.map Subtype.val '' S, w ∉ e ∧ a ∉ e ∧ b ∉ e := by
    intro S hS e he
    rcases he with ⟨e0, he0, rfl⟩
    induction e0 using Sym2.ind with | _ p q =>
    have hpw : p.val ≠ w := fun h => hS s(p, q) he0 (by
      rw [Sym2.mem_iff]; left; exact Subtype.ext h.symm)
    have hqw : q.val ≠ w := fun h => hS s(p, q) he0 (by
      rw [Sym2.mem_iff]; right; exact Subtype.ext h.symm)
    simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
    exact ⟨⟨hpw.symm, hqw.symm⟩, ⟨p.property.1.symm, q.property.1.symm⟩,
      ⟨p.property.2.symm, q.property.2.symm⟩⟩
  have hpx0_no_w : ∀ e ∈ px0.toSubgraph.edgeSet, w' ∉ e :=
    fun _ he hwe => hpx0_notw (mem_support_of_mem_edgeSet px0 he hwe)
  have hpy0_no_w : ∀ e ∈ py0.toSubgraph.edgeSet, w' ∉ e :=
    fun _ he hwe => hpy0_notw (mem_support_of_mem_edgeSet py0 he hwe)
  have hrest_no_w : ∀ e ∈ edgeUnion Lrest, w' ∉ e := by
    intro e he hwe
    simp only [edgeUnion, Set.mem_iUnion] at he
    rcases he with ⟨Q, hQL, heQ⟩
    exact hLrest_notw Q hQL (mem_support_of_mem_edgeSet Q.walk heQ hwe)
  have hinj_s : Function.Injective (Sym2.map (Subtype.val : TriVert a b → V)) :=
    Sym2.map.injective Subtype.val_injective
  have hdisj_AB : Disjoint ({s(x, a), s(a, w)} : Set (Sym2 V)) {s(w, b), s(b, y)} := by
    rw [Set.disjoint_left]; intro e h1 h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxw h1; exact hwa.ne h2.symm
    · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxb h1; exact hab.ne h2
    · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hwa.ne h1.symm; exact hab.ne h1
    · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab.ne h1; exact hwb.ne h2
  have hdisj_A_ab : Disjoint ({s(x, a), s(a, w)} : Set (Sym2 V)) {s(a, b)} := by
    rw [Set.disjoint_left]; intro e h1 h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl <;> simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h2
    · rcases h2 with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxa h1; exact hxb h1
    · rcases h2 with ⟨_, h2⟩ | ⟨h1, _⟩; exact hwb.ne h2; exact hab.ne h1
  have hdisj_B_ab : Disjoint ({s(w, b), s(b, y)} : Set (Sym2 V)) {s(a, b)} := by
    rw [Set.disjoint_left]; intro e h1 h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl <;> simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h2
    · rcases h2 with ⟨h1, _⟩ | ⟨_, h2⟩; exact hwa.ne h1; exact hab.ne h2.symm
    · rcases h2 with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab.ne h1.symm; exact hya h2
  have hpd_L : PairwiseEdgeDisj (Qa :: Qb :: Qab :: LrestG) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, ?_, liftListAvoidingW_pairwise hwa.ne hwb.ne Lrest hLrest_notw hpd_rest⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · rw [hQa_edges, hQb_edges, Set.disjoint_union_left, Set.disjoint_union_right,
          Set.disjoint_union_right]
        refine ⟨⟨?_, (Set.disjoint_image_iff hinj_s).mpr hdisj_xy⟩, ⟨hdisj_AB, ?_⟩⟩
        · rw [Set.disjoint_left]; intro e h1 h2
          have h := hno_wab_img _ hpx0_no_w e h1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
          rcases h2 with rfl | rfl; exact h.1 (by simp); exact h.2.2 (by simp)
        · rw [Set.disjoint_left]; intro e h1 h2
          have h := hno_wab_img _ hpy0_no_w e h2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
          rcases h1 with rfl | rfl; exact h.2.1 (by simp); exact h.2.1 (by simp)
      · rcases List.mem_cons.mp hQ' with rfl | hQR
        · rw [hQa_edges, hQab_edges, Set.disjoint_union_left]
          refine ⟨?_, hdisj_A_ab⟩
          rw [Set.disjoint_left]; intro e h1 h2
          rw [Set.mem_singleton_iff] at h2; subst h2
          exact (hno_wab_img _ hpx0_no_w _ h1).2.1 (by simp)
        · have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion LrestG :=
            fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
          refine Disjoint.mono_right hQsub ?_
          rw [hQa_edges, hrest_edges, Set.disjoint_union_left]
          refine ⟨(Set.disjoint_image_iff hinj_s).mpr hdisj_xr, ?_⟩
          rw [Set.disjoint_left]; intro e h1 h2
          have h := hno_wab_img _ hrest_no_w e h2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
          rcases h1 with rfl | rfl; exact h.2.1 (by simp); exact h.2.1 (by simp)
    · intro Q hQ'
      rcases List.mem_cons.mp hQ' with rfl | hQR
      · rw [hQb_edges, hQab_edges, Set.disjoint_union_left]
        refine ⟨hdisj_B_ab, ?_⟩
        rw [Set.disjoint_left]; intro e h1 h2
        rw [Set.mem_singleton_iff] at h2; subst h2
        exact (hno_wab_img _ hpy0_no_w _ h1).2.1 (by simp)
      · have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion LrestG :=
          fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
        refine Disjoint.mono_right hQsub ?_
        rw [hQb_edges, hrest_edges, Set.disjoint_union_left]
        refine ⟨?_, (Set.disjoint_image_iff hinj_s).mpr hdisj_yr⟩
        rw [Set.disjoint_left]; intro e h1 h2
        have h := hno_wab_img _ hrest_no_w e h2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
        rcases h1 with rfl | rfl; exact h.1 (by simp); exact h.2.2 (by simp)
    · intro Q hQR
      have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion LrestG :=
        fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
      refine Disjoint.mono_right hQsub ?_
      rw [hQab_edges, hrest_edges, Set.disjoint_left]
      intro e h1 h2
      rw [Set.mem_singleton_iff] at h1; subst h1
      exact (hno_wab_img _ hrest_no_w _ h2).2.1 (by simp)
  have hunion_L : edgeUnion (Qa :: Qb :: Qab :: LrestG) = G.edgeSet := by
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hQa_edges, hQb_edges, hQab_edges, hrest_edges]
    ext e
    induction e using Sym2.ind with | _ p q =>
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
    have hlifted : ∀ (S : Set (Sym2 (TriVert a b))),
        (∀ e0 ∈ S, w' ∉ e0) → (∀ e0 ∈ S, e0 ∈ G'.edgeSet) →
        s(p, q) ∈ Sym2.map Subtype.val '' S → G.Adj p q := by
      intro S hSw hSG he
      rcases he with ⟨e0, he0, heq⟩
      have heG' := hSG e0 he0
      induction e0 using Sym2.ind with | _ r s =>
      have hnw := hSw s(r, s) he0
      have hrw : r.val ≠ w := fun h => hnw (by rw [Sym2.mem_iff]; left; exact Subtype.ext h.symm)
      have hsw : s.val ≠ w := fun h => hnw (by rw [Sym2.mem_iff]; right; exact Subtype.ext h.symm)
      have hrsG : G.Adj r.val s.val := by
        rcases heG' with ⟨_, _, hadj⟩ | ⟨hr, _⟩ | ⟨hs, _⟩
        · exact hadj
        · exact absurd hr hrw
        · exact absurd hs hsw
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hrsG
      · exact hrsG.symm
    constructor
    · rintro ((hpx | hxa_e | haw_e) | ((hwb_e | hby_e) | hpy) | (hab_e | hrest))
      · exact hlifted _ hpx0_no_w (fun _ h => by rw [hedgeG']; exact Or.inr (Or.inr (Or.inl (Or.inl h)))) hpx
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hxa_e
        rcases hxa_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hax.symm; exact hax
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at haw_e
        rcases haw_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hwa.symm; exact hwa
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hwb_e
        rcases hwb_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hwb; exact hwb.symm
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hby_e
        rcases hby_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hby; exact hby.symm
      · exact hlifted _ hpy0_no_w (fun _ h => by rw [hedgeG']; exact Or.inr (Or.inr (Or.inl (Or.inr h)))) hpy
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hab_e
        rcases hab_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact hab.symm
      · exact hlifted _ hrest_no_w (fun _ h => by rw [hedgeG']; exact Or.inr (Or.inr (Or.inr h))) hrest
    · intro hpq
      by_cases hpa : p = a
      · subst hpa
        rcases hNa q hpq with rfl | rfl | rfl
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
      · by_cases hqa : q = a
        · subst hqa
          rcases hNa p hpq.symm with rfl | rfl | rfl
          · exact Or.inl (Or.inr (Or.inr Sym2.eq_swap))
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inl (Or.inr (Or.inl rfl))
        · by_cases hpb : p = b
          · subst hpb
            rcases hNb q hpq with rfl | rfl | rfl
            · exact Or.inr (Or.inl (Or.inl (Or.inl Sym2.eq_swap)))
            · exact absurd rfl hqa
            · exact Or.inr (Or.inl (Or.inl (Or.inr rfl)))
          · by_cases hqb : q = b
            · subst hqb
              rcases hNb p hpq.symm with rfl | rfl | rfl
              · exact Or.inr (Or.inl (Or.inl (Or.inl rfl)))
              · exact absurd rfl hpa
              · exact Or.inr (Or.inl (Or.inl (Or.inr Sym2.eq_swap)))
            · have hpw : p ≠ w := by
                intro h; subst h; rcases hNw q hpq with rfl | rfl
                · exact hqa rfl
                · exact hqb rfl
              have hqw : q ≠ w := by
                intro h; subst h; rcases hNw p hpq.symm with rfl | rfl
                · exact hpa rfl
                · exact hpb rfl
              let p' : TriVert a b := ⟨p, hpa, hpb⟩
              let q' : TriVert a b := ⟨q, hqa, hqb⟩
              have heG' : s(p', q') ∈ G'.edgeSet := Or.inl ⟨hpw, hqw, hpq⟩
              rw [hedgeG'] at heG'
              have hne_wx : s(p', q') ≠ s(w', x') := by
                intro h; have : w' ∈ s(p', q') := h ▸ by simp
                simp only [Sym2.mem_iff] at this
                rcases this with h1 | h1
                · exact hpw (congrArg Subtype.val h1).symm
                · exact hqw (congrArg Subtype.val h1).symm
              have hne_wy : s(p', q') ≠ s(w', y') := by
                intro h; have : w' ∈ s(p', q') := h ▸ by simp
                simp only [Sym2.mem_iff] at this
                rcases this with h1 | h1
                · exact hpw (congrArg Subtype.val h1).symm
                · exact hqw (congrArg Subtype.val h1).symm
              simp only [Set.mem_insert_iff, Set.mem_union] at heG'
              rcases heG' with h | h | (h1 | h2) | h3
              · exact absurd h hne_wx
              · exact absurd h hne_wy
              · exact Or.inl (Or.inl ⟨s(p', q'), h1, rfl⟩)
              · exact Or.inr (Or.inl (Or.inr ⟨s(p', q'), h2, rfl⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨s(p', q'), h3, rfl⟩))
  have hrest_wab := liftListAvoidingW_endCount_wab hwa.ne hwb.ne Lrest hLrest_notw
  refine ⟨Qa :: Qb :: Qab :: LrestG, ⟨hpd_L, hunion_L⟩, ?_, ?_, ?_, ?_⟩
  · rw [endCount_cons, endCount_cons, endCount_cons, hrest_wab.2.1]
    simp [Qa, Qb, Qab, u.property.1.symm, hwa.ne.symm, v.property.1.symm]
  · rw [endCount_cons, endCount_cons, endCount_cons, hrest_wab.2.2]
    simp [Qa, Qb, Qab, u.property.2.symm, hwb.ne.symm, v.property.2.symm]
  · rw [endCount_cons, endCount_cons, endCount_cons, hrest_wab.1]
    simp [Qa, Qb, Qab, hwa.ne, hwb.ne]
  · intro z hzw
    rw [endCount_cons, endCount_cons, endCount_cons,
      liftListAvoidingW_endCount_val hwa.ne hwb.ne Lrest hLrest_notw z, hend₁ z hzw]
    have hzu : (z.val = u.val) ↔ (z = u) := ⟨Subtype.ext, congrArg Subtype.val⟩
    have hzv : (z.val = v.val) ↔ (z = v) := ⟨Subtype.ext, congrArg Subtype.val⟩
    have hzw' : z.val ≠ w := fun h => hzw (Subtype.ext h)
    simp [Qa, Qb, Qab, z.property.1, z.property.2, hzw', hzu, hzv]
    omega

/-- **Unconditional `PTree` Closure for ANY `{deg 2, deg 3, deg 3}`-Triangle (Arbitrary `Δ`!):**
Contracting a `{2, 3, 3}`-triangle `{w, a, b}` (`x ≠ y`) to `B*` (`|V(B*)| = |V(B)| - 2`)
unconditionally lifts `PTree B* → PTree B` for ALL roots `y_root : V` (BOTH even and odd `|V|`)! -/
theorem pTree_tri233_reduction {V : Type*} [Fintype V] [DecidableEq V] {B : SimpleGraph V}
    {w a b x y : V} (hwa : B.Adj w a) (hwb : B.Adj w b) (hab : B.Adj a b)
    (hax : B.Adj a x) (hby : B.Adj b y)
    (hxw : x ≠ w) (hyw : y ≠ w) (hxy : x ≠ y)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hNw : ∀ z, B.Adj w z → z = a ∨ z = b)
    (hNa : ∀ z, B.Adj a z → z = w ∨ z = b ∨ z = x)
    (hNb : ∀ z, B.Adj b z → z = w ∨ z = a ∨ z = y)
    (hPT' : PTree (contractTri233 B w a b x y hxw hyw)) :
    PTree B := by
  let B' := contractTri233 B w a b x y hxw hyw
  let w' : TriVert a b := ⟨w, hwa.ne, hwb.ne⟩
  have hcard : Fintype.card (TriVert a b) + 2 = Fintype.card V := card_triVert hab.ne
  intro r t ht
  by_cases hra : r = a
  · subst r
    obtain ⟨L', hDec', hPhi', _⟩ := hPT' w' (fun z => t z.val)
      (fun z _ => ht z.val z.property.1)
    have hsum_split : ∀ L : List (PathPiece B),
        endCount L b = 1 →
        (∀ z : TriVert a b, z ≠ w' → endCount L z.val = endCount L' z) →
        (∑ v ∈ Finset.univ.erase a, Nat.dist (endCount L v) (t v)) =
          Nat.dist 1 (t b) + Nat.dist (endCount L w) (t w) +
            ∑ z ∈ Finset.univ.erase w', Nat.dist (endCount L' z) (t z.val) := by
      intro L heb hoth
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.ne.symm, Finset.mem_univ b⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hwb.ne, Finset.mem_erase.mpr ⟨hwa.ne, Finset.mem_univ w⟩⟩)]
      rw [heb, add_assoc]; congr 1; congr 1
      refine (Finset.sum_bij (fun (z : TriVert a b) _ => z.val) ?_
        (fun _ _ _ _ h => Subtype.val_injective h) ?_ (fun z hz => by
          rw [hoth z (Finset.mem_erase.mp hz).1])).symm
      · intro z hz
        have hzw : z.val ≠ w := fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h)
        exact Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨z.property.2,
          Finset.mem_erase.mpr ⟨z.property.1, Finset.mem_univ _⟩⟩⟩
      · intro v hv
        rcases Finset.mem_erase.mp hv with ⟨hvw, hv1⟩
        rcases Finset.mem_erase.mp hv1 with ⟨hvb, hv2⟩
        rcases Finset.mem_erase.mp hv2 with ⟨hva, _⟩
        exact ⟨⟨v, hva, hvb⟩, Finset.mem_erase.mpr ⟨fun h => hvw (congrArg Subtype.val h),
          Finset.mem_univ _⟩, rfl⟩
    have htb : t b ≤ 2 := ht b hab.ne.symm
    have htw : t w ≤ 2 := ht w hwa.ne
    have hdb : Nat.dist 1 (t b) ≤ 1 := by unfold Nat.dist; omega
    by_cases htw2 : t w = 2
    · obtain ⟨L, hDec, hea, heb, hew, hoth⟩ :=
        liftTri233_B hwa hwb hab hax hby hxw hyw hxy hxa hxb hya hyb hNw hNa hNb hDec'
      refine ⟨L, hDec, ?_, ?_⟩
      · rw [hsum_split L heb hoth, hew, htw2, Nat.dist_self]; omega
      · rw [hsum_split L heb hoth, hea, hew, htw2, Nat.dist_self]; omega
    · obtain ⟨L, hDec, _, hea, heb, hew, hoth⟩ :=
        liftTri233_A hwa hwb hab hax hby hxw hyw hxy hxa hxb hya hyb hNw hNa hNb hDec'
      have hdw : Nat.dist 0 (t w) ≤ 1 := by unfold Nat.dist; omega
      refine ⟨L, hDec, ?_, ?_⟩
      · rw [hsum_split L heb hoth, hew]; omega
      · rw [hsum_split L heb hoth, hea, hew]; omega
  · by_cases hrb : r = b
    · subst r
      obtain ⟨L', hDec', hPhi', _⟩ := hPT' w' (fun z => t z.val)
        (fun z _ => ht z.val z.property.2)
      have hsum_split : ∀ L : List (PathPiece B),
          endCount L a = 1 →
          (∀ z : TriVert a b, z ≠ w' → endCount L z.val = endCount L' z) →
          (∑ v ∈ Finset.univ.erase b, Nat.dist (endCount L v) (t v)) =
            Nat.dist 1 (t a) + Nat.dist (endCount L w) (t w) +
              ∑ z ∈ Finset.univ.erase w', Nat.dist (endCount L' z) (t z.val) := by
        intro L hea hoth
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ a⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hwa.ne, Finset.mem_erase.mpr ⟨hwb.ne, Finset.mem_univ w⟩⟩)]
        rw [hea, add_assoc]; congr 1; congr 1
        refine (Finset.sum_bij (fun (z : TriVert a b) _ => z.val) ?_
          (fun _ _ _ _ h => Subtype.val_injective h) ?_ (fun z hz => by
            rw [hoth z (Finset.mem_erase.mp hz).1])).symm
        · intro z hz
          have hzw : z.val ≠ w := fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h)
          exact Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨z.property.1,
            Finset.mem_erase.mpr ⟨z.property.2, Finset.mem_univ _⟩⟩⟩
        · intro v hv
          rcases Finset.mem_erase.mp hv with ⟨hvw, hv1⟩
          rcases Finset.mem_erase.mp hv1 with ⟨hva, hv2⟩
          rcases Finset.mem_erase.mp hv2 with ⟨hvb, _⟩
          exact ⟨⟨v, hva, hvb⟩, Finset.mem_erase.mpr ⟨fun h => hvw (congrArg Subtype.val h),
            Finset.mem_univ _⟩, rfl⟩
      have hta : t a ≤ 2 := ht a hab.ne
      have htw : t w ≤ 2 := ht w hwb.ne
      have hda : Nat.dist 1 (t a) ≤ 1 := by unfold Nat.dist; omega
      by_cases htw2 : t w = 2
      · obtain ⟨L, hDec, hea, heb, hew, hoth⟩ :=
          liftTri233_B hwa hwb hab hax hby hxw hyw hxy hxa hxb hya hyb hNw hNa hNb hDec'
        refine ⟨L, hDec, ?_, ?_⟩
        · rw [hsum_split L hea hoth, hew, htw2, Nat.dist_self]; omega
        · rw [hsum_split L hea hoth, heb, hew, htw2, Nat.dist_self]; omega
      · obtain ⟨L, hDec, _, hea, heb, hew, hoth⟩ :=
          liftTri233_A hwa hwb hab hax hby hxw hyw hxy hxa hxb hya hyb hNw hNa hNb hDec'
        have hdw : Nat.dist 0 (t w) ≤ 1 := by unfold Nat.dist; omega
        refine ⟨L, hDec, ?_, ?_⟩
        · rw [hsum_split L hea hoth, hew]; omega
        · rw [hsum_split L hea hoth, heb, hew]; omega
    · -- `r ∈ TriVert a b` (covers BOTH `r = w` and `r ∉ {w, a, b}` uniformly!)
      let r' : TriVert a b := ⟨r, hra, hrb⟩
      obtain ⟨L', hDec', hPhi', hPsi'⟩ := hPT' r' (fun z => t z.val)
        (fun z hzr => ht z.val (fun h => hzr (Subtype.ext h)))
      have hta : t a ≤ 2 := ht a (Ne.symm hra)
      have htb : t b ≤ 2 := ht b (Ne.symm hrb)
      have hda : Nat.dist 1 (t a) ≤ 1 := by unfold Nat.dist; omega
      have hdb : Nat.dist 1 (t b) ≤ 1 := by unfold Nat.dist; omega
      have hlift_same_w : ∃ L : List (PathPiece B),
          IsPathListDecomp B L ∧
          endCount L a = 1 ∧ endCount L b = 1 ∧
          ∀ z : TriVert a b, endCount L z.val = endCount L' z := by
        rcases endCount_w_eq_zero_or_two hwa.ne hwb.ne hxy hxa hxb hya hyb hDec' with hew0 | hew2
        · obtain ⟨L, hDec, _, hea, heb, hew, hoth⟩ :=
            liftTri233_A hwa hwb hab hax hby hxw hyw hxy hxa hxb hya hyb hNw hNa hNb hDec'
          refine ⟨L, hDec, hea, heb, fun z => ?_⟩
          by_cases hzw : z = w'
          · subst hzw; rw [hew, hew0]
          · exact hoth z hzw
        · obtain ⟨L, hDec, hea, heb, hew, hoth⟩ :=
            liftTri233_B hwa hwb hab hax hby hxw hyw hxy hxa hxb hya hyb hNw hNa hNb hDec'
          refine ⟨L, hDec, hea, heb, fun z => ?_⟩
          by_cases hzw : z = w'
          · subst hzw; rw [hew, hew2]
          · exact hoth z hzw
      obtain ⟨L, hDec, hea, heb, hall⟩ := hlift_same_w
      have hsum_split : (∑ v ∈ Finset.univ.erase r, Nat.dist (endCount L v) (t v)) =
          Nat.dist 1 (t a) + Nat.dist 1 (t b) +
            ∑ z ∈ Finset.univ.erase r', Nat.dist (endCount L' z) (t z.val) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hra, Finset.mem_univ a⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.ne.symm, Finset.mem_erase.mpr ⟨Ne.symm hrb, Finset.mem_univ b⟩⟩)]
        rw [hea, heb, add_assoc]; congr 1; congr 1
        refine (Finset.sum_bij (fun (z : TriVert a b) _ => z.val) ?_
          (fun _ _ _ _ h => Subtype.val_injective h) ?_ (fun z _ => by rw [hall z])).symm
        · intro z hz
          have hzr : z.val ≠ r := fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h)
          exact Finset.mem_erase.mpr ⟨z.property.2, Finset.mem_erase.mpr ⟨z.property.1,
            Finset.mem_erase.mpr ⟨hzr, Finset.mem_univ _⟩⟩⟩
        · intro v hv
          rcases Finset.mem_erase.mp hv with ⟨hvb, hv1⟩
          rcases Finset.mem_erase.mp hv1 with ⟨hva, hv2⟩
          rcases Finset.mem_erase.mp hv2 with ⟨hvr, _⟩
          exact ⟨⟨v, hva, hvb⟩, Finset.mem_erase.mpr ⟨fun h => hvr (congrArg Subtype.val h),
            Finset.mem_univ _⟩, rfl⟩
      refine ⟨L, hDec, ?_, ?_⟩
      · rw [hsum_split]; omega
      · rw [hsum_split, show endCount L r = endCount L' r' from hall r']; omega

/-! ## 3. Floor-Half Path Decomposition for ALL Connected Subcubic Graphs (`Δ ≤ 3`, except `K₃`) -/

/-- Contracting a non-triangle degree-2 vertex `w` preserves all vertex degrees on `{x // x ≠ w}`. -/
lemma degree_contractDeg2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {w a b : V} (hwa : G.Adj w a) (hwb : G.Adj w b) (hab : a ≠ b) (hnab : ¬G.Adj a b)
    (hNw : ∀ z, G.Adj w z → z = a ∨ z = b)
    (u : {x : V // x ≠ w}) :
    letI := Classical.decRel (contractDeg2 G w a b hwa.ne.symm hwb.ne.symm hab).Adj
    (contractDeg2 G w a b hwa.ne.symm hwb.ne.symm hab).degree u = G.degree u.val := by
  classical
  let G' := contractDeg2 G w a b hwa.ne.symm hwb.ne.symm hab
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  let f : {x : V // x ≠ w} → V := fun v =>
    if (u.val = a ∧ v.val = b) ∨ (u.val = b ∧ v.val = a) then w else v.val
  refine Finset.card_bij (fun v _ => f v) ?_ ?_ ?_
  · intro v hv
    rw [mem_neighborFinset] at hv ⊢
    rcases hv with hadj | heq
    · have hne : ¬ ((u.val = a ∧ v.val = b) ∨ (u.val = b ∧ v.val = a)) := by
        rintro (⟨hua, hvb⟩ | ⟨hub, hva⟩)
        · exact hnab (hua ▸ hvb ▸ hadj)
        · exact hnab (hub ▸ hva ▸ hadj.symm)
      simp only [f, hne, ↓reduceIte]
      exact hadj
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Subtype.ext_iff] at heq
      rcases heq with ⟨hua, hvb⟩ | ⟨hub, hva⟩
      · have hc : (u.val = a ∧ v.val = b) ∨ (u.val = b ∧ v.val = a) := Or.inl ⟨hua, hvb⟩
        simp only [f, hc, ↓reduceIte]; rw [hua]; exact hwa.symm
      · have hc : (u.val = a ∧ v.val = b) ∨ (u.val = b ∧ v.val = a) := Or.inr ⟨hub, hva⟩
        simp only [f, hc, ↓reduceIte]; rw [hub]; exact hwb.symm
  · intro v₁ hv₁ v₂ hv₂ hfeq
    rw [mem_neighborFinset] at hv₁ hv₂
    by_cases h1 : (u.val = a ∧ v₁.val = b) ∨ (u.val = b ∧ v₁.val = a) <;>
      by_cases h2 : (u.val = a ∧ v₂.val = b) ∨ (u.val = b ∧ v₂.val = a)
    · rcases h1 with ⟨hua, h1b⟩ | ⟨hub, h1a⟩ <;> rcases h2 with ⟨hua', h2b⟩ | ⟨hub', h2a⟩
      · exact Subtype.ext (h1b.trans h2b.symm)
      · exact absurd (hua.symm.trans hub') hab
      · exact absurd (hub.symm.trans hua') hab.symm
      · exact Subtype.ext (h1a.trans h2a.symm)
    · exfalso; simp only [f, h1, h2, ↓reduceIte] at hfeq; exact v₂.property hfeq.symm
    · exfalso; simp only [f, h1, h2, ↓reduceIte] at hfeq; exact v₁.property hfeq
    · simp only [f, h1, h2, ↓reduceIte] at hfeq; exact Subtype.ext hfeq
  · intro z hz
    rw [mem_neighborFinset] at hz
    by_cases hzw : z = w
    · subst hzw
      rcases hNw u.val hz.symm with hua | hub
      · refine ⟨⟨b, hwb.ne.symm⟩, ?_, ?_⟩
        · rw [mem_neighborFinset]; right
          rw [show u = ⟨a, hwa.ne.symm⟩ from Subtype.ext hua]
        · simp [f, hua]
      · refine ⟨⟨a, hwa.ne.symm⟩, ?_, ?_⟩
        · rw [mem_neighborFinset]; right
          rw [show u = ⟨b, hwb.ne.symm⟩ from Subtype.ext hub, Sym2.eq_swap]
        · simp [f, hub]
    · have hne : ¬ ((u.val = a ∧ z = b) ∨ (u.val = b ∧ z = a)) := by
        rintro (⟨hua, hzb⟩ | ⟨hub, hza⟩)
        · exact hnab (hua ▸ hzb ▸ hz)
        · exact hnab (hub ▸ hza ▸ hz.symm)
      refine ⟨⟨z, hzw⟩, ?_, ?_⟩
      · rw [mem_neighborFinset]; exact Or.inl hz
      · simp [f, hne]

/-- Every connected 2-regular graph decomposes into 2 simple paths. -/
private lemma path_decomp_two_of_two_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hDeg : ∀ v : V, G.degree v = 2) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = 2 := by
  obtain ⟨v, c, hc, hedge, _⟩ := isCycleGraph_of_connected_two_regular G hConn hDeg
  cases c with
  | nil => exact absurd Walk.Nil.nil hc.not_nil
  | @cons _ u _ hadj c' =>
    have hnd_e : (Walk.cons hadj c').edges.Nodup := hc.isTrail.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hnd_e
    have hnd_s : (Walk.cons hadj c').support.tail.Nodup := hc.support_nodup
    rw [Walk.support_cons, List.tail_cons] at hnd_s
    have hc'_path : c'.IsPath := (Walk.isPath_def c').mpr hnd_s
    let P1 : PathPiece G := ⟨v, u, Walk.cons hadj Walk.nil,
      by rw [Walk.isPath_def]; simp [hadj.ne], hadj.ne⟩
    let P2 : PathPiece G := ⟨u, v, c', hc'_path, hadj.ne.symm⟩
    refine ⟨[P1, P2], ⟨?_, ?_⟩, rfl⟩
    · rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨fun Q hQ => ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton] at hQ; subst hQ
      rw [Set.disjoint_left]
      intro e he1 he2
      simp only [P1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_singleton] at he1
      rw [he1] at he2
      rw [Walk.mem_edges_toSubgraph] at he2
      exact hnd_e.1 he2
    · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty, ← hedge]
      ext e
      simp only [P1, P2, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons,
        Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]

/-- Every connected graph on `n = 2` vertices, or `n = 3` vertices not 2-regular,
decomposes into 1 simple path. -/
private lemma subcubic_base_le3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hcard2 : 2 ≤ Fintype.card V) (hcard3 : Fintype.card V ≤ 3)
    (hnotK3 : ¬ (Fintype.card V = 3 ∧ ∀ v : V, G.degree v = 2)) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = 1 := by
  by_cases h2 : Fintype.card V = 2
  · obtain ⟨u⟩ := hConn.nonempty
    obtain ⟨v, hvu⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) u
    have hall : ∀ z : V, z = u ∨ z = v := by
      have hpair : ({u, v} : Finset V) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair hvu.symm, h2])
      intro z
      have hz : z ∈ ({u, v} : Finset V) := hpair ▸ Finset.mem_univ z
      simpa using hz
    have huv : G.Adj u v := by
      obtain ⟨p⟩ := hConn u v
      cases p with
      | nil => exact absurd rfl hvu.symm
      | @cons _ r _ hadj _ =>
        rcases hall r with rfl | rfl
        · exact absurd rfl hadj.ne
        · exact hadj
    let P : PathPiece G := ⟨u, v, Walk.cons huv Walk.nil,
      by rw [Walk.isPath_def]; simp [hvu.symm], hvu.symm⟩
    refine ⟨[P], ⟨List.pairwise_singleton _ _, ?_⟩, rfl⟩
    rw [edgeUnion_cons, edgeUnion_nil, Set.union_empty]
    ext e
    induction e using Sym2.ind with | _ p q =>
    simp only [P, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_singleton, SimpleGraph.mem_edgeSet]
    constructor
    · intro h
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm
    · intro hpq
      rcases hall p with rfl | rfl <;> rcases hall q with rfl | rfl
      · exact absurd rfl hpq.ne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hpq.ne
  · have h3 : Fintype.card V = 3 := by omega
    have hex_ne2 : ∃ u : V, G.degree u ≠ 2 := by
      by_contra h; push Not at h; exact hnotK3 ⟨h3, h⟩
    rcases hex_ne2 with ⟨u, hu_ne2⟩
    have hu_pos : 1 ≤ G.degree u := by
      obtain ⟨r, hru⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) u
      obtain ⟨p⟩ := hConn u r
      cases p with
      | nil => exact absurd rfl hru.symm
      | cons hadj _ =>
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset G u _).mpr hadj⟩
    have hu_le2 : G.degree u ≤ 2 := by
      have := G.degree_lt_card_verts u; omega
    have hu1 : G.degree u = 1 := by omega
    rw [← G.card_neighborFinset_eq_degree] at hu1
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hu1
    have huv : G.Adj u v := (mem_neighborFinset G u v).mp (by rw [hv_eq]; exact Finset.mem_singleton_self v)
    have hNu : ∀ z, G.Adj u z → z = v := fun z hz =>
      Finset.mem_singleton.mp (hv_eq ▸ (mem_neighborFinset G u z).mpr hz)
    -- Pick the 3rd vertex `w ∉ {u, v}`
    have hcard_uv : ({u, v} : Finset V).card = 2 := Finset.card_pair huv.ne
    have hne_univ : ({u, v} : Finset V) ≠ Finset.univ := by
      intro h; have := congrArg Finset.card h; rw [hcard_uv, Finset.card_univ, h3] at this; omega
    obtain ⟨w, hw_not⟩ : ∃ w : V, w ∉ ({u, v} : Finset V) := by
      by_contra h; push Not at h
      exact hne_univ (Finset.eq_univ_iff_forall.mpr h)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
    have hwu : w ≠ u := hw_not.1
    have hwv : w ≠ v := hw_not.2
    have hall : ∀ z : V, z = u ∨ z = v ∨ z = w := by
      have htri : ({u, v, w} : Finset V) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_insert_of_notMem (by simp [huv.ne, hwu.symm]),
          Finset.card_pair hwv.symm, h3]
      intro z; have hz : z ∈ ({u, v, w} : Finset V) := htri ▸ Finset.mem_univ z
      simpa using hz
    have hvw : G.Adj v w := by
      obtain ⟨p⟩ := hConn w v
      cases p with
      | nil => exact absurd rfl hwv
      | @cons _ r _ hadj _ =>
        rcases hall r with rfl | rfl | rfl
        · exact absurd (hNu w hadj.symm) hwv
        · exact hadj.symm
        · exact absurd rfl hadj.ne
    let P : PathPiece G := ⟨u, w, Walk.cons huv (Walk.cons hvw Walk.nil),
      by rw [Walk.isPath_def]; simp [huv.ne, hwu.symm, hwv.symm], hwu.symm⟩
    refine ⟨[P], ⟨List.pairwise_singleton _ _, ?_⟩, rfl⟩
    rw [edgeUnion_cons, edgeUnion_nil, Set.union_empty]
    ext e
    induction e using Sym2.ind with | _ p q =>
    simp only [P, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, SimpleGraph.mem_edgeSet]
    constructor
    · rintro (h | h) <;>
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvw; exact hvw.symm
    · intro hpq
      rcases hall p with hp | hp | hp <;> rcases hall q with hq | hq | hq <;> rw [hp, hq] at hpq ⊢
      · exact absurd rfl hpq.ne
      · exact Or.inl rfl
      · exact absurd (hNu w hpq) hwv
      · exact Or.inl Sym2.eq_swap
      · exact absurd rfl hpq.ne
      · exact Or.inr rfl
      · exact absurd (hNu w hpq.symm) hwv
      · exact Or.inr Sym2.eq_swap
      · exact absurd rfl hpq.ne

/-- Helper: if `S` is a subset of `V` whose ONLY neighbor outside `S` is `p ∉ S`
(i.e. every edge between `S` and `Sᶜ` has its `Sᶜ`-endpoint equal to `p`), then `G.induce Sᶜ`
is connected whenever `G` is connected and `Sᶜ` is nonempty! -/
private lemma connected_induce_compl_of_portal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (S : Set V) (p : V) (hp : p ∉ S)
    (hportal : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → y = p) :
    (G.induce Sᶜ).Connected := by
  have : Nonempty (Sᶜ : Set V) := ⟨⟨p, hp⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  obtain ⟨q0⟩ := hG u.val v.val
  let q := q0.toPath.val
  have hq_nd : q.support.Nodup := q0.toPath.property.support_nodup
  -- No vertex of the simple path `q` lies in `S`!
  have hno_S : ∀ z ∈ q.support, z ∉ S := by
    intro z hz hzS
    have hzu : z ≠ u.val := fun h => u.property (h ▸ hzS)
    have hzv : z ≠ v.val := fun h => v.property (h ▸ hzS)
    -- Walk backward along `q.takeUntil z` to its last vertex outside `S`, and forward along
    -- `q.dropUntil z` to its first vertex outside `S`: BOTH must equal `p`, contradicting `Nodup`!
    let q1 := q.takeUntil z hz
    let q2 := q.dropUntil z hz
    -- Helper: any walk from `a ∈ S` to `b ∉ S` hits `p` in `walk.support.tail`!
    have hhit : ∀ {a b : V} (w : G.Walk a b), a ∈ S → b ∉ S → p ∈ w.support.tail := by
      intro a b w
      induction w with
      | nil => intro ha hb; exact absurd ha hb
      | @cons a r b hadj w' ih =>
        intro ha hb
        by_cases hrS : r ∈ S
        · rw [Walk.support_cons, List.tail_cons]
          have hmem := ih hrS hb
          cases w' with
          | nil => simp at hmem
          | cons _ _ => exact List.mem_cons_of_mem _ hmem
        · have hrp : r = p := hportal a ha r hrS hadj
          rw [Walk.support_cons, List.tail_cons, ← hrp]
          exact Walk.start_mem_support w'
    have hp_q2 : p ∈ q2.support.tail := hhit q2 hzS v.property
    have hp_q1 : p ∈ q1.support := by
      have hp_rev : p ∈ q1.reverse.support.tail := hhit q1.reverse hzS u.property
      have hp_rev' : p ∈ q1.reverse.support := List.mem_of_mem_tail hp_rev
      rwa [Walk.support_reverse, List.mem_reverse] at hp_rev'
    have hcat : q1.append q2 = q := Walk.take_spec q hz
    have hnd' : (q1.append q2).support.Nodup := hcat.symm ▸ hq_nd
    rw [Walk.support_append] at hnd'
    exact (List.nodup_append.mp hnd').2.2 p hp_q1 p hp_q2 rfl
  have hwalk : ∀ {s t : V} (w : G.Walk s t), (∀ r ∈ w.support, r ∉ S) →
      ∀ (hs : s ∉ S) (ht : t ∉ S), (G.induce Sᶜ).Reachable ⟨s, hs⟩ ⟨t, ht⟩ := by
    intro s t w
    induction w with
    | nil => intro _ _ _; exact Reachable.refl _
    | @cons s r t hadj w' ih =>
      intro hall hs ht
      have hr : r ∉ S := hall r (by simp)
      exact (Adj.reachable (show (G.induce Sᶜ).Adj ⟨s, hs⟩ ⟨r, hr⟩ from hadj)).trans
        (ih (fun o ho => hall o (List.mem_cons_of_mem _ ho)) hr ht)
  exact hwalk q hno_S u.property v.property

/-- Helper: extract 2 distinct neighbors from `G.degree w = 2`. -/
private lemma exists_two_neighbors_of_deg2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V} (hd : G.degree w = 2) :
    ∃ a b : V, G.Adj w a ∧ G.Adj w b ∧ a ≠ b ∧ ∀ z, G.Adj w z → z = a ∨ z = b := by
  rw [← G.card_neighborFinset_eq_degree] at hd
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hd
  refine ⟨a, b, ?_, ?_, hab, ?_⟩
  · exact (mem_neighborFinset G w a).mp (by rw [heq]; simp)
  · exact (mem_neighborFinset G w b).mp (by rw [heq]; simp)
  · intro z hz
    have hm : z ∈ ({a, b} : Finset V) := heq ▸ (mem_neighborFinset G w z).mpr hz
    simpa using hm

/-- Helper: extract the 3rd neighbor from `G.degree a = 3` given 2 known distinct neighbors `w, b`. -/
private lemma exists_third_neighbor_of_deg3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a w b : V} (hd : G.degree a = 3)
    (haw : G.Adj a w) (hab : G.Adj a b) (hwb : w ≠ b) :
    ∃ x : V, G.Adj a x ∧ x ≠ w ∧ x ≠ b ∧ ∀ z, G.Adj a z → z = w ∨ z = b ∨ z = x := by
  rw [← G.card_neighborFinset_eq_degree] at hd
  have hsub : ({w, b} : Finset V) ⊆ G.neighborFinset a := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact (mem_neighborFinset G a _).mpr (by assumption)
  have hsdiff_card : (G.neighborFinset a \ {w, b}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hwb, hd]
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hx_mem : x ∈ G.neighborFinset a \ {w, b} := by rw [hx_eq]; exact Finset.mem_singleton_self x
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hx_mem
  refine ⟨x, hx_mem.1, hx_mem.2.1, hx_mem.2.2, ?_⟩
  intro z hz
  by_cases hzw : z = w
  · exact Or.inl hzw
  · by_cases hzb : z = b
    · exact Or.inr (Or.inl hzb)
    · right; right
      have hz_s : z ∈ G.neighborFinset a \ {w, b} :=
        Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G a z).mpr hz, by simp [hzw, hzb]⟩
      rw [hx_eq, Finset.mem_singleton] at hz_s
      exact hz_s

/-- **Floor-Half Path Decomposition for ALL Connected Subcubic Graphs (`Δ ≤ 3`, except `K₃`):**
Every connected finite simple graph `G` on `n ≥ 2` vertices with `Δ(G) ≤ 3` (other than `K₃`)
admits a path-list decomposition of length `≤ n / 2`! -/
theorem subcubic_floor_half_paths :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.Connected → (∀ v : V, G.degree v ≤ 3) →
      2 ≤ n → ¬ (n = 3 ∧ ∀ v : V, G.degree v = 2) →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ n / 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard hConn hMax hn2 hnotK3
    by_cases hn3 : n ≤ 3
    · obtain ⟨L, hDec, hlen⟩ := subcubic_base_le3 G hConn (by omega) (by omega) (by rwa [hcard])
      exact ⟨L, hDec, by omega⟩
    have hn4 : 4 ≤ n := by omega
    -- Check number of even-degree vertices
    let E := Finset.univ.filter (fun v : V => Even (G.degree v))
    by_cases hE0 : E.card = 0
    · have hodd : ∀ v : V, Odd (G.degree v) := by
        intro v
        have hnot : v ∉ E := by rw [Finset.card_eq_zero.mp hE0]; exact Finset.notMem_empty v
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact Nat.not_even_iff_odd.mp hnot
      obtain ⟨L, hDec, hlen, _⟩ := lovasz_all_odd_list G hodd
      exact ⟨L, hDec, by rw [hlen, hcard]⟩
    by_cases hE1 : E.card = 1
    · obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hE1
      have hz_mem : z ∈ E := by rw [hz_eq]; exact Finset.mem_singleton_self z
      have hz : Even (G.degree z) := (Finset.mem_filter.mp hz_mem).2
      have hodd : ∀ v : V, v ≠ z → Odd (G.degree v) := by
        intro v hvz
        have hnot : v ∉ E := by rw [hz_eq, Finset.mem_singleton]; exact hvz
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact Nat.not_even_iff_odd.mp hnot
      obtain ⟨L, hDec, hlen, _, _⟩ := lovasz_one_even_list G z hz hodd
      exact ⟨L, hDec, by rw [hlen, hcard]⟩
    by_cases h2reg : ∀ v : V, G.degree v = 2
    · obtain ⟨L, hDec, hlen⟩ := path_decomp_two_of_two_regular G hConn h2reg
      exact ⟨L, hDec, by omega⟩
    -- Now `E.card ≥ 2` and `G` is connected, `n ≥ 4`, `Δ ≤ 3`, NOT 2-regular!
    have hEpos : E.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hwE⟩ := hEpos
    have hdeg_pos : ∀ v : V, 1 ≤ G.degree v := by
      intro v
      obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
      obtain ⟨p⟩ := hConn v u
      cases p with
      | nil => exact absurd rfl huv.symm
      | cons hadj _ =>
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset G v _).mpr hadj⟩
    have hw_deg2 : G.degree w = 2 := by
      have hev : Even (G.degree w) := (Finset.mem_filter.mp hwE).2
      have hle := hMax w
      have hge := hdeg_pos w
      rcases hev with ⟨m, hm⟩; omega
    obtain ⟨a, b, hwa, hwb, hab, hNw⟩ := exists_two_neighbors_of_deg2 hw_deg2
    by_cases hnab : ¬G.Adj a b
    · -- Case 1: non-triangle degree-2 vertex `w`! Contract `w` to `G'` on `n - 1` vertices!
      let G' := contractDeg2 G w a b hwa.ne.symm hwb.ne.symm hab
      classical
      have hcard' : Fintype.card {x : V // x ≠ w} = n - 1 := by
        rw [card_subtype_ne w, hcard]
      have hConn' : G'.Connected := connected_contractDeg2 G hConn w a b hwa.ne.symm hwb.ne.symm hab hNw
      have hMax' : ∀ u : {x : V // x ≠ w}, G'.degree u ≤ 3 := fun u => by
        rw [degree_contractDeg2 hwa hwb hab hnab hNw u]; exact hMax u.val
      have hnotK3' : ¬ (n - 1 = 3 ∧ ∀ u : {x : V // x ≠ w}, G'.degree u = 2) := by
        rintro ⟨_, hall2⟩
        apply h2reg
        intro v
        by_cases hvw : v = w
        · rwa [hvw]
        · have := hall2 ⟨v, hvw⟩
          rwa [degree_contractDeg2 hwa hwb hab hnab hNw ⟨v, hvw⟩] at this
      obtain ⟨L', hDec', hlen'⟩ := ih (n - 1) (by omega) G' hcard' hConn' hMax' (by omega) hnotK3'
      obtain ⟨L, hDec, hew0, hL_eq⟩ := subdivide_deg2_list hwa hwb hnab hNw hDec'
      have hlen_eq : L.length = L'.length := by
        have h1 := sum_endCount_eq_two_mul_length L
        have h2 := sum_endCount_eq_two_mul_length L'
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), hew0, zero_add] at h1
        have hsum : ∑ v ∈ Finset.univ.erase w, endCount L v = ∑ u : {x : V // x ≠ w}, endCount L' u := by
          refine (Finset.sum_bij (fun (u : {x : V // x ≠ w}) _ => u.val)
            (fun u _ => Finset.mem_erase.mpr ⟨u.property, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Subtype.val_injective h)
            (fun v hv => ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
            (fun u _ => (hL_eq u).symm)).symm
        omega
      exact ⟨L, hDec, by omega⟩
    · -- Case 2: `G.Adj a b` (a triangle `{w, a, b}` with `deg(w) = 2`)!
      push Not at hnab
      have ha_ge2 : 2 ≤ G.degree a := by
        rw [← G.card_neighborFinset_eq_degree]
        have hsub : ({w, b} : Finset V) ⊆ G.neighborFinset a := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> rw [hz]
          · exact (mem_neighborFinset G a w).mpr hwa.symm
          · exact (mem_neighborFinset G a b).mpr hnab
        calc 2 = ({w, b} : Finset V).card := (Finset.card_pair hwb.ne).symm
          _ ≤ (G.neighborFinset a).card := Finset.card_le_card hsub
      have hb_ge2 : 2 ≤ G.degree b := by
        rw [← G.card_neighborFinset_eq_degree]
        have hsub : ({w, a} : Finset V) ⊆ G.neighborFinset b := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> rw [hz]
          · exact (mem_neighborFinset G b w).mpr hwb.symm
          · exact (mem_neighborFinset G b a).mpr hnab.symm
        calc 2 = ({w, a} : Finset V).card := (Finset.card_pair hwa.ne).symm
          _ ≤ (G.neighborFinset b).card := Finset.card_le_card hsub
      -- Helper for hanging `K_3` (`deg(b) = 2, deg(a) = 3`):
      have h_hanging_K3 : ∀ {a₀ b₀ : V},
          G.Adj w a₀ → G.Adj w b₀ → G.Adj a₀ b₀ →
          (∀ z, G.Adj w z → z = a₀ ∨ z = b₀) →
          G.degree b₀ = 2 → G.degree a₀ = 3 →
          ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ n / 2 := by
        intro a₀ b₀ hwa₀ hwb₀ hab₀ hNw₀ hb₀2 ha₀3
        have hNb₀ : ∀ z, G.Adj b₀ z → z = w ∨ z = a₀ := by
          have hsub : ({w, a₀} : Finset V) ⊆ G.neighborFinset b₀ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz <;> rw [hz]
            · exact (mem_neighborFinset G b₀ w).mpr hwb₀.symm
            · exact (mem_neighborFinset G b₀ a₀).mpr hab₀.symm
          have heq : ({w, a₀} : Finset V) = G.neighborFinset b₀ :=
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwa₀.ne, card_neighborFinset_eq_degree, hb₀2])
          intro z hz
          have hm : z ∈ ({w, a₀} : Finset V) := heq ▸ (mem_neighborFinset G b₀ z).mpr hz
          simpa using hm
        -- Delete `S = {w, b₀}`: portal is `a₀`!
        let S : Set V := {z | z = w ∨ z = b₀}
        let G' := G.induce Sᶜ
        classical
        have ha₀_notS : a₀ ∉ S := by
          simp only [S, Set.mem_ofPred_eq, not_or]
          exact ⟨hwa₀.ne.symm, hab₀.ne⟩
        have hConn' : G'.Connected := by
          refine connected_induce_compl_of_portal hConn S a₀ ha₀_notS ?_
          intro x hx y hy hxy
          rcases hx with rfl | rfl
          · rcases hNw₀ y hxy with rfl | rfl
            · rfl
            · exact absurd (Or.inr rfl) hy
          · rcases hNb₀ y hxy with rfl | rfl
            · exact absurd (Or.inl rfl) hy
            · rfl
        have hcard' : Fintype.card (Sᶜ : Set V) = n - 2 := by
          have h1 : Fintype.card (Sᶜ : Set V) = (Finset.univ.filter (fun z : V => z ≠ w ∧ z ≠ b₀)).card := by
            rw [Fintype.card_subtype]
            congr 1; ext z; simp [S, not_or]
          have h2 : Finset.univ.filter (fun z : V => z ≠ w ∧ z ≠ b₀) = (Finset.univ.erase w).erase b₀ := by
            ext z; simp [and_comm]
          rw [h1, h2]
          have hb_mem : b₀ ∈ (Finset.univ : Finset V).erase w := Finset.mem_erase.mpr ⟨hwb₀.ne.symm, Finset.mem_univ _⟩
          have h3 := Finset.card_erase_add_one hb_mem
          have h4 := Finset.card_erase_add_one (Finset.mem_univ w)
          rw [Finset.card_univ, hcard] at h4
          omega
        have hMax' : ∀ u : (Sᶜ : Set V), G'.degree u ≤ 3 := by
          intro u
          rw [← G'.card_neighborFinset_eq_degree]
          have hle : (G'.neighborFinset u).card ≤ (G.neighborFinset u.val).card := by
            calc (G'.neighborFinset u).card
                = ((G'.neighborFinset u).image Subtype.val).card :=
                  (Finset.card_image_of_injective _ Subtype.val_injective).symm
              _ ≤ (G.neighborFinset u.val).card := by
                  refine Finset.card_le_card fun z hz => ?_
                  rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
                  exact (mem_neighborFinset G u.val r.val).mpr ((mem_neighborFinset G' u r).mp hr)
          rw [card_neighborFinset_eq_degree] at hle
          exact le_trans hle (hMax u.val)
        have hdeg_a₀' : G'.degree ⟨a₀, ha₀_notS⟩ = 1 := by
          obtain ⟨x, hax, hxw, hxb, hNa₀⟩ := exists_third_neighbor_of_deg3 ha₀3 hwa₀.symm hab₀ hwb₀.ne
          have hx_notS : x ∉ S := by simp [S, hxw, hxb]
          rw [← G'.card_neighborFinset_eq_degree]
          have hN : G'.neighborFinset ⟨a₀, ha₀_notS⟩ = {⟨x, hx_notS⟩} := by
            ext u
            rw [mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro hu
              rcases hNa₀ u.val hu with h | h | h
              · exact absurd (Or.inl h) u.property
              · exact absurd (Or.inr h) u.property
              · exact Subtype.ext h
            · rintro rfl; exact hax
          rw [hN, Finset.card_singleton]
        have hnotK3' : ¬ (n - 2 = 3 ∧ ∀ u : (Sᶜ : Set V), G'.degree u = 2) := by
          rintro ⟨_, hall2⟩; have := hall2 ⟨a₀, ha₀_notS⟩; omega
        obtain ⟨L', hDec', hlen'⟩ := ih (n - 2) (by omega) G' hcard' hConn' hMax' (by omega) hnotK3'
        -- `a₀'` has degree 1 (odd!) in `G'`, so `1 ≤ endCount L' a₀'`!
        have hend_pos : 1 ≤ endCount L' ⟨a₀, ha₀_notS⟩ :=
          one_le_endCount_of_odd_degree hDec' (by rw [hdeg_a₀']; exact ⟨0, by omega⟩)
        obtain ⟨P, Lrest, hPa, _, _, hpd_fn, hunion', hlen_p, _⟩ :=
          extract_piece L' (fun Q => decide (⟨a₀, ha₀_notS⟩ = Q.fst ∨ ⟨a₀, ha₀_notS⟩ = Q.snd))
            (by unfold endCount at hend_pos; omega)
        obtain ⟨hpd_rest, hdisj_P⟩ := hpd_fn hDec'.1
        obtain ⟨P', hP'_snd, hP'_e, _⟩ := orient_snd P ⟨a₀, ha₀_notS⟩ (of_decide_eq_true hPa)
        -- Map `P'` and `Lrest` into `G` via `indHom G Sᶜ`
        let f : G' →g G := indHom G Sᶜ
        have hf : Function.Injective f := indHom_injective G Sᶜ
        have hf_snd : f P'.snd = a₀ := by rw [hP'_snd]; rfl
        let pG : G.Walk (f P'.fst) a₀ := (P'.walk.map f).copy rfl hf_snd
        have hpG_supp : pG.support = P'.walk.support.map Subtype.val := by
          dsimp only [pG]
          rw [Walk.support_copy, Walk.support_map]
          rfl
        have hpG_path : pG.IsPath := by
          rw [Walk.isPath_def, hpG_supp]
          exact P'.isPath.support_nodup.map Subtype.val_injective
        have hpG_not_wb : w ∉ pG.support ∧ b₀ ∉ pG.support := by
          rw [hpG_supp]
          refine ⟨fun hm => ?_, fun hm => ?_⟩
          · rcases List.mem_map.mp hm with ⟨z, _, hz⟩; exact z.property (Or.inl hz)
          · rcases List.mem_map.mp hm with ⟨z, _, hz⟩; exact z.property (Or.inr hz)
        let tail : G.Walk a₀ b₀ := Walk.cons hwa₀.symm (Walk.cons hwb₀ Walk.nil)
        have htail_path : tail.IsPath := by
          rw [Walk.isPath_def]; simp [tail, hwa₀.ne.symm, hab₀.ne, hwb₀.ne]
        have hQa_path : (pG.append tail).IsPath := by
          refine isPath_append_tail hpG_path htail_path ?_
          intro z hz
          simp only [tail, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl; exact hpG_not_wb.1; exact hpG_not_wb.2
        let Qa : PathPiece G := ⟨f P'.fst, b₀, pG.append tail, hQa_path,
          fun h => P'.fst.property (Or.inr h)⟩
        let Qab : PathPiece G := ⟨a₀, b₀, Walk.cons hab₀ Walk.nil,
          by rw [Walk.isPath_def]; simp [hab₀.ne], hab₀.ne⟩
        let LrestG : List (PathPiece G) := Lrest.map (PathPiece.map f hf)
        have hQa_edges : Qa.walk.toSubgraph.edgeSet =
            (Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet) ∪ {s(a₀, w), s(w, b₀)} := by
          ext e
          have hpG_e : pG.toSubgraph.edgeSet = Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet := by
            rw [← hP'_e]
            ext e1
            rw [Walk.mem_edges_toSubgraph]
            dsimp only [pG]
            rw [Walk.edges_copy, Walk.edges_map, List.mem_map]
            simp only [Set.mem_image, Walk.mem_edges_toSubgraph, f, indHom]; rfl
          simp only [Qa, tail, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons,
            Walk.edges_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          rw [← Walk.mem_edges_toSubgraph, hpG_e]
        have hQab_edges : Qab.walk.toSubgraph.edgeSet = {s(a₀, b₀)} := by
          ext e; simp [Qab]
        have hrest_edges : edgeUnion LrestG = Sym2.map Subtype.val '' edgeUnion Lrest := by
          rw [edgeUnion_map]; rfl
        have hno_wb_img : ∀ (T : Set (Sym2 (Sᶜ : Set V))),
            ∀ e ∈ Sym2.map Subtype.val '' T, w ∉ e ∧ b₀ ∉ e := by
          intro T e he; rcases he with ⟨e0, _, rfl⟩
          induction e0 using Sym2.ind with | _ r s =>
          simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
          exact ⟨⟨fun h => r.property (Or.inl h.symm), fun h => s.property (Or.inl h.symm)⟩,
                 ⟨fun h => r.property (Or.inr h.symm), fun h => s.property (Or.inr h.symm)⟩⟩
        have hinj_s : Function.Injective (Sym2.map (Subtype.val : (Sᶜ : Set V) → V)) :=
          Sym2.map.injective Subtype.val_injective
        refine ⟨Qa :: Qab :: LrestG, ⟨?_, ?_⟩, by simp [LrestG]; omega⟩
        · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
          refine ⟨?_, ?_, hpd_rest.map f hf⟩
          · intro Q hQ
            rcases List.mem_cons.mp hQ with rfl | hQR
            · rw [hQa_edges, hQab_edges, Set.disjoint_union_left]
              refine ⟨?_, ?_⟩
              · rw [Set.disjoint_left]; intro e h1 h2
                rw [Set.mem_singleton_iff] at h2; subst h2
                exact (hno_wb_img _ _ h1).2 (by simp)
              · rw [Set.disjoint_left]; intro e h1 h2
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2; subst h2
                rcases h1 with h | h <;>
                  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
                · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hwb₀.ne h2.symm; exact hwa₀.ne h1.symm
                · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hwa₀.ne h1.symm; exact hab₀.ne h1
            · have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion LrestG :=
                fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
              refine Disjoint.mono_right hQsub ?_
              rw [hQa_edges, hrest_edges, Set.disjoint_union_left]
              refine ⟨(Set.disjoint_image_iff hinj_s).mpr hdisj_P, ?_⟩
              rw [Set.disjoint_left]; intro e h1 h2
              have h := hno_wb_img _ e h2
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
              rcases h1 with rfl | rfl; exact h.1 (by simp); exact h.1 (by simp)
          · intro Q hQR
            have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion LrestG :=
              fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
            refine Disjoint.mono_right hQsub ?_
            rw [hQab_edges, hrest_edges, Set.disjoint_left]
            intro e h1 h2; rw [Set.mem_singleton_iff] at h1; subst h1
            exact (hno_wb_img _ _ h2).2 (by simp)
        · rw [edgeUnion_cons, edgeUnion_cons, hQa_edges, hQab_edges, hrest_edges]
          ext e
          induction e using Sym2.ind with | _ p q =>
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
          constructor
          · rintro ((h1 | h2 | h3) | (h4 | h5))
            · rcases h1 with ⟨e0, he0, heq⟩
              have heG' : e0 ∈ G'.edgeSet := by rw [← hDec'.2, hunion']; exact Or.inl he0
              induction e0 using Sym2.ind with | _ r s =>
              simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact heG'; exact heG'.symm
            · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h2
              rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hwa₀.symm; exact hwa₀
            · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h3
              rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hwb₀; exact hwb₀.symm
            · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h4
              rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab₀; exact hab₀.symm
            · rcases h5 with ⟨e0, he0, heq⟩
              have heG' : e0 ∈ G'.edgeSet := by rw [← hDec'.2, hunion']; exact Or.inr he0
              induction e0 using Sym2.ind with | _ r s =>
              simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact heG'; exact heG'.symm
          · intro hpq
            by_cases hpS : p ∈ S
            · rcases hpS with rfl | rfl
              · rcases hNw₀ q hpq with rfl | rfl
                · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
                · exact Or.inl (Or.inr (Or.inr rfl))
              · rcases hNb₀ q hpq with rfl | rfl
                · exact Or.inl (Or.inr (Or.inr Sym2.eq_swap))
                · exact Or.inr (Or.inl Sym2.eq_swap)
            · by_cases hqS : q ∈ S
              · rcases hqS with rfl | rfl
                · rcases hNw₀ p hpq.symm with rfl | rfl
                  · exact Or.inl (Or.inr (Or.inl rfl))
                  · exact Or.inl (Or.inr (Or.inr Sym2.eq_swap))
                · rcases hNb₀ p hpq.symm with rfl | rfl
                  · exact Or.inl (Or.inr (Or.inr rfl))
                  · exact Or.inr (Or.inl rfl)
              · have heG' : s(⟨p, hpS⟩, ⟨q, hqS⟩) ∈ edgeUnion L' := by rw [hDec'.2]; exact hpq
                rw [hunion'] at heG'
                rcases heG' with h1 | h2
                · exact Or.inl (Or.inl ⟨s(⟨p, hpS⟩, ⟨q, hqS⟩), h1, rfl⟩)
                · exact Or.inr (Or.inr ⟨s(⟨p, hpS⟩, ⟨q, hqS⟩), h2, rfl⟩)
      -- Now split on `deg(a)` and `deg(b)`!
      by_cases hb2 : G.degree b = 2
      · have ha3 : G.degree a = 3 := by
          by_contra ha_ne3
          have ha2 : G.degree a = 2 := by have := hMax a; omega
          -- If both `deg(a) = 2` and `deg(b) = 2`, then `{w, a, b}` is disconnected from `V \ {w, a, b}`!
          have hNa2 : ∀ z, G.Adj a z → z = w ∨ z = b := by
            have hsub : ({w, b} : Finset V) ⊆ G.neighborFinset a := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hz | hz <;> rw [hz]
              · exact (mem_neighborFinset G a w).mpr hwa.symm
              · exact (mem_neighborFinset G a b).mpr hnab
            have heq : ({w, b} : Finset V) = G.neighborFinset a := Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_pair hwb.ne, card_neighborFinset_eq_degree, ha2])
            intro z hz
            have hm : z ∈ ({w, b} : Finset V) := heq ▸ (mem_neighborFinset G a z).mpr hz
            simpa using hm
          have hNb2 : ∀ z, G.Adj b z → z = w ∨ z = a := by
            have hsub : ({w, a} : Finset V) ⊆ G.neighborFinset b := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hz | hz <;> rw [hz]
              · exact (mem_neighborFinset G b w).mpr hwb.symm
              · exact (mem_neighborFinset G b a).mpr hnab.symm
            have heq : ({w, a} : Finset V) = G.neighborFinset b := Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_pair hwa.ne, card_neighborFinset_eq_degree, hb2])
            intro z hz
            have hm : z ∈ ({w, a} : Finset V) := heq ▸ (mem_neighborFinset G b z).mpr hz
            simpa using hm
          have hne_u : ({w, a, b} : Finset V) ≠ Finset.univ := by
            intro h; have hc := congrArg Finset.card h
            have hcard3 : ({w, a, b} : Finset V).card ≤ 3 :=
              le_trans (Finset.card_insert_le _ _) (by rw [Finset.card_pair hab])
            rw [Finset.card_univ, hcard] at hc; omega
          obtain ⟨u, hu_not⟩ : ∃ u : V, u ∉ ({w, a, b} : Finset V) := by
            by_contra h; push Not at h; exact hne_u (Finset.eq_univ_iff_forall.mpr h)
          obtain ⟨p⟩ := hConn w u
          have hstay : ∀ {s t : V} (q : G.Walk s t), s ∈ ({w, a, b} : Finset V) → t ∈ ({w, a, b} : Finset V) := by
            intro s t q; induction q with
            | nil => exact id
            | @cons s r t hadj _ ih =>
              intro hs; apply ih
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
              rcases hs with rfl | rfl | rfl
              · rcases hNw r hadj with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
              · rcases hNa2 r hadj with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)
              · rcases hNb2 r hadj with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
          exact hu_not (hstay p (by simp))
        exact h_hanging_K3 hwa hwb hnab hNw hb2 ha3
      · by_cases ha2 : G.degree a = 2
        · have hb3 : G.degree b = 3 := by have := hMax b; omega
          exact h_hanging_K3 hwb hwa hnab.symm (fun z hz => (hNw z hz).symm) ha2 hb3
        · -- Both `deg(a) = 3` and `deg(b) = 3`!
          have ha3 : G.degree a = 3 := by have := hMax a; omega
          have hb3 : G.degree b = 3 := by have := hMax b; omega
          obtain ⟨x, hax, hxw, hxb, hNa⟩ := exists_third_neighbor_of_deg3 ha3 hwa.symm hnab hwb.ne
          obtain ⟨y, hby, hyw, hya, hNb⟩ := exists_third_neighbor_of_deg3 hb3 hwb.symm hnab.symm hwa.ne
          by_cases hxy : x = y
          · -- Hanging `K_4 - e` at `x` (`N(w) = {a, b}`, `N(a) = {w, b, x}`, `N(b) = {w, a, x}`)!
            subst hxy
            by_cases hn4_eq : n = 4
            · -- Explicit 2 paths on `K_4 - e` (`V = {w, a, b, x}`): `w — a — x — b` and `w — b — a`!
              have hall4 : ∀ z : V, z = w ∨ z = a ∨ z = b ∨ z = x := by
                have h4 : ({w, a, b, x} : Finset V) = Finset.univ := by
                  refine Finset.eq_univ_of_card _ ?_
                  rw [Finset.card_insert_of_notMem (by simp [hwa.ne, hwb.ne, hxw.symm]),
                    Finset.card_insert_of_notMem (by simp [hab, hax.ne]),
                    Finset.card_pair hxb.symm, hcard, hn4_eq]
                intro z; have hz : z ∈ ({w, a, b, x} : Finset V) := h4 ▸ Finset.mem_univ z
                simpa using hz
              let P1 : PathPiece G := ⟨w, b, Walk.cons hwa (Walk.cons hax (Walk.cons hby.symm Walk.nil)),
                by rw [Walk.isPath_def]; simp [hwa.ne, hxw.symm, hwb.ne, hax.ne, hab, hxb], hwb.ne⟩
              let P2 : PathPiece G := ⟨w, a, Walk.cons hwb (Walk.cons hnab.symm Walk.nil),
                by rw [Walk.isPath_def]; simp [hwb.ne, hwa.ne, hab.symm], hwa.ne⟩
              refine ⟨[P1, P2], ⟨?_, ?_⟩, by simp; omega⟩
              · rw [PairwiseEdgeDisj, List.pairwise_cons]
                refine ⟨fun Q hQ => ?_, List.pairwise_singleton _ _⟩
                rw [List.mem_singleton] at hQ; subst hQ
                rw [Set.disjoint_left]; intro e h1 h2
                simp only [P1, P2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at h1 h2
                rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;>
                  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
                · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hab h2; exact hwb.ne h1
                · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hwb.ne h1; exact hwa.ne h1
                · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hwa.ne h1.symm; exact hab h1
                · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab h1; exact hxb h2
                · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxw h1; exact hxb h1
                · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxb h1; exact hax.ne h1.symm
              · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty]
                ext e
                induction e using Sym2.ind with | _ p q =>
                simp only [P1, P2, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons,
                  Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, SimpleGraph.mem_edgeSet]
                constructor
                · rintro ((h | h | h) | (h | h)) <;>
                    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
                  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hwa; exact hwa.symm
                  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hax; exact hax.symm
                  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hby.symm; exact hby
                  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hwb; exact hwb.symm
                  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnab.symm; exact hnab
                · intro hpq
                  rcases hall4 p with hp | hp | hp | hp <;> rcases hall4 q with hq | hq | hq | hq <;>
                    rw [hp, hq] at hpq ⊢
                  · exact absurd rfl hpq.ne
                  · exact Or.inl (Or.inl rfl)
                  · exact Or.inr (Or.inl rfl)
                  · rcases hNw x hpq with h | h; exact absurd h hax.ne.symm; exact absurd h hxb
                  · exact Or.inl (Or.inl Sym2.eq_swap)
                  · exact absurd rfl hpq.ne
                  · exact Or.inr (Or.inr Sym2.eq_swap)
                  · exact Or.inl (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inl Sym2.eq_swap)
                  · exact Or.inr (Or.inr rfl)
                  · exact absurd rfl hpq.ne
                  · exact Or.inl (Or.inr (Or.inr Sym2.eq_swap))
                  · rcases hNw x hpq.symm with h | h; exact absurd h hax.ne.symm; exact absurd h hxb
                  · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
                  · exact Or.inl (Or.inr (Or.inr rfl))
                  · exact absurd rfl hpq.ne
            · -- `n ≥ 5`: delete `S = {w, a, b}` (portal `x`)!
              have hn5 : 5 ≤ n := by omega
              let S : Set V := {z | z = w ∨ z = a ∨ z = b}
              let G' := G.induce Sᶜ
              classical
              have hx_notS : x ∉ S := by
                simp only [S, Set.mem_ofPred_eq, not_or]; exact ⟨hxw, hax.ne.symm, hxb⟩
              have hConn' : G'.Connected := by
                refine connected_induce_compl_of_portal hConn S x hx_notS ?_
                intro r hr t ht hrt
                rcases hr with rfl | rfl | rfl
                · rcases hNw t hrt with rfl | rfl
                  · exact absurd (Or.inr (Or.inl rfl)) ht
                  · exact absurd (Or.inr (Or.inr rfl)) ht
                · rcases hNa t hrt with rfl | rfl | rfl
                  · exact absurd (Or.inl rfl) ht
                  · exact absurd (Or.inr (Or.inr rfl)) ht
                  · rfl
                · rcases hNb t hrt with rfl | rfl | rfl
                  · exact absurd (Or.inl rfl) ht
                  · exact absurd (Or.inr (Or.inl rfl)) ht
                  · rfl
              have hcard' : Fintype.card (Sᶜ : Set V) = n - 3 := by
                have h1 : Fintype.card (Sᶜ : Set V) =
                    (Finset.univ.filter (fun z : V => z ≠ w ∧ z ≠ a ∧ z ≠ b)).card := by
                  rw [Fintype.card_subtype]; congr 1; ext z; simp [S, not_or]
                have h2 : Finset.univ.filter (fun z : V => z ≠ w ∧ z ≠ a ∧ z ≠ b) =
                    ((Finset.univ.erase w).erase a).erase b := by
                  ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
                rw [h1, h2]
                have ha_m : a ∈ (Finset.univ : Finset V).erase w := Finset.mem_erase.mpr ⟨hwa.ne.symm, Finset.mem_univ _⟩
                have hb_m : b ∈ ((Finset.univ : Finset V).erase w).erase a :=
                  Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hwb.ne.symm, Finset.mem_univ _⟩⟩
                have h3 := Finset.card_erase_add_one hb_m
                have h4 := Finset.card_erase_add_one ha_m
                have h5 := Finset.card_erase_add_one (Finset.mem_univ w)
                rw [Finset.card_univ, hcard] at h5
                omega
              have hMax' : ∀ u : (Sᶜ : Set V), G'.degree u ≤ 3 := by
                intro u
                rw [← G'.card_neighborFinset_eq_degree]
                have hle : (G'.neighborFinset u).card ≤ (G.neighborFinset u.val).card := by
                  calc (G'.neighborFinset u).card
                      = ((G'.neighborFinset u).image Subtype.val).card :=
                        (Finset.card_image_of_injective _ Subtype.val_injective).symm
                    _ ≤ (G.neighborFinset u.val).card := by
                        refine Finset.card_le_card fun z hz => ?_
                        rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
                        exact (mem_neighborFinset G u.val r.val).mpr ((mem_neighborFinset G' u r).mp hr)
                rw [card_neighborFinset_eq_degree] at hle
                exact le_trans hle (hMax u.val)
              have hdeg_x' : G'.degree ⟨x, hx_notS⟩ = 1 := by
                have hx_ge1 : 1 ≤ G'.degree ⟨x, hx_notS⟩ := by
                  obtain ⟨u, hux⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card (Sᶜ : Set V)) ⟨x, hx_notS⟩
                  obtain ⟨p⟩ := hConn' ⟨x, hx_notS⟩ u
                  cases p with
                  | nil => exact absurd rfl hux.symm
                  | cons hadj _ =>
                    rw [← G'.card_neighborFinset_eq_degree]
                    exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset G' _ _).mpr hadj⟩
                have hx_le1 : G'.degree ⟨x, hx_notS⟩ ≤ 1 := by
                  have hsub : (G'.neighborFinset ⟨x, hx_notS⟩).image Subtype.val ⊆ G.neighborFinset x \ {a, b} := by
                    intro z hz
                    rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
                    refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G x u.val).mpr ((mem_neighborFinset G' _ u).mp hu), ?_⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun h => u.property (Or.inr (Or.inl h)), fun h => u.property (Or.inr (Or.inr h))⟩
                  have hab_sub : ({a, b} : Finset V) ⊆ G.neighborFinset x := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with hz | hz <;> rw [hz]
                    · exact (mem_neighborFinset G x a).mpr hax.symm
                    · exact (mem_neighborFinset G x b).mpr hby.symm
                  have h1 := Finset.card_le_card hsub
                  rw [Finset.card_image_of_injective _ Subtype.val_injective,
                    G'.card_neighborFinset_eq_degree, Finset.card_sdiff_of_subset hab_sub,
                    G.card_neighborFinset_eq_degree, Finset.card_pair hab] at h1
                  have := hMax x; omega
                omega
              have hnotK3' : ¬ (n - 3 = 3 ∧ ∀ u : (Sᶜ : Set V), G'.degree u = 2) := by
                rintro ⟨_, hall2⟩; have := hall2 ⟨x, hx_notS⟩; omega
              obtain ⟨L', hDec', hlen'⟩ := ih (n - 3) (by omega) G' hcard' hConn' hMax' (by omega) hnotK3'
              have hend_pos : 1 ≤ endCount L' ⟨x, hx_notS⟩ :=
                one_le_endCount_of_odd_degree hDec' (by rw [hdeg_x']; exact ⟨0, by omega⟩)
              obtain ⟨P, Lrest, hPx, _, _, hpd_fn, hunion', hlen_p, _⟩ :=
                extract_piece L' (fun Q => decide (⟨x, hx_notS⟩ = Q.fst ∨ ⟨x, hx_notS⟩ = Q.snd))
                  (by unfold endCount at hend_pos; omega)
              obtain ⟨hpd_rest, hdisj_P⟩ := hpd_fn hDec'.1
              obtain ⟨P', hP'_snd, hP'_e, _⟩ := orient_snd P ⟨x, hx_notS⟩ (of_decide_eq_true hPx)
              let f : G' →g G := indHom G Sᶜ
              have hf : Function.Injective f := indHom_injective G Sᶜ
              have hf_snd : f P'.snd = x := by rw [hP'_snd]; rfl
              let pG : G.Walk (f P'.fst) x := (P'.walk.map f).copy rfl hf_snd
              have hpG_supp : pG.support = P'.walk.support.map Subtype.val := by
                dsimp only [pG]
                rw [Walk.support_copy, Walk.support_map]
                rfl
              have hpG_path : pG.IsPath := by
                rw [Walk.isPath_def, hpG_supp]
                exact P'.isPath.support_nodup.map Subtype.val_injective
              have hpG_not_S : w ∉ pG.support ∧ a ∉ pG.support ∧ b ∉ pG.support := by
                rw [hpG_supp]
                refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
                · rcases List.mem_map.mp hm with ⟨z, _, hz⟩; exact z.property (Or.inl hz)
                · rcases List.mem_map.mp hm with ⟨z, _, hz⟩; exact z.property (Or.inr (Or.inl hz))
                · rcases List.mem_map.mp hm with ⟨z, _, hz⟩; exact z.property (Or.inr (Or.inr hz))
              let tail : G.Walk x b := Walk.cons hax.symm (Walk.cons hwa.symm (Walk.cons hwb Walk.nil))
              have htail_path : tail.IsPath := by
                rw [Walk.isPath_def]; simp [tail, hax.ne.symm, hxw, hxb, hwa.ne.symm, hab, hwb.ne]
              have hQa_path : (pG.append tail).IsPath := by
                refine isPath_append_tail hpG_path htail_path ?_
                intro z hz
                simp only [tail, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
                  List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl | rfl; exact hpG_not_S.2.1; exact hpG_not_S.1; exact hpG_not_S.2.2
              let Qa : PathPiece G := ⟨f P'.fst, b, pG.append tail, hQa_path,
                fun h => P'.fst.property (Or.inr (Or.inr h))⟩
              let Qba : PathPiece G := ⟨x, a, Walk.cons hby.symm (Walk.cons hnab.symm Walk.nil),
                by rw [Walk.isPath_def]; simp [hxb, hax.ne.symm, hab.symm], hax.ne.symm⟩
              let LrestG : List (PathPiece G) := Lrest.map (PathPiece.map f hf)
              have hQa_edges : Qa.walk.toSubgraph.edgeSet =
                  (Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet) ∪ {s(x, a), s(a, w), s(w, b)} := by
                ext e
                have hpG_e : pG.toSubgraph.edgeSet = Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet := by
                  rw [← hP'_e]; ext e1
                  rw [Walk.mem_edges_toSubgraph]
                  dsimp only [pG]
                  rw [Walk.edges_copy, Walk.edges_map, List.mem_map]
                  simp only [Set.mem_image, Walk.mem_edges_toSubgraph, f, indHom]; rfl
                simp only [Qa, tail, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons,
                  Walk.edges_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                  Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
                rw [← Walk.mem_edges_toSubgraph, hpG_e]
              have hQba_edges : Qba.walk.toSubgraph.edgeSet = {s(x, b), s(b, a)} := by
                ext e
                simp only [Qba, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
                  List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
              have hrest_edges : edgeUnion LrestG = Sym2.map Subtype.val '' edgeUnion Lrest := by
                rw [edgeUnion_map]; rfl
              have hno_S_img : ∀ (T : Set (Sym2 (Sᶜ : Set V))),
                  ∀ e ∈ Sym2.map Subtype.val '' T, w ∉ e ∧ a ∉ e ∧ b ∉ e := by
                intro T e he; rcases he with ⟨e0, _, rfl⟩
                induction e0 using Sym2.ind with | _ r s =>
                simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
                exact ⟨⟨fun h => r.property (Or.inl h.symm), fun h => s.property (Or.inl h.symm)⟩,
                       ⟨fun h => r.property (Or.inr (Or.inl h.symm)), fun h => s.property (Or.inr (Or.inl h.symm))⟩,
                       ⟨fun h => r.property (Or.inr (Or.inr h.symm)), fun h => s.property (Or.inr (Or.inr h.symm))⟩⟩
              have hinj_s : Function.Injective (Sym2.map (Subtype.val : (Sᶜ : Set V) → V)) :=
                Sym2.map.injective Subtype.val_injective
              refine ⟨Qa :: Qba :: LrestG, ⟨?_, ?_⟩, by simp [LrestG]; omega⟩
              · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
                refine ⟨?_, ?_, hpd_rest.map f hf⟩
                · intro Q hQ
                  rcases List.mem_cons.mp hQ with rfl | hQR
                  · rw [hQa_edges, hQba_edges, Set.disjoint_union_left]
                    refine ⟨?_, ?_⟩
                    · rw [Set.disjoint_left]; intro e h1 h2
                      have h := hno_S_img _ e h1
                      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
                      rcases h2 with rfl | rfl; exact h.2.2 (by simp); exact h.2.2 (by simp)
                    · rw [Set.disjoint_left]; intro e h1 h2
                      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
                      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;>
                        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
                      · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hab h2; exact hxb h1
                      · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxb h1; exact hax.ne h1.symm
                      · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hax.ne h1; exact hxw h2.symm
                      · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab h1; exact hwb.ne h2
                      · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxw h1.symm; exact hwb.ne h1
                      · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hwb.ne h1; exact hwa.ne h1
                  · have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion LrestG :=
                      fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
                    refine Disjoint.mono_right hQsub ?_
                    rw [hQa_edges, hrest_edges, Set.disjoint_union_left]
                    refine ⟨(Set.disjoint_image_iff hinj_s).mpr hdisj_P, ?_⟩
                    rw [Set.disjoint_left]; intro e h1 h2
                    have h := hno_S_img _ e h2
                    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
                    rcases h1 with rfl | rfl | rfl
                    · exact h.2.1 (by simp)
                    · exact h.2.1 (by simp)
                    · exact h.1 (by simp)
                · intro Q hQR
                  have hQsub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion LrestG :=
                    fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQR, he⟩
                  refine Disjoint.mono_right hQsub ?_
                  rw [hQba_edges, hrest_edges, Set.disjoint_left]
                  intro e h1 h2
                  have h := hno_S_img _ e h2
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
                  rcases h1 with rfl | rfl; exact h.2.2 (by simp); exact h.2.2 (by simp)
              · rw [edgeUnion_cons, edgeUnion_cons, hQa_edges, hQba_edges, hrest_edges]
                ext e
                induction e using Sym2.ind with | _ p q =>
                simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
                constructor
                · rintro ((h1 | h2 | h3 | h4) | ((h5 | h6) | h7))
                  · rcases h1 with ⟨e0, he0, heq⟩
                    have heG' : e0 ∈ G'.edgeSet := by rw [← hDec'.2, hunion']; exact Or.inl he0
                    induction e0 using Sym2.ind with | _ r s =>
                    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
                    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact heG'; exact heG'.symm
                  · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h2
                    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hax.symm; exact hax
                  · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h3
                    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hwa.symm; exact hwa
                  · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h4
                    rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hwb; exact hwb.symm
                  · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h5
                    rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hby.symm; exact hby
                  · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h6
                    rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnab.symm; exact hnab
                  · rcases h7 with ⟨e0, he0, heq⟩
                    have heG' : e0 ∈ G'.edgeSet := by rw [← hDec'.2, hunion']; exact Or.inr he0
                    induction e0 using Sym2.ind with | _ r s =>
                    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
                    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact heG'; exact heG'.symm
                · intro hpq
                  by_cases hpS : p ∈ S
                  · rcases hpS with rfl | rfl | rfl
                    · rcases hNw q hpq with rfl | rfl
                      · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
                      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
                    · rcases hNa q hpq with rfl | rfl | rfl
                      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
                      · exact Or.inr (Or.inl (Or.inr Sym2.eq_swap))
                      · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
                    · rcases hNb q hpq with rfl | rfl | rfl
                      · exact Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
                      · exact Or.inr (Or.inl (Or.inr rfl))
                      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
                  · by_cases hqS : q ∈ S
                    · rcases hqS with rfl | rfl | rfl
                      · rcases hNw p hpq.symm with rfl | rfl
                        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
                        · exact Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
                      · rcases hNa p hpq.symm with rfl | rfl | rfl
                        · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
                        · exact Or.inr (Or.inl (Or.inr rfl))
                        · exact Or.inl (Or.inr (Or.inl rfl))
                      · rcases hNb p hpq.symm with rfl | rfl | rfl
                        · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
                        · exact Or.inr (Or.inl (Or.inr Sym2.eq_swap))
                        · exact Or.inr (Or.inl (Or.inl rfl))
                    · have heG' : s(⟨p, hpS⟩, ⟨q, hqS⟩) ∈ edgeUnion L' := by rw [hDec'.2]; exact hpq
                      rw [hunion'] at heG'
                      rcases heG' with h1 | h2
                      · exact Or.inl (Or.inl ⟨s(⟨p, hpS⟩, ⟨q, hqS⟩), h1, rfl⟩)
                      · exact Or.inr (Or.inr ⟨s(⟨p, hpS⟩, ⟨q, hqS⟩), h2, rfl⟩)
          · -- `{2, 3, 3}`-triangle with `x ≠ y`! Contract `{w, a, b}` to `Gstar` on `n - 2` vertices!
            let Gstar := contractTri233 G w a b x y hxw hyw
            classical
            have hcardS : Fintype.card (TriVert a b) = n - 2 := by
              have := card_triVert (V := V) hab; omega
            have hConnS : Gstar.Connected :=
              connected_contractTri233 hConn hwa.ne hwb.ne hxw hyw hNw hNa hNb
            have hMaxS : ∀ u : TriVert a b, Gstar.degree u ≤ 3 := fun u => by
              rw [degree_contractTri233 hwa hwb hab hax hby hxw hyw hxy hax.ne.symm hxb hya hby.ne.symm hNw hNa hNb u]
              exact hMax u.val
            have hn5 : 5 ≤ n := by
              have h5 : ({w, a, b, x, y} : Finset V).card = 5 := by
                rw [Finset.card_insert_of_notMem (by simp [hwa.ne, hwb.ne, hxw.symm, hyw.symm]),
                  Finset.card_insert_of_notMem (by simp [hab, hax.ne, hya.symm]),
                  Finset.card_insert_of_notMem (by simp [hxb.symm, hby.ne]),
                  Finset.card_pair hxy]
              have := Finset.card_le_univ ({w, a, b, x, y} : Finset V)
              rw [h5, hcard] at this; exact this
            by_cases hK3S : n - 2 = 3 ∧ ∀ u : TriVert a b, Gstar.degree u = 2
            · -- `n = 5`, `V = {w, a, b, x, y}`, `G.Adj x y`, `deg(x) = deg(y) = 2`!
              have hall5 : ∀ z : V, z = w ∨ z = a ∨ z = b ∨ z = x ∨ z = y := by
                have h5 : ({w, a, b, x, y} : Finset V) = Finset.univ := by
                  refine Finset.eq_univ_of_card _ ?_
                  rw [Finset.card_insert_of_notMem (by simp [hwa.ne, hwb.ne, hxw.symm, hyw.symm]),
                    Finset.card_insert_of_notMem (by simp [hab, hax.ne, hya.symm]),
                    Finset.card_insert_of_notMem (by simp [hxb.symm, hby.ne]),
                    Finset.card_pair hxy, hcard]; omega
                intro z; have hz : z ∈ ({w, a, b, x, y} : Finset V) := h5 ▸ Finset.mem_univ z
                simpa using hz
              have hx_deg2 : G.degree x = 2 := by
                have h := hK3S.2 ⟨x, hax.ne.symm, hxb⟩
                rwa [degree_contractTri233 hwa hwb hab hax hby hxw hyw hxy hax.ne.symm hxb hya hby.ne.symm hNw hNa hNb] at h
              have hxy_adj : G.Adj x y := by
                obtain ⟨u1, u2, h1, h2, h12, _⟩ := exists_two_neighbors_of_deg2 hx_deg2
                have hne_a : u1 ≠ a ∨ u2 ≠ a := by by_contra h; push Not at h; exact h12 (h.1.trans h.2.symm)
                rcases hne_a with hne | hne
                · rcases hall5 u1 with hu | hu | hu | hu | hu <;> subst hu
                  · rcases hNw x h1.symm with h | h; exact absurd h hax.ne.symm; exact absurd h hxb
                  · exact absurd rfl hne
                  · rcases hNb x h1.symm with h | h | h; exact absurd h hxw; exact absurd h hax.ne.symm; exact absurd h hxy
                  · exact absurd rfl h1.ne
                  · exact h1
                · rcases hall5 u2 with hu | hu | hu | hu | hu <;> subst hu
                  · rcases hNw x h2.symm with h | h; exact absurd h hax.ne.symm; exact absurd h hxb
                  · exact absurd rfl hne
                  · rcases hNb x h2.symm with h | h | h; exact absurd h hxw; exact absurd h hax.ne.symm; exact absurd h hxy
                  · exact absurd rfl h2.ne
                  · exact h2
              -- Explicit 2 paths: `w — b — y — x — a` and `w — a — b`!
              let P1 : PathPiece G := ⟨w, a,
                Walk.cons hwb (Walk.cons hby (Walk.cons hxy_adj.symm (Walk.cons hax.symm Walk.nil))),
                by rw [Walk.isPath_def]; simp [hwb.ne, hyw.symm, hxw.symm, hwa.ne, hby.ne, hxb.symm, hab.symm, Ne.symm hxy, hya, hax.ne.symm],
                hwa.ne⟩
              let P2 : PathPiece G := ⟨w, b, Walk.cons hwa (Walk.cons hnab Walk.nil),
                by rw [Walk.isPath_def]; simp [hwa.ne, hwb.ne, hab], hwb.ne⟩
              refine ⟨[P1, P2], ⟨?_, ?_⟩, by simp; omega⟩
              · rw [PairwiseEdgeDisj, List.pairwise_cons]
                refine ⟨fun Q hQ => ?_, List.pairwise_singleton _ _⟩
                rw [List.mem_singleton] at hQ; subst hQ
                rw [Set.disjoint_left]; intro e h1 h2
                simp only [P1, P2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at h1 h2
                rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h <;>
                  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
                · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hab.symm h2; exact hwa.ne h1
                · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hwa.ne h1; exact hwb.ne h1
                · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hwb.ne h1.symm; exact hab.symm h1
                · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab.symm h1; exact hya h2
                · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hyw h1; exact hya h1
                · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hya h1; exact hby.ne h1.symm
                · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxw h1; exact hax.ne h1.symm
                · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hax.ne h1.symm; exact hxb h1
              · rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_nil, Set.union_empty]
                ext e
                induction e using Sym2.ind with | _ p q =>
                simp only [P1, P2, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons,
                  Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, SimpleGraph.mem_edgeSet]
                constructor
                · rintro ((h | h | h | h) | (h | h)) <;>
                    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
                  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hwb; exact hwb.symm
                  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hby; exact hby.symm
                  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy_adj.symm; exact hxy_adj
                  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hax.symm; exact hax
                  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hwa; exact hwa.symm
                  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnab; exact hnab.symm
                · intro hpq
                  rcases hall5 p with hp | hp | hp | hp | hp <;>
                    rcases hall5 q with hq | hq | hq | hq | hq <;> rw [hp, hq] at hpq ⊢
                  · exact absurd rfl hpq.ne
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl (Or.inl rfl)
                  · rcases hNw x hpq with h | h; exact absurd h hax.ne.symm; exact absurd h hxb
                  · rcases hNw y hpq with h | h; exact absurd h hya; exact absurd h hby.ne.symm
                  · exact Or.inr (Or.inl Sym2.eq_swap)
                  · exact absurd rfl hpq.ne
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
                  · rcases hNa y hpq with h | h | h; exact absurd h hyw; exact absurd h hby.ne.symm; exact absurd h (Ne.symm hxy)
                  · exact Or.inl (Or.inl Sym2.eq_swap)
                  · exact Or.inr (Or.inr Sym2.eq_swap)
                  · exact absurd rfl hpq.ne
                  · rcases hNb x hpq with h | h | h; exact absurd h hxw; exact absurd h hax.ne.symm; exact absurd h hxy
                  · exact Or.inl (Or.inr (Or.inl rfl))
                  · rcases hNw x hpq.symm with h | h; exact absurd h hax.ne.symm; exact absurd h hxb
                  · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
                  · rcases hNb x hpq.symm with h | h | h; exact absurd h hxw; exact absurd h hax.ne.symm; exact absurd h hxy
                  · exact absurd rfl hpq.ne
                  · exact Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
                  · rcases hNw y hpq.symm with h | h; exact absurd h hya; exact absurd h hby.ne.symm
                  · rcases hNa y hpq.symm with h | h | h; exact absurd h hyw; exact absurd h hby.ne.symm; exact absurd h (Ne.symm hxy)
                  · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
                  · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
                  · exact absurd rfl hpq.ne
            · -- Apply IH to `Gstar` (order `n - 2 ≥ 3`, not `K_3`) and lift via `liftTri233_A`!
              obtain ⟨Lstar, hDecS, hlenS⟩ := ih (n - 2) (by omega) Gstar hcardS hConnS hMaxS (by omega) hK3S
              obtain ⟨L, hDec, hlen, _, _, _, _⟩ :=
                liftTri233_A hwa hwb hnab hax hby hxw hyw hxy hax.ne.symm hxb hya hby.ne.symm hNw hNa hNb hDecS
              exact ⟨L, hDec, by omega⟩

/-! ## 4. Main Theorems: `PTree` for ALL 2-Connected `Δ ≤ 3` Blocks & Erdős #583 for ALL `Δ ≤ 3`! -/

/-- **Rung 1 of `H1` (`pTree_of_two_connected_max_deg_le_three`):**
Every 2-connected finite simple graph `B` with maximum degree `Δ(B) ≤ 3` satisfies `PTree B`! -/
theorem pTree_of_two_connected_max_deg_le_three :
    ∀ (k : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (B : SimpleGraph V) [DecidableRel B.Adj],
      Fintype.card V = k → IsTwoConnected B → (∀ v : V, B.degree v ≤ 3) → PTree B := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ _ B _ hcard h2c hMax
    have hk3 : 3 ≤ k := by rw [← hcard]; exact h2c.1
    by_cases hk_eq3 : k = 3
    · exact pTree_of_card_three B (by omega) h2c
    by_cases hk_eq4 : k = 4
    · let eqv : V ≃ Fin 4 := Fintype.equivFinOfCardEq (by omega)
      let B4 : SimpleGraph (Fin 4) := B.comap eqv.symm
      let iso : B ≃g B4 := { toEquiv := eqv, map_rel_iff' := by intro x y; simp [B4] }
      exact pTree_of_iso iso (C5K4.pTree_of_card_four B4 (isTwoConnected_of_iso iso h2c))
    have hk5 : 5 ≤ k := by omega
    let E := Finset.univ.filter (fun v : V => Even (B.degree v))
    by_cases hE0 : E.card = 0
    · have hodd : ∀ v : V, Odd (B.degree v) := by
        intro v
        have hnot : v ∉ E := by rw [Finset.card_eq_zero.mp hE0]; exact Finset.notMem_empty v
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact Nat.not_even_iff_odd.mp hnot
      exact pTree_of_all_odd B hodd
    by_cases hE1 : E.card = 1
    · obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hE1
      have hz_mem : z ∈ E := by rw [hz_eq]; exact Finset.mem_singleton_self z
      have hz : Even (B.degree z) := (Finset.mem_filter.mp hz_mem).2
      have hodd : ∀ v : V, v ≠ z → Odd (B.degree v) := by
        intro v hvz
        have hnot : v ∉ E := by rw [hz_eq, Finset.mem_singleton]; exact hvz
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact Nat.not_even_iff_odd.mp hnot
      exact pTree_of_one_even B h2c.2.1 (by omega) z hz hodd
    by_cases hE2 : E.card = 2
    · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hE2
      have ha_mem : a ∈ E := by rw [hab_eq]; simp
      have hb_mem : b ∈ E := by rw [hab_eq]; simp
      have ha : Even (B.degree a) := (Finset.mem_filter.mp ha_mem).2
      have hb : Even (B.degree b) := (Finset.mem_filter.mp hb_mem).2
      have hodd : ∀ v : V, v ≠ a → v ≠ b → Odd (B.degree v) := by
        intro v hva hvb
        have hnot : v ∉ E := by rw [hab_eq]; simp [hva, hvb]
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact Nat.not_even_iff_odd.mp hnot
      exact pTree_of_two_even B h2c.2.1 hab ha hb hodd
    -- Now `E.card ≥ 3`, `k ≥ 5`, 2-connected (`δ ≥ 2`), `Δ ≤ 3`: pick any `w ∈ E` (`deg(w) = 2`)!
    obtain ⟨w, hwE⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
    have hdeg_ge2 : ∀ v : V, 2 ≤ B.degree v := fun v => C5K4.two_le_degree_of_isTwoConnected h2c v
    have hw_deg2 : B.degree w = 2 := by
      have hev : Even (B.degree w) := (Finset.mem_filter.mp hwE).2
      have h1 := hdeg_ge2 w; have h2 := hMax w
      rcases hev with ⟨m, hm⟩; omega
    obtain ⟨a, b, hwa, hwb, hab, hNw⟩ := exists_two_neighbors_of_deg2 hw_deg2
    by_cases hnab : ¬B.Adj a b
    · -- Non-triangle degree-2 vertex `w`: contract `w` to `B'` (`k - 1` vertices, 2-connected, `Δ ≤ 3`)!
      let B' := contractDeg2 B w a b hwa.ne.symm hwb.ne.symm hab
      classical
      have hcard' : Fintype.card {x : V // x ≠ w} = k - 1 := by rw [card_subtype_ne w, hcard]
      have h2c' : IsTwoConnected B' :=
        isTwoConnected_contractDeg2 B h2c (by omega) w a b hwa.ne.symm hwb.ne.symm hab hNw
      have hMax' : ∀ u : {x : V // x ≠ w}, B'.degree u ≤ 3 := fun u => by
        rw [degree_contractDeg2 hwa hwb hab hnab hNw u]; exact hMax u.val
      have hPT' : PTree B' := ih (k - 1) (by omega) B' hcard' h2c' hMax'
      have hnoiso' : ∀ z : {x : V // x ≠ w}, ∃ u : {x : V // x ≠ w}, B'.Adj z u := by
        intro z
        obtain ⟨y, hyz⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card {x : V // x ≠ w}) z
        obtain ⟨p⟩ := h2c'.2.1 z y
        cases p with
        | nil => exact absurd rfl hyz.symm
        | cons hadj _ => exact ⟨_, hadj⟩
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd
      · -- Even `k = 2m ≥ 6`: `B'` has `k - 1 = 2m - 1 ≥ 5` vertices → `subcubic_floor_half_paths` gives `|L'| ≤ m - 1`!
        obtain ⟨L', hDec', hlen'⟩ := subcubic_floor_half_paths (k - 1) B' hcard' h2c'.2.1 hMax'
          (by omega) (by omega)
        obtain ⟨L, hDec, hew2, hL_eq⟩ := split_deg2_list hwa hwb hnab hNw hDec'
        have hlen_eq : L.length = L'.length + 1 := by
          have h1 := sum_endCount_eq_two_mul_length L
          have h2 := sum_endCount_eq_two_mul_length L'
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), hew2] at h1
          have hsum : ∑ v ∈ Finset.univ.erase w, endCount L v = ∑ u : {x : V // x ≠ w}, endCount L' u := by
            refine (Finset.sum_bij (fun (u : {x : V // x ≠ w}) _ => u.val)
              (fun u _ => Finset.mem_erase.mpr ⟨u.property, Finset.mem_univ _⟩)
              (fun _ _ _ _ h => Subtype.val_injective h)
              (fun v hv => ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
              (fun u _ => (hL_eq u).symm)).symm
          omega
        have hPDw : PDagger B w := ⟨L, hDec, by omega, by omega⟩
        exact pTree_series_of_pDagger_w hwa hwb hnab hNw hnoiso' hPT' hPDw
      · exact pTree_series_odd_full (by rwa [hcard]) hwa hwb hnab hNw hnoiso' hPT'
    · -- Triangle `{w, a, b}` in a 2-connected `Δ ≤ 3` graph on `k ≥ 5` vertices!
      push Not at hnab
      -- Neither `a` nor `b` can have degree 2 (else the other would be a cut-vertex!)
      have ha3 : B.degree a = 3 := by
        by_contra ha_ne3
        have ha2 : B.degree a = 2 := by have := hdeg_ge2 a; have := hMax a; omega
        have hNa2 : ∀ z, B.Adj a z → z = w ∨ z = b := by
          have hsub : ({w, b} : Finset V) ⊆ B.neighborFinset a := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz <;> rw [hz]
            · exact (mem_neighborFinset B a w).mpr hwa.symm
            · exact (mem_neighborFinset B a b).mpr hnab
          have heq : ({w, b} : Finset V) = B.neighborFinset a := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair hwb.ne, card_neighborFinset_eq_degree, ha2])
          intro z hz
          have hm : z ∈ ({w, b} : Finset V) := heq ▸ (mem_neighborFinset B a z).mpr hz
          simpa using hm
        -- Pick `u ∉ {w, a, b}` (exists since `k ≥ 5`)
        have hne_u : ({w, a, b} : Finset V) ≠ Finset.univ := by
          intro h; have hc := congrArg Finset.card h
          have h3 : ({w, a, b} : Finset V).card ≤ 3 :=
            le_trans (Finset.card_insert_le _ _) (by rw [Finset.card_pair hab])
          rw [Finset.card_univ, hcard] at hc; omega
        obtain ⟨u, hu_not⟩ : ∃ u : V, u ∉ ({w, a, b} : Finset V) := by
          by_contra h; push Not at h; exact hne_u (Finset.eq_univ_iff_forall.mpr h)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
        -- In `B - b`, `{w, a}` is closed, contradicting connectivity of `B - b`!
        obtain ⟨p⟩ := h2c.2.2 b ⟨w, hwb.ne⟩ ⟨u, hu_not.2.2⟩
        have hstay : ∀ {s t : ({b}ᶜ : Set V)} (q : (B.induce ({b}ᶜ : Set V)).Walk s t),
            (s.val = w ∨ s.val = a) → (t.val = w ∨ t.val = a) := by
          intro s t q; induction q with
          | nil => exact id
          | @cons s r t hadj _ ih =>
            intro hs; apply ih
            rcases hs with hsw | hsa
            · rcases hNw r.val (hsw ▸ hadj) with hr | hr
              · exact Or.inr hr
              · exact absurd hr r.property
            · rcases hNa2 r.val (hsa ▸ hadj) with hr | hr
              · exact Or.inl hr
              · exact absurd hr r.property
        rcases hstay p (Or.inl rfl) with h | h
        · exact hu_not.1 h
        · exact hu_not.2.1 h
      have hb3 : B.degree b = 3 := by
        by_contra hb_ne3
        have hb2 : B.degree b = 2 := by have := hdeg_ge2 b; have := hMax b; omega
        have hNb2 : ∀ z, B.Adj b z → z = w ∨ z = a := by
          have hsub : ({w, a} : Finset V) ⊆ B.neighborFinset b := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz <;> rw [hz]
            · exact (mem_neighborFinset B b w).mpr hwb.symm
            · exact (mem_neighborFinset B b a).mpr hnab.symm
          have heq : ({w, a} : Finset V) = B.neighborFinset b := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair hwa.ne, card_neighborFinset_eq_degree, hb2])
          intro z hz
          have hm : z ∈ ({w, a} : Finset V) := heq ▸ (mem_neighborFinset B b z).mpr hz
          simpa using hm
        have hne_u : ({w, a, b} : Finset V) ≠ Finset.univ := by
          intro h; have hc := congrArg Finset.card h
          have h3 : ({w, a, b} : Finset V).card ≤ 3 :=
            le_trans (Finset.card_insert_le _ _) (by rw [Finset.card_pair hab])
          rw [Finset.card_univ, hcard] at hc; omega
        obtain ⟨u, hu_not⟩ : ∃ u : V, u ∉ ({w, a, b} : Finset V) := by
          by_contra h; push Not at h; exact hne_u (Finset.eq_univ_iff_forall.mpr h)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
        obtain ⟨p⟩ := h2c.2.2 a ⟨w, hwa.ne⟩ ⟨u, hu_not.2.1⟩
        have hstay : ∀ {s t : ({a}ᶜ : Set V)} (q : (B.induce ({a}ᶜ : Set V)).Walk s t),
            (s.val = w ∨ s.val = b) → (t.val = w ∨ t.val = b) := by
          intro s t q; induction q with
          | nil => exact id
          | @cons s r t hadj _ ih =>
            intro hs; apply ih
            rcases hs with hsw | hsb
            · rcases hNw r.val (hsw ▸ hadj) with hr | hr
              · exact absurd hr r.property
              · exact Or.inr hr
            · rcases hNb2 r.val (hsb ▸ hadj) with hr | hr
              · exact Or.inl hr
              · exact absurd hr r.property
        rcases hstay p (Or.inl rfl) with h | h
        · exact hu_not.1 h
        · exact hu_not.2.2 h
      obtain ⟨x, hax, hxw, hxb, hNa⟩ := exists_third_neighbor_of_deg3 ha3 hwa.symm hnab hwb.ne
      obtain ⟨y, hby, hyw, hya, hNb⟩ := exists_third_neighbor_of_deg3 hb3 hwb.symm hnab.symm hwa.ne
      -- Also `x ≠ y` (otherwise `x` separates `{w, a, b}` from the 5th vertex `u`, contradicting 2-connectivity)!
      have hxy : x ≠ y := by
        intro hxy_eq; subst hxy_eq
        have hne_u : ({w, a, b, x} : Finset V) ≠ Finset.univ := by
          intro h; have hc := congrArg Finset.card h
          have h4 : ({w, a, b, x} : Finset V).card ≤ 4 := by
            have h1 := Finset.card_insert_le w ({a, b, x} : Finset V)
            have h2 := Finset.card_insert_le a ({b, x} : Finset V)
            have h3 := Finset.card_insert_le b ({x} : Finset V)
            simp at h3; omega
          rw [Finset.card_univ, hcard] at hc; omega
        obtain ⟨u, hu_not⟩ : ∃ u : V, u ∉ ({w, a, b, x} : Finset V) := by
          by_contra h; push Not at h; exact hne_u (Finset.eq_univ_iff_forall.mpr h)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
        obtain ⟨p⟩ := h2c.2.2 x ⟨w, hxw.symm⟩ ⟨u, hu_not.2.2.2⟩
        have hstay : ∀ {s t : ({x}ᶜ : Set V)} (q : (B.induce ({x}ᶜ : Set V)).Walk s t),
            (s.val = w ∨ s.val = a ∨ s.val = b) → (t.val = w ∨ t.val = a ∨ t.val = b) := by
          intro s t q; induction q with
          | nil => exact id
          | @cons s r t hadj _ ih =>
            intro hs; apply ih
            rcases hs with hsw | hsa | hsb
            · rcases hNw r.val (hsw ▸ hadj) with hr | hr
              · exact Or.inr (Or.inl hr)
              · exact Or.inr (Or.inr hr)
            · rcases hNa r.val (hsa ▸ hadj) with hr | hr | hr
              · exact Or.inl hr
              · exact Or.inr (Or.inr hr)
              · exact absurd hr r.property
            · rcases hNb r.val (hsb ▸ hadj) with hr | hr | hr
              · exact Or.inl hr
              · exact Or.inr (Or.inl hr)
              · exact absurd hr r.property
        rcases hstay p (Or.inl rfl) with h | h | h
        · exact hu_not.1 h
        · exact hu_not.2.1 h
        · exact hu_not.2.2.1 h
      -- Contract `{w, a, b}` to `Bstar` (`k - 2` vertices, 2-connected, `Δ ≤ 3`) and apply `pTree_tri233_reduction`!
      let Bstar := contractTri233 B w a b x y hxw hyw
      classical
      have hcardS : Fintype.card (TriVert a b) = k - 2 := by
        have := card_triVert (V := V) hab; omega
      have h2cS : IsTwoConnected Bstar :=
        isTwoConnected_contractTri233 h2c (by omega) hwa.ne hwb.ne hab hxw hyw hNw hNa hNb
      have hMaxS : ∀ u : TriVert a b, Bstar.degree u ≤ 3 := fun u => by
        rw [degree_contractTri233 hwa hwb hab hax hby hxw hyw hxy hax.ne.symm hxb hya hby.ne.symm hNw hNa hNb u]
        exact hMax u.val
      have hPTS : PTree Bstar := ih (k - 2) (by omega) Bstar hcardS h2cS hMaxS
      exact pTree_tri233_reduction hwa hwb hnab hax hby hxw hyw hxy hax.ne.symm hxb hya hby.ne.symm hNw hNa hNb hPTS

/-- **Unconditional Proof of Erdős–Gallai's Path Decomposition Conjecture for ALL Connected
Subcubic Graphs (`Δ(G) ≤ 3`)!** -/
theorem erdos_583_of_max_deg_le_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hMax : ∀ v : V, G.degree v ≤ 3) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  refine erdos_583_of_pTree_blocks_local G hG ?_
  intro S hBlk
  refine pTree_of_two_connected_max_deg_le_three (Fintype.card (S : Set V))
    (G.induce (S : Set V)) rfl hBlk.1 ?_
  intro v
  rw [← card_neighborFinset_eq_degree]
  have hcard : ((G.induce (S : Set V)).neighborFinset v).card ≤ (G.neighborFinset v.1).card := by
    calc ((G.induce (S : Set V)).neighborFinset v).card
        = (((G.induce (S : Set V)).neighborFinset v).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (G.neighborFinset v.1).card := by
          refine Finset.card_le_card ?_
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          exact (mem_neighborFinset G v.1 u.1).mpr ((mem_neighborFinset _ v u).mp hu)
  rw [card_neighborFinset_eq_degree] at hcard
  exact le_trans hcard (hMax v.1)

end Erdos583.C2H1Subcubic
