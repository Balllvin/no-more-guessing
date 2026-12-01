import C3HalfCleanMasterSkeleton
import C2BPExceptionsAndC5

/-!
# Full Unconditional Bonamy–Perrett (2019) Theorem (`Δ(G) ≤ 5`) in Lean 4

Snaps together:
- `C3BPComponentAssembly.olean`: `bonamy_perrett_2019_strong_of_C5_and_exceptions`
  and `erdos_583_of_max_deg_le_five_of_C5_and_exceptions`,
- `C3HalfCleanMasterSkeleton.olean`: `c3SingleExcHyp_proved : C3SingleExcHyp`,
- `C2BPExceptionsAndC5.olean`: all base decompositions, `End_Avoid`, subdivided `K₅ - e`,
  `bp_C5a_lift`, `bp_C5b_exception_lift`, `bp_C5b_lift`, and all 6 `bp_C5c_*` lifts,

discharging the remaining 4 contracts (`BaseLeFiveHyp`, `EndAvoidHyp`, `SubdivK5meHyp`,
`C5StepHyp`) to yield TWO 100%-unconditional, zero-hypothesis, zero-`sorry` theorems:
1. `bonamy_perrett_2019_strong`: Every connected finite simple graph `G` with `Δ(G) ≤ 5`
   satisfies `StrongBP G` (`≤ ⌊n/2⌋` pure simple paths, except `{K₃, K₅, K₅ - e}` which take `⌈n/2⌉`).
2. `erdos_583_of_max_deg_le_five`: Every connected finite simple graph `G` with `Δ(G) ≤ 5`
   satisfies Gallai's 1966 Conjecture (`≤ ⌈n/2⌉` pure simple paths).
-/

set_option linter.style.moduleDocstring false
set_option maxHeartbeats 400000

namespace Erdos583.BonamyPerrett2019

open SimpleGraph
open Erdos583.C5BlockReduction
open Erdos583.C3BPReductions
open Erdos583.C3BPComponentAssembly
open Erdos583.C3HalfCleanMasterSkeleton
open Erdos583.C2BPExceptionsAndC5

/-! ## Section 0: Exception Bridges & General Helpers -/

private lemma card_top_edges_five {V : Type*} [Fintype V] [DecidableEq V]
    (hcard5 : Fintype.card V = 5) :
    (⊤ : SimpleGraph V).edgeFinset.card = 10 := by
  have hsum := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v = 4 := fun v => by
    rw [← (⊤ : SimpleGraph V).card_neighborFinset_eq_degree]
    have heq : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
      ext z; simp [ne_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard5]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, hcard5, smul_eq_mul] at hsum
  omega

private lemma isK3_c3_iff_c2 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Erdos583.C3BPReductions.IsK3 G ↔ Erdos583.C2BPExceptionsAndC5.IsK3 G := by
  constructor
  · rintro ⟨hc, hadj⟩; exact ⟨hc, hadj⟩
  · rintro ⟨hc, hadj⟩; exact ⟨hc, hadj⟩

private lemma isK5_c3_iff_c2 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Erdos583.C3BPComponentAssembly.IsK5 G ↔ Erdos583.C2BPExceptionsAndC5.IsK5 G := by
  constructor
  · rintro ⟨hc, hadj⟩; exact ⟨hc, hadj⟩
  · rintro ⟨hc, hadj⟩; exact ⟨hc, hadj⟩

private lemma isK5MinusE_c3_iff_c2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Erdos583.C3BPComponentAssembly.IsK5MinusE G ↔ Erdos583.C2BPExceptionsAndC5.IsK5MinusE G := by
  classical
  constructor
  · rintro ⟨hcard5, hcard9⟩
    have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rw [mem_edgeFinset] at h1 h2
      induction e using Sym2.ind with | _ a b => exact h2.2 h1
    have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
      ext e; simp only [Finset.mem_union, mem_edgeFinset]
      induction e using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj, SimpleGraph.top_adj]
      by_cases hab : G.Adj a b
      · exact ⟨fun _ => hab.ne, fun _ => Or.inl hab⟩
      · exact ⟨fun h => by rcases h with h | ⟨hne, _⟩; exact absurd h hab; exact hne, fun hne => Or.inr ⟨hne, hab⟩⟩
    have hcomp_card : Gᶜ.edgeFinset.card = 1 := by
      have htot := card_top_edges_five hcard5
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard9] at htot
      omega
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hcomp_card
    induction e₀ using Sym2.ind with | _ x y =>
    have hmem : s(x, y) ∈ Gᶜ.edgeFinset := by rw [he₀]; simp
    rw [mem_edgeFinset] at hmem
    refine ⟨hcard5, x, y, hmem.1, fun u v => ⟨fun huv => ⟨huv.ne, fun heq => ?_⟩, fun ⟨hne, hne_e⟩ => ?_⟩⟩
    · have : s(u, v) ∈ Gᶜ.edgeFinset := by rw [heq, he₀]; simp
      exact (mem_edgeFinset.mp this).2 huv
    · by_contra hna
      have hm : s(u, v) ∈ Gᶜ.edgeFinset := mem_edgeFinset.mpr ⟨hne, hna⟩
      rw [he₀, Finset.mem_singleton] at hm
      exact hne_e hm
  · rintro ⟨hcard5, x, y, hxy, hadj⟩
    refine ⟨hcard5, ?_⟩
    have hsub : G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset.erase s(x, y) := by
      ext e; simp only [mem_edgeFinset, Finset.mem_erase]
      induction e using Sym2.ind with | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, hadj]
      tauto
    have hmem : s(x, y) ∈ (⊤ : SimpleGraph V).edgeFinset := by
      rw [mem_edgeFinset]; exact hxy
    rw [hsub, Finset.card_erase_of_mem hmem, card_top_edges_five hcard5]

private lemma isBPException_c3_iff_c2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Erdos583.C3BPComponentAssembly.IsBPException G ↔ Erdos583.C2BPExceptionsAndC5.IsBPException G := by
  simp only [Erdos583.C3BPComponentAssembly.IsBPException, Erdos583.C2BPExceptionsAndC5.IsBPException,
    isK3_c3_iff_c2, isK5_c3_iff_c2, isK5MinusE_c3_iff_c2]

/-- Helper: extract 5 pairwise distinct vertices exhausting a 5-element `Fintype`, starting from `a ≠ b`. -/
private lemma exists_five_verts_from_two' {V : Type*} [Fintype V] [DecidableEq V]
    (hcard5 : Fintype.card V = 5) {a b : V} (hab : a ≠ b) :
    ∃ c d e : V, c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ e ≠ a ∧ e ≠ b ∧
      ∀ z : V, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e := by
  have hcard_er : (Finset.univ \ ({a, b} : Finset V)).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard5, Finset.card_pair hab]
  obtain ⟨c, d, e, hcd, hce, hde, heq⟩ := Finset.card_eq_three.mp hcard_er
  have hc_m : c ∈ Finset.univ \ ({a, b} : Finset V) := by rw [heq]; simp
  have hd_m : d ∈ Finset.univ \ ({a, b} : Finset V) := by rw [heq]; simp
  have he_m : e ∈ Finset.univ \ ({a, b} : Finset V) := by rw [heq]; simp
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hc_m hd_m he_m
  refine ⟨c, d, e, hcd, hce, hde, hc_m.1, hc_m.2, hd_m.1, hd_m.2, he_m.1, he_m.2, fun z => ?_⟩
  by_cases hza : z = a; · exact Or.inl hza
  by_cases hzb : z = b; · exact Or.inr (Or.inl hzb)
  have hz : z ∈ ({c, d, e} : Finset V) := by
    rw [← heq]; simp [hza, hzb]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- Helper: `K₅` minus ANY two distinct edges decomposes into `≤ 2` paths! -/
private lemma decomp_k5_minus_two_edges' {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hcard5 : Fintype.card V = 5)
    {a₁ b₁ a₂ b₂ : V} (hab1 : a₁ ≠ b₁) (hab2 : a₂ ≠ b₂) (hne : s(a₁, b₁) ≠ s(a₂, b₂))
    (hadj : ∀ p q : V, H.Adj p q ↔ p ≠ q ∧ s(p, q) ≠ s(a₁, b₁) ∧ s(p, q) ≠ s(a₂, b₂)) :
    ∃ L : List (PathPiece H), IsPathListDecomp H L ∧ L.length ≤ 2 := by
  have hP3 : ∀ {u c v : V}, u ≠ c → c ≠ v → u ≠ v →
      (∀ p q : V, H.Adj p q ↔ p ≠ q ∧ s(p, q) ≠ s(u, c) ∧ s(p, q) ≠ s(c, v)) →
      ∃ L : List (PathPiece H), IsPathListDecomp H L ∧ L.length ≤ 2 := by
    intro u c v huc hcv huv hadj'
    obtain ⟨r, s, t, hrs, hrt, hst, hru, hrc, hsu, hsc, htu, htc, hall⟩ :=
      exists_five_verts_from_two' hcard5 huc
    have hv_in : v = r ∨ v = s ∨ v = t := by
      rcases hall v with h | h | h | h | h
      · exact absurd h.symm huv
      · exact absurd h.symm hcv
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    rcases hv_in with rfl | rfl | rfl
    · exact hasPathListDecomp_k5_minus_P3 H huc huv hsu.symm htu.symm hcv hsc.symm htc.symm
        hrs hrt hst (fun z => by rcases hall z with rfl | rfl | rfl | rfl | rfl <;> tauto) hadj'
    · exact hasPathListDecomp_k5_minus_P3 H huc huv hru.symm htu.symm hcv hrc.symm htc.symm
        hrs.symm hst hrt (fun z => by rcases hall z with rfl | rfl | rfl | rfl | rfl <;> tauto) hadj'
    · exact hasPathListDecomp_k5_minus_P3 H huc huv hru.symm hsu.symm hcv hrc.symm hsc.symm
        hrt.symm hst.symm hrs (fun z => by rcases hall z with rfl | rfl | rfl | rfl | rfl <;> tauto) hadj'
  by_cases h1 : a₂ = a₁
  · subst h1
    have hb12 : b₁ ≠ b₂ := fun h => hne (by rw [h])
    exact hP3 hab1.symm hab2 hb12 (fun p q => by rw [hadj, Sym2.eq_swap (a := a₂) (b := b₁)])
  · by_cases h2 : a₂ = b₁
    · subst h2
      have ha1b2 : a₁ ≠ b₂ := fun h => hne (by rw [h, Sym2.eq_swap])
      exact hP3 hab1 hab2 ha1b2 hadj
    · by_cases h3 : b₂ = a₁
      · subst h3
        have hb1a2 : b₁ ≠ a₂ := fun h => hne (by rw [h, Sym2.eq_swap])
        exact hP3 hab1.symm hab2.symm hb1a2 (fun p q => by rw [hadj, Sym2.eq_swap (a := b₂) (b := b₁), Sym2.eq_swap (a := a₂) (b := b₂)])
      · by_cases h4 : b₂ = b₁
        · subst h4
          have ha1a2 : a₁ ≠ a₂ := fun h => hne (by rw [h])
          exact hP3 hab1 hab2.symm ha1a2 (fun p q => by rw [hadj, Sym2.eq_swap (a := a₂) (b := b₂)])
        · -- Disjoint missing edges `{a₁, b₁}` and `{a₂, b₂}` → `K₅ - 2K₂`!
          obtain ⟨r, s, t, hrs, hrt, hst, hra1, hrb1, hsa1, hsb1, hta1, htb1, hall⟩ :=
            exists_five_verts_from_two' hcard5 hab1
          have ha2_in : a₂ = r ∨ a₂ = s ∨ a₂ = t := by
            rcases hall a₂ with h | h | h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          have hb2_in : b₂ = r ∨ b₂ = s ∨ b₂ = t := by
            rcases hall b₂ with h | h | h | h | h
            · exact absurd h h3
            · exact absurd h h4
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          rcases ha2_in with rfl | rfl | rfl <;> rcases hb2_in with rfl | rfl | rfl
          · exact absurd rfl hab2
          · exact hasPathListDecomp_k5_minus_2K2 H hab1 hta1.symm hra1.symm hsa1.symm htb1.symm hrb1.symm hsb1.symm
              hrt.symm hst.symm hrs (fun z => by rcases hall z with rfl | rfl | rfl | rfl | rfl <;> tauto) hadj
          · exact hasPathListDecomp_k5_minus_2K2 H hab1 hsa1.symm hra1.symm hta1.symm hsb1.symm hrb1.symm htb1.symm
              hrs.symm hst hrt (fun z => by rcases hall z with rfl | rfl | rfl | rfl | rfl <;> tauto) hadj
          · exact hasPathListDecomp_k5_minus_2K2 H hab1 hta1.symm hsa1.symm hra1.symm htb1.symm hsb1.symm hrb1.symm
              hst.symm hrt.symm hrs.symm (fun z => by rcases hall z with rfl | rfl | rfl | rfl | rfl <;> tauto) hadj
          · exact absurd rfl hab2
          · exact hasPathListDecomp_k5_minus_2K2 H hab1 hra1.symm hsa1.symm hta1.symm hrb1.symm hsb1.symm htb1.symm
              hrs hrt hst (fun z => by rcases hall z with rfl | rfl | rfl | rfl | rfl <;> tauto) hadj
          · exact hasPathListDecomp_k5_minus_2K2 H hab1 hsa1.symm hta1.symm hra1.symm hsb1.symm htb1.symm hrb1.symm
              hst hrs.symm hrt.symm (fun z => by rcases hall z with rfl | rfl | rfl | rfl | rfl <;> tauto) hadj
          · exact hasPathListDecomp_k5_minus_2K2 H hab1 hra1.symm hta1.symm hsa1.symm hrb1.symm htb1.symm hsb1.symm
              hrt hrs hst.symm (fun z => by rcases hall z with rfl | rfl | rfl | rfl | rfl <;> tauto) hadj
          · exact absurd rfl hab2

/-! ## Section 1: `baseLeFiveHyp_proved : BaseLeFiveHyp` -/

theorem baseLeFiveHyp_proved : BaseLeFiveHyp := by
  intro n H _ hconn _ hle5
  by_cases hexc : Erdos583.C3BPComponentAssembly.IsBPException H
  · obtain ⟨L, hdec, hlen⟩ :=
      hasPathListDecomp_isBPException H ((isBPException_c3_iff_c2 H).mp hexc)
    exact ⟨L, hdec, fun _ => hlen, fun hn => absurd hexc hn⟩
  · have hn2 : ¬ Erdos583.C2BPExceptionsAndC5.IsBPException H := fun h =>
      hexc ((isBPException_c3_iff_c2 H).mpr h)
    obtain ⟨L, hdec, hlen⟩ :=
      hasPathListDecomp_card_le_five_of_not_exc H hconn (by simpa using hle5) hn2
    exact ⟨L, hdec, fun h => absurd h hexc, fun _ => hlen⟩

/-! ## Section 2: `endAvoidHyp_proved : EndAvoidHyp` -/

theorem endAvoidHyp_proved : EndAvoidHyp := by
  intro n H _ hexc a avoidV avoidE hV ha hE ⟨y, hay, hyV, hayE⟩
  rcases (isBPException_c3_iff_c2 H).mp hexc with hK3 | hK5 | hK5me
  · -- `K₃`: take `P = [a, y]` and `Q = [y, z, a]`!
    have hcard_er : (Finset.univ \ ({a, y} : Finset (Fin n))).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hK3.1, Finset.card_pair hay.ne]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hzm : z ∈ Finset.univ \ ({a, y} : Finset (Fin n)) := by rw [hz_eq]; simp
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hzm
    have hall : ∀ q : Fin n, q = a ∨ q = y ∨ q = z := fun q => by
      by_cases h1 : q = a; · exact Or.inl h1
      by_cases h2 : q = y; · exact Or.inr (Or.inl h2)
      have hm : q ∈ ({z} : Finset (Fin n)) := by rw [← hz_eq]; simp [h1, h2]
      exact Or.inr (Or.inr (Finset.mem_singleton.mp hm))
    have hyz : H.Adj y z := hK3.2 y z (Ne.symm hzm.2)
    have hza : H.Adj z a := hK3.2 z a hzm.1
    let P : PathPiece H := ⟨a, y, Walk.cons hay Walk.nil, by rw [Walk.isPath_def]; simp [hay.ne], hay.ne⟩
    let Q : PathPiece H := ⟨y, a, Walk.cons hyz (Walk.cons hza Walk.nil),
      by rw [Walk.isPath_def]; simp [Ne.symm hzm.2, hay.ne.symm, hzm.1], hay.ne.symm⟩
    have hPQ : Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e h1 h2
      simp only [P, Q, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rw [h1] at h2
      rcases h2 with h | h <;> rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩
      · exact hay.ne l
      · exact hzm.1 l.symm
      · exact hzm.1 l.symm
      · exact hzm.2 r.symm
    have hcov : edgeUnion [P, Q] = H.edgeSet := by
      ext e; induction e using Sym2.ind with | _ p q =>
      simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨R, rfl | rfl, hR⟩
        · exact P.walk.toSubgraph.edgeSet_subset hR
        · exact Q.walk.toSubgraph.edgeSet_subset hR
      · intro hpq
        rcases hall p with rfl | rfl | rfl <;> rcases hall q with rfl | rfl | rfl
        · exact absurd hpq (H.loopless.irrefl _)
        · exact ⟨P, Or.inl rfl, by simp [P]⟩
        · exact ⟨Q, Or.inr rfl, by rw [Sym2.eq_swap]; simp [Q]⟩
        · exact ⟨P, Or.inl rfl, by rw [Sym2.eq_swap]; simp [P]⟩
        · exact absurd hpq (H.loopless.irrefl _)
        · exact ⟨Q, Or.inr rfl, by simp [Q]⟩
        · exact ⟨Q, Or.inr rfl, by simp [Q]⟩
        · exact ⟨Q, Or.inr rfl, by rw [Sym2.eq_swap]; simp [Q]⟩
        · exact absurd hpq (H.loopless.irrefl _)
    have hpd : PairwiseEdgeDisj [P, Q] := by
      rw [PairwiseEdgeDisj, List.pairwise_cons]
      exact ⟨fun R hR => by rw [List.mem_singleton.mp hR]; exact hPQ, List.pairwise_singleton _ _⟩
    refine ⟨P, [Q], ⟨hpd, hcov⟩, ?_, rfl, ?_, ?_⟩
    · have hn3 : n = 3 := by simpa using hK3.1
      simp [hn3]
    · intro v hv; simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl; exact ha; exact hyV
    · intro e he; simp only [P, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [he]; exact hayE
  · -- `K₅`: direct from `k5_end_avoid`!
    obtain ⟨P, rest, hdec, hlen, hfst, hv, he⟩ := k5_end_avoid H hK5 a avoidV hV ha avoidE hE
    have hn5 : n = 5 := by simpa using hK5.1
    refine ⟨P, rest, hdec, by simp [hn5]; omega, hfst, fun z hz hzV => hv z hzV hz,
      fun e he' heE => he e heE ((Walk.mem_edges_toSubgraph _).mp he')⟩
  · -- `K₅ - e`: take `P = [a, y]` + 2-path decomposition of `H - s(a, y)` (`decomp_k5_minus_two_edges'`)!
    rcases hK5me with ⟨hcard5, x₀, y₀, hxy₀, hadj⟩
    have hay_ne : s(a, y) ≠ s(x₀, y₀) := ((hadj a y).mp hay).2
    let H' : SimpleGraph (Fin n) := H.deleteEdges {s(a, y)}
    have hH'_adj : ∀ p q : Fin n, H'.Adj p q ↔ p ≠ q ∧ s(p, q) ≠ s(x₀, y₀) ∧ s(p, q) ≠ s(a, y) := by
      intro p q; simp only [H', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, hadj]; tauto
    obtain ⟨L', ⟨hpd', hu'⟩, hlen'⟩ := decomp_k5_minus_two_edges' H' hcard5 hxy₀ hay.ne hay_ne.symm hH'_adj
    let f : H' →g H := SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _)
    let liftH' : PathPiece H' → PathPiece H := fun Q =>
      ⟨Q.fst, Q.snd, Q.walk.map f, Q.isPath.map (fun _ _ h => h), Q.ne_ends⟩
    have hlift_e : ∀ Q : PathPiece H', (liftH' Q).walk.toSubgraph.edgeSet = Q.walk.toSubgraph.edgeSet := by
      intro Q; ext e; simp only [liftH', Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
      constructor
      · rintro ⟨e', he', heq⟩
        have hmap : Sym2.map f e' = e' := by
          induction e' using Sym2.ind with | _ p q => rfl
        rw [hmap] at heq; exact heq ▸ he'
      · intro he; refine ⟨e, he, ?_⟩; induction e using Sym2.ind with | _ p q => rfl
    let P : PathPiece H := ⟨a, y, Walk.cons hay Walk.nil, by rw [Walk.isPath_def]; simp [hay.ne], hay.ne⟩
    let rest : List (PathPiece H) := L'.map liftH'
    have hpd_rest : PairwiseEdgeDisj rest := by
      rw [PairwiseEdgeDisj, List.pairwise_map]
      refine List.Pairwise.imp (fun {A B} hAB => ?_) hpd'
      rw [hlift_e, hlift_e]; exact hAB
    have hP_disj : ∀ Q ∈ rest, Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
      intro Q hQ
      rcases List.mem_map.mp hQ with ⟨Q', _, rfl⟩
      rw [hlift_e, Set.disjoint_left]; intro e h1 h2
      simp only [P, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1
      have hH'e : e ∈ H'.edgeSet := Q'.walk.toSubgraph.edgeSet_subset h2
      rw [h1] at hH'e
      exact (SimpleGraph.deleteEdges_adj.mp hH'e).2 rfl
    have hcov : edgeUnion (P :: rest) = H.edgeSet := by
      ext e; simp only [mem_edgeUnion_iff'', List.mem_cons, rest, List.mem_map]
      constructor
      · rintro ⟨Q, rfl | ⟨Q', _, rfl⟩, hQ⟩
        · exact P.walk.toSubgraph.edgeSet_subset hQ
        · exact (liftH' Q').walk.toSubgraph.edgeSet_subset hQ
      · intro he
        by_cases heq : e = s(a, y)
        · exact ⟨P, Or.inl rfl, by rw [heq]; simp [P]⟩
        · have he' : e ∈ H'.edgeSet := by
            induction e using Sym2.ind with | _ p q =>
            exact SimpleGraph.deleteEdges_adj.mpr ⟨he, heq⟩
          obtain ⟨Q', hQ'L, heQ'⟩ := (mem_edgeUnion_iff'' L' e).mp (hu'.symm ▸ he')
          exact ⟨liftH' Q', Or.inr ⟨Q', hQ'L, rfl⟩, by rw [hlift_e]; exact heQ'⟩
    have hn5 : n = 5 := by simpa using hcard5
    refine ⟨P, rest, ⟨by rw [PairwiseEdgeDisj, List.pairwise_cons]; exact ⟨hP_disj, hpd_rest⟩, hcov⟩,
      by simp [rest, hn5]; omega, rfl, ?_, ?_⟩
    · intro z hz; simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl; exact ha; exact hyV
    · intro e he; simp only [P, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [he]; exact hayE

/-! ## Section 3: `subdivK5meHyp_proved : SubdivK5meHyp` -/

theorem subdivK5meHyp_proved : SubdivK5meHyp := by
  intro H _ hK5me a b hab
  obtain ⟨hcard5, v₃, v₄, h34, hadj⟩ := (isK5MinusE_c3_iff_c2 H).mp hK5me
  obtain ⟨v₀, v₁, v₂, h01, h02, h12, h03, h04, h13, h14, h23, h24, hall⟩ :=
    exists_five_verts_from_two' hcard5 h34
  refine k5_minus_e_subdiv_two_paths (subdivEdgeGraph H a b)
    (v₀ := some v₀) (v₁ := some v₁) (v₂ := some v₂) (v₃ := some v₃) (v₄ := some v₄) (z := none)
    (by simp [h01]) (by simp [h02]) (by simp [h03]) (by simp [h04]) (by simp)
    (by simp [h12]) (by simp [h13]) (by simp [h14]) (by simp)
    (by simp [h23]) (by simp [h24]) (by simp)
    (by simp [h34]) (by simp) (by simp)
    (fun u => by
      cases u with
      | none => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      | some w =>
        rcases hall w with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl)))
    (t₁ := some a) (t₂ := some b)
    (by simp [hab.ne]) (by simp) (by simp)
    (fun heq => by
      have hab_ne : s(a, b) ≠ s(v₃, v₄) := ((hadj a b).mp hab).2
      apply hab_ne
      rcases Sym2.eq_iff.mp heq with ⟨l, r⟩ | ⟨l, r⟩
      · rw [Option.some.inj l, Option.some.inj r]
      · rw [Option.some.inj l, Option.some.inj r, Sym2.eq_swap])
    (fun p q => by
      cases p with
      | none =>
        cases q with
        | none => simp [subdivEdgeGraph]
        | some w =>
          simp only [subdivEdgeGraph, ne_eq, not_true_eq_false, false_and, false_or, Sym2.eq_iff,
            reduceCtorEq, and_false, or_false, Option.some.injEq, true_and]
      | some u =>
        cases q with
        | none =>
          simp only [subdivEdgeGraph, ne_eq, not_true_eq_false, false_and, and_false, false_or,
            Sym2.eq_iff, reduceCtorEq, Option.some.injEq, and_true, or_false]
        | some w =>
          simp only [subdivEdgeGraph, hadj, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
            Option.some.injEq, Sym2.eq_iff, and_false]
          tauto)

/-! ## Section 4A: `C5StepHyp` Helpers, Twin-`C5b` Lift, and `C5` Deg-2 Step -/

/-- Transport the `Fin m` strong induction hypothesis to an arbitrary finite type `W`. -/
private lemma strongBP_of_ih_arb {n : ℕ}
    (ih : ∀ (m : ℕ), m < n → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin m, H.degree v ≤ 5) → StrongBP H)
    {W : Type} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (hlt : Fintype.card W < n) (hKconn : K.Connected) (hKΔ : ∀ v : W, K.degree v ≤ 5) :
    StrongBP K := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let K' : SimpleGraph (Fin (Fintype.card W)) := SimpleGraph.comap e.symm K
  let iso : K ≃g K' := { toEquiv := e, map_rel_iff' := by intro x y; simp [K'] }
  have hK'conn : K'.Connected := by
    obtain ⟨w₀⟩ := hKconn.nonempty
    have hne : Nonempty (Fin (Fintype.card W)) := ⟨e w₀⟩
    refine @SimpleGraph.Connected.mk _ _ ?_ hne
    intro x y
    obtain ⟨p⟩ := hKconn (e.symm x) (e.symm y)
    exact ⟨(p.map iso.toHom).copy (by simp [iso]) (by simp [iso])⟩
  have hK'Δ : ∀ v : Fin (Fintype.card W), K'.degree v ≤ 5 := fun v => by
    have hdeg : K'.degree v = K.degree (e.symm v) := by
      rw [← K'.card_neighborFinset_eq_degree, ← K.card_neighborFinset_eq_degree]
      have hmap : (K.neighborFinset (e.symm v)).image e = K'.neighborFinset v := by
        ext y; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨z, hz, rfl⟩; simpa [iso] using iso.map_rel_iff.mpr hz
        · intro hy; refine ⟨e.symm y, ?_, by simp⟩; exact iso.symm.map_rel_iff.mpr hy
      rw [← hmap, Finset.card_image_of_injective _ e.injective]
    rw [hdeg]; exact hKΔ _
  exact strongBP_of_iso iso.symm (ih (Fintype.card W) hlt K' hK'conn hK'Δ)

/-- Helper: in ANY path-list decomposition `L` of `H`, every odd-degree vertex `v` is an endpoint
of at least one path `P ∈ L`! -/
private lemma exists_end_of_odd_degree {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L : List (PathPiece H)} (hL : IsPathListDecomp H L)
    {v : V} (hodd : Odd (H.degree v)) :
    ∃ P ∈ L, v = P.fst ∨ v = P.snd := by
  have hpos : 0 < endCount L v :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Erdos583.C1LocalPivot.one_le_endCount_of_odd_degree hL hodd)
  have hex : ∀ (M : List (PathPiece H)), 0 < endCount M v → ∃ P ∈ M, v = P.fst ∨ v = P.snd := by
    intro M; induction M with
    | nil => simp
    | cons P rest ih =>
      intro h; rw [endCount_cons] at h
      by_cases hp : v = P.fst ∨ v = P.snd
      · exact ⟨P, List.mem_cons_self .., hp⟩
      · simp [hp] at h
        obtain ⟨Q, hQ, hQend⟩ := ih h
        exact ⟨Q, List.mem_cons_of_mem _ hQ, hQend⟩
  exact hex L hpos

/-- Helper: build `StrongBP G` when `6 ≤ Fintype.card V` from `∃ L, IsPathListDecomp G L ∧ L.length ≤ Fintype.card V / 2`. -/
private lemma strongBP_of_le_half {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : List (PathPiece G)} (hL : IsPathListDecomp G L) (hlen : L.length ≤ Fintype.card V / 2) :
    StrongBP G :=
  ⟨L, hL, fun _ => hlen.trans (by omega), fun _ => hlen⟩

/-- Helper: connectivity of `H` on `S` when every `G`-edge inside `S` lies in `H`, `H.Reachable x y`,
and every vertex in `Sᶜ` ONLY connects to `S` via `{x, y}`! (Set `x = y` for a single exit!) -/
private lemma connected_of_block_two_exits {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {S : Set V}
    {H : SimpleGraph S}
    (hG_in_H : ∀ a b : S, G.Adj a.1 b.1 → H.Adj a b)
    {x y : S} (hxyH : H.Reachable x y)
    (hcut : ∀ p : V, p ∉ S → ∀ q : S, G.Adj p q.1 → q = x ∨ q = y) :
    H.Connected := by
  have hne : Nonempty S := ⟨x⟩
  refine @SimpleGraph.Connected.mk _ _ ?_ hne
  have hxy_any : ∀ a b : S, (a = x ∨ a = y) → (b = x ∨ b = y) → H.Reachable a b := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact SimpleGraph.Reachable.refl _
    · exact hxyH
    · exact hxyH.symm
    · exact SimpleGraph.Reachable.refl _
  have hfirst : ∀ {p0 b : V} (q : G.Walk p0 b), p0 ∉ S → b ∈ S →
      ∃ (z : S) (q' : G.Walk z.1 b), q'.length ≤ q.length ∧ (z = x ∨ z = y) := by
    intro p0 b q
    induction q with
    | nil => intro h hb; exact absurd hb h
    | @cons s1 s2 _ hs12 q'' ihq =>
      intro hs1 hb
      by_cases hs2 : s2 ∈ S
      · exact ⟨⟨s2, hs2⟩, q'', by simp, hcut s1 hs1 ⟨s2, hs2⟩ hs12⟩
      · obtain ⟨z, q', hql, hz⟩ := ihq hs2 hb
        exact ⟨z, q', by simp; omega, hz⟩
  -- Strong induction on walk length `k`!
  have hreach_len : ∀ k : ℕ, ∀ {a b : V} (p : G.Walk a b), p.length = k →
      ∀ (ha : a ∈ S) (hb : b ∈ S), H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a b p hlen ha hb
      cases p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons _ v _ hav r =>
        by_cases hv : v ∈ S
        · exact (hG_in_H ⟨a, ha⟩ ⟨v, hv⟩ hav).reachable.trans
            (ih r.length (by simp [← hlen]) r rfl hv hb)
        · have ha_xy : (⟨a, ha⟩ : S) = x ∨ ⟨a, ha⟩ = y := hcut v hv ⟨a, ha⟩ hav.symm
          obtain ⟨z, q', hql, hz_xy⟩ := hfirst r hv hb
          have hlt : q'.length < k := by simp [← hlen]; omega
          exact (hxy_any ⟨a, ha⟩ z ha_xy hz_xy).trans (ih q'.length hlt q' rfl z.2 hb)
  intro a b
  obtain ⟨p⟩ := hconn a.1 b.1
  exact hreach_len p.length p rfl a.2 b.2

/-- **Twin-`C5b` Lift (`bp_C5b_twin_lift`):**
Triangle `(u, v, w)` with `deg v = 2`, `deg u = deg w = 4`, and SHARED external neighbors
`N(u) = {v, w, x, y}` and `N(w) = {u, v, x, y}` (`x ≠ y`).
Let `S = ({u, v, w}ᶜ : Set V)` (`|S| = n - 3`).
- If `¬ G.Adj x y`: `H := bpAddVirtualEdge G S xS yS` is connected, `Δ(H) ≤ 5`, and ANY `L'` lifts to `L` with `L.length = L'.length + 1`!
- If `G.Adj x y`: `H := G.induce S` is connected, `Δ(H) ≤ 5`, and ANY `L'` lifts to `L` with `L.length = L'.length + 1`!
In BOTH cases, `⌈(n - 3)/2⌉ + 1 ≤ ⌊n/2⌋` for ALL `n ≥ 6` (even when `H` is an exception `{K₃, K₅, K₅ - e}`!)! -/
private lemma bp_C5b_twin_lift {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ z : Fin n, G.degree z ≤ 5) (h6 : 6 ≤ n)
    {u v w x y : Fin n}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hv2 : G.degree v = 2)
    (hNu : G.neighborFinset u = {v, w, x, y})
    (hNw : G.neighborFinset w = {u, v, x, y})
    (hxy : x ≠ y)
    (hx_out : x ≠ u ∧ x ≠ v ∧ x ≠ w) (hy_out : y ≠ u ∧ y ≠ v ∧ y ≠ w)
    (ih : ∀ (m : ℕ), m < n → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → (∀ z : Fin m, H.degree z ≤ 5) → StrongBP H) :
    StrongBP G := by
  classical
  let S : Set (Fin n) := ({u, v, w}ᶜ : Set (Fin n))
  have hxS : x ∈ S := by simp [S, hx_out]
  have hyS : y ∈ S := by simp [S, hy_out]
  let xS : S := ⟨x, hxS⟩
  let yS : S := ⟨y, hyS⟩
  have hxyS : xS ≠ yS := fun h => hxy (congrArg Subtype.val h)
  have hS_card : Fintype.card S = n - 3 := by
    have h1 : Fintype.card S = (Finset.univ \ ({u, v, w} : Finset (Fin n))).card := by
      rw [Fintype.card_subtype]; congr 1; ext z; simp [S]
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem, Finset.card_pair hvw.ne]
    simp [huv.ne, hwu.ne.symm]
  have hxu : G.Adj x u := ((mem_neighborFinset G u x).mp (by rw [hNu]; simp)).symm
  have hxw : G.Adj x w := ((mem_neighborFinset G w x).mp (by rw [hNw]; simp)).symm
  have hyu : G.Adj y u := ((mem_neighborFinset G u y).mp (by rw [hNu]; simp)).symm
  have hyw : G.Adj y w := ((mem_neighborFinset G w y).mp (by rw [hNw]; simp)).symm
  have hNv : ∀ z, G.Adj v z → z = u ∨ z = w := by
    have heq : G.neighborFinset v = {u, w} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hwu.ne.symm, card_neighborFinset_eq_degree, hv2])
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]; rcases hz with rfl | rfl; exact huv.symm; exact hvw
    intro z hz; have hm : z ∈ ({u, w} : Finset (Fin n)) := heq ▸ (mem_neighborFinset G v z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNu' : ∀ z, G.Adj u z → z = v ∨ z = w ∨ z = x ∨ z = y := fun z hz => by
    have hm : z ∈ ({v, w, x, y} : Finset (Fin n)) := hNu ▸ (mem_neighborFinset G u z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNw' : ∀ z, G.Adj w z → z = u ∨ z = v ∨ z = x ∨ z = y := fun z hz => by
    have hm : z ∈ ({u, v, x, y} : Finset (Fin n)) := hNw ▸ (mem_neighborFinset G w z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hcut : ∀ p : Fin n, p ∉ S → ∀ q : S, G.Adj p q.1 → q = xS ∨ q = yS := by
    intro p hp q hpq
    simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hp
    rcases hp with rfl | rfl | rfl
    · rcases hNu' q.1 hpq with h | h | h | h
      · exact absurd (by simp [S, h]) q.2
      · exact absurd (by simp [S, h]) q.2
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rcases hNv q.1 hpq with h | h
      · exact absurd (by simp [S, h]) q.2
      · exact absurd (by simp [S, h]) q.2
    · rcases hNw' q.1 hpq with h | h | h | h
      · exact absurd (by simp [S, h]) q.2
      · exact absurd (by simp [S, h]) q.2
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
  have hmap_inj : Function.Injective (Sym2.map (Subtype.val : S → Fin n)) :=
    Sym2.map.injective Subtype.val_injective
  by_cases hxy_adj : G.Adj x y
  · -- **Subcase B (`G.Adj x y`):** `H = G.induce S`, split `P₁` at `s(xS, yS)`, glue `[x, y, u, w, v]` & `[y, w, x, u, v]`!
    let H : SimpleGraph S := G.induce S
    have hHconn : H.Connected := connected_of_block_two_exits hconn (fun _ _ h => h) (show H.Adj xS yS from hxy_adj).reachable hcut
    have hHΔ : ∀ z : S, H.degree z ≤ 5 := fun z => by
      have hsub : (H.neighborFinset z).image Subtype.val ⊆ G.neighborFinset z.1 := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨w', hw', rfl⟩
        exact (mem_neighborFinset G z.1 w'.1).mpr ((mem_neighborFinset H z w').mp hw')
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree] at hle
      exact hle.trans (hΔ z.1)
    obtain ⟨L', hL', hL'_exc, hL'_non⟩ := strongBP_of_ih_arb ih H (by omega) hHconn hHΔ
    have hL'_le : L'.length + 1 ≤ n / 2 := by
      by_cases he : Erdos583.C3BPComponentAssembly.IsBPException H
      · have hc := card_of_isBPException he
        have hlen := hL'_exc he
        rw [hS_card] at hc hlen; omega
      · have hlen := hL'_non he
        rw [hS_card] at hlen; omega
    obtain ⟨hpd', hu'⟩ := hL'
    obtain ⟨P₁, hP1L, hP1_xy⟩ := (mem_edgeUnion_iff'' L' s(xS, yS)).mp (hu'.symm ▸ hxy_adj)
    have hdisj_L' := pairwiseEdgeDisj_forall hpd'
    -- Lift all other paths `Q ∈ L' \ {P₁}` directly into `G`!
    let E_blk : Set (Sym2 (Fin n)) := {s(u, v), s(v, w), s(w, u), s(x, u), s(x, w), s(y, u), s(y, w), s(x, y)}
    have hblk_disj : Disjoint ((Sym2.map Subtype.val) '' (H.edgeSet \ {s(xS, yS)})) E_blk := by
      rw [Set.disjoint_left]; rintro e ⟨e₀, ⟨_, hne⟩, rfl⟩ heB
      induction e₀ using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, E_blk, Set.mem_insert_iff, Set.mem_singleton_iff] at heB
      rcases heB with h | h | h | h | h | h | h | h
      · rcases Sym2.eq_iff.mp h with ⟨l, _⟩ | ⟨l, _⟩ <;> (apply a.2; simp [S, l])
      · rcases Sym2.eq_iff.mp h with ⟨l, _⟩ | ⟨l, _⟩ <;> (apply a.2; simp [S, l])
      · rcases Sym2.eq_iff.mp h with ⟨l, _⟩ | ⟨l, _⟩ <;> (apply a.2; simp [S, l])
      · rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;> solve | (apply a.2; simp [S, l]) | (apply b.2; simp [S, r])
      · rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;> solve | (apply a.2; simp [S, l]) | (apply b.2; simp [S, r])
      · rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;> solve | (apply a.2; simp [S, l]) | (apply b.2; simp [S, r])
      · rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;> solve | (apply a.2; simp [S, l]) | (apply b.2; simp [S, r])
      · apply hne; rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩
        · have ha : a = xS := Subtype.ext l; have hb : b = yS := Subtype.ext r; rw [ha, hb]
          rfl
        · have ha : a = yS := Subtype.ext l; have hb : b = xS := Subtype.ext r; rw [ha, hb, Sym2.eq_swap]
          rfl
    have hblk_cov : ((Sym2.map Subtype.val) '' (H.edgeSet \ {s(xS, yS)})) ∪ E_blk = G.edgeSet := by
      ext e; induction e using Sym2.ind with | _ p q =>
      simp only [Set.mem_union, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, E_blk, Set.mem_insert_iff]
      constructor
      · rintro (⟨e₀, ⟨he₀, _⟩, heq⟩ | h | h | h | h | h | h | h | h)
        · induction e₀ using Sym2.ind with | _ a b => rw [← heq]; exact he₀
        · rw [h]; exact huv
        · rw [h]; exact hvw
        · rw [h]; exact hwu
        · rw [h]; exact hxu
        · rw [h]; exact hxw
        · rw [h]; exact hyu
        · rw [h]; exact hyw
        · rw [h]; exact hxy_adj
      · intro hpq; change G.Adj p q at hpq
        by_cases hp : p ∈ S
        · by_cases hq : q ∈ S
          · by_cases heq : s(⟨p, hp⟩, ⟨q, hq⟩) = s(xS, yS)
            · right; rcases Sym2.eq_iff.mp heq with ⟨l, r⟩ | ⟨l, r⟩
              · have hl : p = x := congrArg Subtype.val l; have hr : q = y := congrArg Subtype.val r
                rw [hl, hr]; simp
              · have hl : p = y := congrArg Subtype.val l; have hr : q = x := congrArg Subtype.val r
                rw [hl, hr, Sym2.eq_swap]; simp
            · exact Or.inl ⟨s(⟨p, hp⟩, ⟨q, hq⟩), ⟨hpq, heq⟩, rfl⟩
          · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hq
            rcases hq with rfl | rfl | rfl
            · rcases hNu' p hpq.symm with rfl | rfl | rfl | rfl
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · right; simp
              · right; simp
            · rcases hNv p hpq.symm with rfl | rfl
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
            · rcases hNw' p hpq.symm with rfl | rfl | rfl | rfl
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · right; simp
              · right; simp
        · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hp
          rcases hp with rfl | rfl | rfl
          · rcases hNu' q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
          · rcases hNv q hpq with rfl | rfl <;> (right; simp)
          · rcases hNw' q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
    -- The two explicit 4-edge paths covering `E_blk`:
    -- `B₁ = [x, y, u, w, v]` (`xy, yu, uw, wv`) and `B₂ = [y, w, x, u, v]` (`yw, wx, xu, uv`)!
    let B₁ : PathPiece G := ⟨x, v, Walk.cons hxy_adj (Walk.cons hyu (Walk.cons hwu.symm (Walk.cons hvw.symm Walk.nil))),
      by rw [Walk.isPath_def]; simp [hxy, hx_out.1, hx_out.2.2, hx_out.2.1, hy_out.1, hy_out.2.2, hy_out.2.1, hwu.ne.symm, huv.ne, hvw.ne.symm], hx_out.2.1⟩
    let B₂ : PathPiece G := ⟨y, v, Walk.cons hyw (Walk.cons hxw.symm (Walk.cons hxu (Walk.cons huv Walk.nil))),
      by rw [Walk.isPath_def]; simp [hy_out.2.2, hxy.symm, hy_out.1, hy_out.2.1, hx_out.2.2.symm, hwu.ne, hvw.ne.symm, hx_out.1, hx_out.2.1, huv.ne], hy_out.2.1⟩
    have hB12_disj : Disjoint B₁.walk.toSubgraph.edgeSet B₂.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e h1 h2
      simp only [B₁, B₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
      simp [huv.ne, huv.ne.symm, hvw.ne, hvw.ne.symm, hwu.ne, hwu.ne.symm,
        hx_out.1, hx_out.1.symm, hx_out.2.1, hx_out.2.1.symm, hx_out.2.2, hx_out.2.2.symm,
        hy_out.1, hy_out.1.symm, hy_out.2.1, hy_out.2.1.symm, hy_out.2.2, hy_out.2.2.symm, hxy, hxy.symm] at h
    have hB12_cov : B₁.walk.toSubgraph.edgeSet ∪ B₂.walk.toSubgraph.edgeSet = E_blk := by
      ext e; simp only [B₁, B₂, E_blk, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) <;>
        solve | simp only [true_or, or_true] | (rw [Sym2.eq_swap]; simp only [true_or, or_true])
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        solve | simp only [true_or, or_true] | (rw [Sym2.eq_swap]; simp only [true_or, or_true])
    -- Split `P₁` at `s(xS, yS)` into optional `wL` (ending at `xS`, avoiding `yS`) and `wR` (starting at `yS`, avoiding `xS`)!
    obtain ⟨a0, b0, hxy_p, wL, wR, hpath_app, hedge_app, _, _⟩ :=
      split_path_at_edge P₁ ((Walk.mem_edges_toSubgraph _).mp hP1_xy)
    have hnd_app := hpath_app.support_nodup
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnd_app
    have hndL : wL.support.Nodup := hnd_app.1
    have hndR : wR.support.Nodup := hnd_app.2.1
    have hL_no_y : yS ∉ wL.support := fun hy => hnd_app.2.2 yS hy yS (Walk.start_mem_support wR) rfl
    have hR_no_x : xS ∉ wR.support := fun hx => hnd_app.2.2 xS (Walk.end_mem_support wL) xS hx rfl
    have hLR_disj_e : Disjoint wL.toSubgraph.edgeSet wR.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e h1 h2
      induction e using Sym2.ind with | _ p q =>
      exact hnd_app.2.2 p (Walk.fst_mem_support_of_mem_edges wL ((Walk.mem_edges_toSubgraph _).mp h1))
        p (Walk.fst_mem_support_of_mem_edges wR ((Walk.mem_edges_toSubgraph _).mp h2)) rfl
    have hLR_cov : insert s(xS, yS) (wL.toSubgraph.edgeSet ∪ wR.toSubgraph.edgeSet) = P₁.walk.toSubgraph.edgeSet := by
      rw [← hedge_app]; ext e
      simp only [Set.mem_insert_iff, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_append,
        Walk.edges_cons, List.mem_append, List.mem_cons]
      tauto
    -- Build `R₁` (`B₁` or `merge_fst (lift wL.reverse) B₁`) and `R₂` (`B₂` or `merge_fst (lift wR) B₂`)!
    have hmk_R1 : ∃ R₁ : PathPiece G,
        R₁.walk.toSubgraph.edgeSet = ((Sym2.map Subtype.val) '' wL.toSubgraph.edgeSet) ∪ B₁.walk.toSubgraph.edgeSet := by
      cases wL with
      | nil => exact ⟨B₁, by simp⟩
      | @cons _ p1 _ h01 w' =>
        have hne : a0 ≠ xS := fun h => by
          subst h; rw [Walk.support_cons, List.nodup_cons] at hndL
          exact hndL.1 (Walk.end_mem_support w')
        let PLH : PathPiece H := ⟨xS, a0, (Walk.cons h01 w').reverse,
          (Walk.isPath_def _).mpr (by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hndL), hne.symm⟩
        let PLG : PathPiece G := liftPathToG PLH (fun e he => by
          induction e using Sym2.ind with | _ a b =>
          have hadj : H.Adj a b := Walk.adj_of_mem_edges PLH.walk he
          simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet]; exact hadj)
        obtain ⟨R₁, hR1_e, _, _, _⟩ := merge_fst PLG B₁ rfl rfl (fun z hz1 hz2 => by
          rw [liftPathToG_support, List.mem_map] at hz1
          rcases hz1 with ⟨q, hq, rfl⟩
          simp only [B₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
          rcases hz2 with h | h | h | h | h
          · exact h
          · have hqy : q = yS := Subtype.ext h
            rw [hqy] at hq
            have : yS ∈ (Walk.cons h01 w').support := by
              rw [← List.mem_reverse, ← Walk.support_reverse]; exact hq
            exact absurd this hL_no_y
          · exact absurd (by simp [S, h]) q.2
          · exact absurd (by simp [S, h]) q.2
          · exact absurd (by simp [S, h]) q.2)
        refine ⟨R₁, ?_⟩
        rw [hR1_e, liftPathToG_edgeSet]
        congr 2; ext e
        simp only [PLH, Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]
    have hmk_R2 : ∃ R₂ : PathPiece G,
        R₂.walk.toSubgraph.edgeSet = ((Sym2.map Subtype.val) '' wR.toSubgraph.edgeSet) ∪ B₂.walk.toSubgraph.edgeSet := by
      cases wR with
      | nil => exact ⟨B₂, by simp⟩
      | @cons _ p1 _ h01 w' =>
        have hne : yS ≠ b0 := fun h => by
          subst h; rw [Walk.support_cons, List.nodup_cons] at hndR
          exact hndR.1 (Walk.end_mem_support w')
        let PRH : PathPiece H := ⟨yS, b0, Walk.cons h01 w', (Walk.isPath_def _).mpr hndR, hne⟩
        let PRG : PathPiece G := liftPathToG PRH (fun e he => by
          induction e using Sym2.ind with | _ a b =>
          have hadj : H.Adj a b := Walk.adj_of_mem_edges PRH.walk he
          simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet]; exact hadj)
        obtain ⟨R₂, hR2_e, _, _, _⟩ := merge_fst PRG B₂ rfl rfl (fun z hz1 hz2 => by
          rw [liftPathToG_support, List.mem_map] at hz1
          rcases hz1 with ⟨q, hq, rfl⟩
          simp only [B₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
          rcases hz2 with h | h | h | h | h
          · exact h
          · exact absurd (by simp [S, h]) q.2
          · have hqx : q = xS := Subtype.ext h
            rw [hqx] at hq
            exact absurd (show xS ∈ (Walk.cons h01 w').support from hq) hR_no_x
          · exact absurd (by simp [S, h]) q.2
          · exact absurd (by simp [S, h]) q.2)
        refine ⟨R₂, ?_⟩
        rw [hR2_e, liftPathToG_edgeSet]
    obtain ⟨R₁, hR1_e⟩ := hmk_R1
    obtain ⟨R₂, hR2_e⟩ := hmk_R2
    -- `R₁` and `R₂` are edge-disjoint and cover `((map '' (P₁ \ {s(xS, yS)})) ∪ E_blk)`!
    have hL_sub : (Sym2.map Subtype.val) '' wL.toSubgraph.edgeSet ⊆ (Sym2.map Subtype.val) '' (H.edgeSet \ {s(xS, yS)}) :=
      Set.image_mono (fun e he => ⟨wL.toSubgraph.edgeSet_subset he, fun heq => by
        rw [heq] at he
        exact hL_no_y (Walk.snd_mem_support_of_mem_edges wL ((Walk.mem_edges_toSubgraph _).mp he))⟩)
    have hR_sub : (Sym2.map Subtype.val) '' wR.toSubgraph.edgeSet ⊆ (Sym2.map Subtype.val) '' (H.edgeSet \ {s(xS, yS)}) :=
      Set.image_mono (fun e he => ⟨wR.toSubgraph.edgeSet_subset he, fun heq => by
        rw [heq] at he
        exact hR_no_x (Walk.fst_mem_support_of_mem_edges wR ((Walk.mem_edges_toSubgraph _).mp he))⟩)
    have hB1_sub : B₁.walk.toSubgraph.edgeSet ⊆ E_blk := fun e he => hB12_cov ▸ Or.inl he
    have hB2_sub : B₂.walk.toSubgraph.edgeSet ⊆ E_blk := fun e he => hB12_cov ▸ Or.inr he
    have hR12_disj : Disjoint R₁.walk.toSubgraph.edgeSet R₂.walk.toSubgraph.edgeSet := by
      rw [hR1_e, hR2_e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      exact ⟨⟨Set.disjoint_image_of_injective hmap_inj hLR_disj_e, Disjoint.mono hL_sub hB2_sub hblk_disj⟩,
        ⟨(Disjoint.mono hR_sub hB1_sub hblk_disj).symm, hB12_disj⟩⟩
    -- Lift `L'` into `G` replacing `P₁` with `[R₁, R₂]`!
    let liftQ : PathPiece H → PathPiece G := fun Q =>
      liftPathToG Q (fun e he => by
        induction e using Sym2.ind with | _ a b =>
        have hadj : H.Adj a b := Walk.adj_of_mem_edges Q.walk he
        simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet]; exact hadj)
    let L_rest : List (PathPiece G) := (L'.filter (fun Q => decide (Q ≠ P₁))).map liftQ
    have hrest_len : L_rest.length + 1 = L'.length := by
      have hnd_L' : L'.Nodup := by
        have : ∀ l : List (PathPiece H), PairwiseEdgeDisj l → l.Nodup := by
          intro l hl; induction l with
          | nil => exact List.nodup_nil
          | cons A tl ih =>
            rw [PairwiseEdgeDisj, List.pairwise_cons] at hl
            rw [List.nodup_cons]
            refine ⟨fun hAm => ?_, ih hl.2⟩
            have hAA := hl.1 A hAm
            rcases A with ⟨a1, a2, wa, _, hnea⟩; dsimp only at hAA
            cases wa with
            | nil => exact hnea rfl
            | @cons _ z _ haz w' =>
              have hm : s(a1, z) ∈ (Walk.cons haz w').toSubgraph.edgeSet := by simp
              exact Set.disjoint_left.mp hAA hm hm
        exact this L' hpd'
      have hfin : (L'.filter (fun Q => decide (Q ≠ P₁))).toFinset = L'.toFinset.erase P₁ := by
        ext Q; simp [Finset.mem_erase, and_comm]
      have hc := congrArg Finset.card hfin
      rw [List.toFinset_card_of_nodup (hnd_L'.filter _), Finset.card_erase_of_mem (List.mem_toFinset.mpr hP1L),
        List.toFinset_card_of_nodup hnd_L'] at hc
      have hpos : 0 < L'.length := List.length_pos_of_mem hP1L
      simp only [L_rest, List.length_map]; omega
    have hP1_diff : P₁.walk.toSubgraph.edgeSet \ {s(xS, yS)} = wL.toSubgraph.edgeSet ∪ wR.toSubgraph.edgeSet := by
      ext e; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union]
      rw [← hLR_cov]; simp only [Set.mem_insert_iff, Set.mem_union]
      constructor
      · rintro ⟨rfl | h | h, hne⟩
        · exact absurd rfl hne
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · refine ⟨Or.inr (Or.inl h), fun heq => ?_⟩
          rw [heq] at h; exact hL_no_y (Walk.snd_mem_support_of_mem_edges wL ((Walk.mem_edges_toSubgraph _).mp h))
        · refine ⟨Or.inr (Or.inr h), fun heq => ?_⟩
          rw [heq] at h; exact hR_no_x (Walk.fst_mem_support_of_mem_edges wR ((Walk.mem_edges_toSubgraph _).mp h))
    have hpd_rest : PairwiseEdgeDisj L_rest := by
      rw [PairwiseEdgeDisj, List.pairwise_map]
      refine List.Pairwise.imp (fun {A B} hAB => ?_) (hpd'.filter _)
      simp only [liftQ, liftPathToG_edgeSet]
      exact Set.disjoint_image_of_injective hmap_inj hAB
    have hR_disj_rest : ∀ R ∈ ([R₁, R₂] : List (PathPiece G)), ∀ Q ∈ L_rest,
        Disjoint R.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
      intro R hR Q hQ
      rcases List.mem_map.mp hQ with ⟨Q', hQ'f, rfl⟩
      have hQ'm := List.mem_filter.mp hQ'f
      have hQ'ne : Q' ≠ P₁ := of_decide_eq_true hQ'm.2
      have hQ'_sub : (liftQ Q').walk.toSubgraph.edgeSet ⊆ (Sym2.map Subtype.val) '' (H.edgeSet \ {s(xS, yS)}) := by
        simp only [liftQ, liftPathToG_edgeSet]
        exact Set.image_mono (fun e he => ⟨Q'.walk.toSubgraph.edgeSet_subset he, fun heq =>
          Set.disjoint_left.mp (hdisj_L' Q' hQ'm.1 P₁ hP1L hQ'ne) he (heq ▸ hP1_xy)⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl
      · rw [hR1_e, Set.disjoint_union_left]
        refine ⟨?_, (Disjoint.mono hQ'_sub hB1_sub hblk_disj).symm⟩
        simp only [liftQ, liftPathToG_edgeSet]
        refine Set.disjoint_image_of_injective hmap_inj ?_
        exact Disjoint.mono_left (fun e he => hLR_cov ▸ Or.inr (Or.inl he)) (hdisj_L' P₁ hP1L Q' hQ'm.1 hQ'ne.symm)
      · rw [hR2_e, Set.disjoint_union_left]
        refine ⟨?_, (Disjoint.mono hQ'_sub hB2_sub hblk_disj).symm⟩
        simp only [liftQ, liftPathToG_edgeSet]
        refine Set.disjoint_image_of_injective hmap_inj ?_
        exact Disjoint.mono_left (fun e he => hLR_cov ▸ Or.inr (Or.inr he)) (hdisj_L' P₁ hP1L Q' hQ'm.1 hQ'ne.symm)
    have hpd_all : PairwiseEdgeDisj (R₁ :: R₂ :: L_rest) := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun Q hQ => ?_, fun Q hQ => hR_disj_rest R₂ (by simp) Q hQ, hpd_rest⟩
      rcases List.mem_cons.mp hQ with rfl | hQm
      · exact hR12_disj
      · exact hR_disj_rest R₁ (by simp) Q hQm
    have hu_all : edgeUnion (R₁ :: R₂ :: L_rest) = G.edgeSet := by
      rw [← hblk_cov, ← hB12_cov]; ext e
      simp only [mem_edgeUnion_iff'', List.mem_cons, L_rest, List.mem_map, List.mem_filter, Set.mem_union]
      constructor
      · rintro ⟨R, rfl | rfl | ⟨Q', ⟨hQ'L, hQ'ne⟩, rfl⟩, heR⟩
        · rw [hR1_e] at heR; rcases heR with h | h
          · exact Or.inl (hL_sub h)
          · exact Or.inr (Or.inl h)
        · rw [hR2_e] at heR; rcases heR with h | h
          · exact Or.inl (hR_sub h)
          · exact Or.inr (Or.inr h)
        · simp only [liftQ, liftPathToG_edgeSet] at heR
          rcases heR with ⟨e₀, he₀, rfl⟩
          exact Or.inl ⟨e₀, ⟨Q'.walk.toSubgraph.edgeSet_subset he₀, fun heq =>
            Set.disjoint_left.mp (hdisj_L' Q' hQ'L P₁ hP1L (of_decide_eq_true hQ'ne)) he₀ (heq ▸ hP1_xy)⟩, rfl⟩
      · rintro (⟨e₀, ⟨he₀H, hne⟩, rfl⟩ | h1 | h2)
        · obtain ⟨Q', hQ'L, heQ'⟩ := (mem_edgeUnion_iff'' L' e₀).mp (hu'.symm ▸ he₀H)
          by_cases h1 : Q' = P₁
          · subst Q'
            have hm : e₀ ∈ wL.toSubgraph.edgeSet ∪ wR.toSubgraph.edgeSet := hP1_diff ▸ ⟨heQ', hne⟩
            rcases hm with hL | hR
            · exact ⟨R₁, Or.inl rfl, hR1_e ▸ Or.inl ⟨e₀, hL, rfl⟩⟩
            · exact ⟨R₂, Or.inr (Or.inl rfl), hR2_e ▸ Or.inl ⟨e₀, hR, rfl⟩⟩
          · exact ⟨liftQ Q', Or.inr (Or.inr ⟨Q', ⟨hQ'L, decide_eq_true h1⟩, rfl⟩),
              by simp only [liftQ, liftPathToG_edgeSet]; exact ⟨e₀, heQ', rfl⟩⟩
        · exact ⟨R₁, Or.inl rfl, hR1_e ▸ Or.inr h1⟩
        · exact ⟨R₂, Or.inr (Or.inl rfl), hR2_e ▸ Or.inr h2⟩
    refine strongBP_of_le_half ⟨hpd_all, hu_all⟩ ?_
    simp only [List.length_cons, Fintype.card_fin]; omega
  · -- **Subcase A (`¬ G.Adj x y`):** `H = bpAddVirtualEdge G S xS yS`, subdivide `s(xS, yS)` by `[x, u, v, w, y]` + `[x, w, u, y]`!
    let H : SimpleGraph S := bpAddVirtualEdge G S xS yS
    have hxyH : H.Adj xS yS := Or.inr ⟨hxyS, rfl⟩
    have hHconn : H.Connected := connected_of_block_two_exits hconn (fun _ _ h => Or.inl h) hxyH.reachable hcut
    have hHΔ : ∀ z : S, H.degree z ≤ 5 := fun z => by
      by_cases hzx : z = xS
      · subst z
        have hnb : insert y (G.neighborFinset x) = insert u (insert w ((H.neighborFinset xS).image Subtype.val)) := by
          ext q; simp only [Finset.mem_insert, mem_neighborFinset, Finset.mem_image, Subtype.exists]
          constructor
          · rintro (hqy | hxq)
            · subst q; exact Or.inr (Or.inr ⟨y, hyS, Or.inr ⟨hxyS, rfl⟩, rfl⟩)
            · by_cases h1 : q = u; · exact Or.inl h1
              by_cases h2 : q = w; · exact Or.inr (Or.inl h2)
              have h3 : q ≠ v := fun h => by subst h; rcases hNv x hxq.symm with rfl | rfl; exact hx_out.1 rfl; exact hx_out.2.2 rfl
              exact Or.inr (Or.inr ⟨q, by simp [S, h1, h2, h3], Or.inl hxq, rfl⟩)
          · rintro (rfl | rfl | ⟨q, _, hxqH, rfl⟩)
            · exact Or.inr hxu
            · exact Or.inr hxw
            · rcases hxqH with hG | ⟨_, heq⟩
              · exact Or.inr hG
              · rcases Sym2.eq_iff.mp heq with ⟨_, r⟩ | ⟨l, _⟩
                · exact Or.inl (congrArg Subtype.val r)
                · exact absurd (congrArg Subtype.val l) hxy
        have hc := congrArg Finset.card hnb
        rw [Finset.card_insert_of_notMem (by rw [mem_neighborFinset]; exact hxy_adj),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]; exact ⟨hwu.ne.symm, fun q _ hq => q.2 (by simp [S, hq])⟩),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_image, not_exists, not_and]; exact fun q _ hq => q.2 (by simp [S, hq])),
          Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hc
        have := hΔ x; omega
      · by_cases hzy : z = yS
        · subst z
          have hnb : insert x (G.neighborFinset y) = insert u (insert w ((H.neighborFinset yS).image Subtype.val)) := by
            ext q; simp only [Finset.mem_insert, mem_neighborFinset, Finset.mem_image, Subtype.exists]
            constructor
            · rintro (hqx | hyq)
              · subst q; exact Or.inr (Or.inr ⟨x, hxS, Or.inr ⟨hxyS.symm, Sym2.eq_swap⟩, rfl⟩)
              · by_cases h1 : q = u; · exact Or.inl h1
                by_cases h2 : q = w; · exact Or.inr (Or.inl h2)
                have h3 : q ≠ v := fun h => by subst h; rcases hNv y hyq.symm with rfl | rfl; exact hy_out.1 rfl; exact hy_out.2.2 rfl
                exact Or.inr (Or.inr ⟨q, by simp [S, h1, h2, h3], Or.inl hyq, rfl⟩)
            · rintro (rfl | rfl | ⟨q, _, hyqH, rfl⟩)
              · exact Or.inr hyu
              · exact Or.inr hyw
              · rcases hyqH with hG | ⟨_, heq⟩
                · exact Or.inr hG
                · rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨_, r⟩
                  · exact absurd (congrArg Subtype.val l) hxy.symm
                  · exact Or.inl (congrArg Subtype.val r)
          have hc := congrArg Finset.card hnb
          rw [Finset.card_insert_of_notMem (by rw [mem_neighborFinset]; exact fun h => hxy_adj h.symm),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]; exact ⟨hwu.ne.symm, fun q _ hq => q.2 (by simp [S, hq])⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_image, not_exists, not_and]; exact fun q _ hq => q.2 (by simp [S, hq])),
            Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hc
          have := hΔ y; omega
        · have hsub : (H.neighborFinset z).image Subtype.val ⊆ G.neighborFinset z.1 := by
            intro q hq; rcases Finset.mem_image.mp hq with ⟨w', hw', rfl⟩
            rcases (mem_neighborFinset H z w').mp hw' with hG | ⟨_, heq⟩
            · exact (mem_neighborFinset G z.1 w'.1).mpr hG
            · rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
              · exact absurd l hzx
              · exact absurd l hzy
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree,
            card_neighborFinset_eq_degree] at hle
          exact hle.trans (hΔ z.1)
    obtain ⟨L', ⟨hpd', hu'⟩, hL'_exc, hL'_non⟩ := strongBP_of_ih_arb ih H (by omega) hHconn hHΔ
    have hL'_le : L'.length + 1 ≤ n / 2 := by
      by_cases he : Erdos583.C3BPComponentAssembly.IsBPException H
      · have hc := card_of_isBPException he
        have hlen := hL'_exc he
        rw [hS_card] at hc hlen; omega
      · have hlen := hL'_non he
        rw [hS_card] at hlen; omega
    have hother : ∀ {a b : S}, H.Adj a b → s(a, b) ≠ s(xS, yS) → G.Adj a.1 b.1 := by
      intro a b hab hne; rcases hab with hG | ⟨_, heq⟩; exact hG; exact absurd heq hne
    obtain ⟨P₁, hP1L, hP1_xy⟩ := (mem_edgeUnion_iff'' L' s(xS, yS)).mp (hu'.symm ▸ hxyH)
    have hdisj_L' := pairwiseEdgeDisj_forall hpd'
    let B : G.Walk x y := Walk.cons hxu (Walk.cons huv (Walk.cons hvw (Walk.cons hyw.symm Walk.nil)))
    have hB_path : B.IsPath := by
      rw [Walk.isPath_def]; simp [B, hx_out.1, hx_out.2.1, hx_out.2.2, hxy, huv.ne, hwu.ne.symm, hy_out.1.symm, hvw.ne, hy_out.2.1.symm, hy_out.2.2.symm]
    obtain ⟨R₁, hR1_e, _⟩ := subdivide_virtual_edge hxyS hother B hB_path
      (fun z hz hzS => by
        simp only [B, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd (by simp) hzS
        · exact absurd (by simp) hzS
        · exact absurd (by simp) hzS
        · exact Or.inr rfl)
      P₁ ((Walk.mem_edges_toSubgraph _).mp hP1_xy)
    let Q₂ : PathPiece G := ⟨x, y, Walk.cons hxw (Walk.cons hwu (Walk.cons hyu.symm Walk.nil)),
      by rw [Walk.isPath_def]; simp [hx_out.2.2, hx_out.1, hxy, hwu.ne, hy_out.2.2.symm, hy_out.1.symm], hxy⟩
    let E_blk : Set (Sym2 (Fin n)) := {s(u, v), s(v, w), s(w, u), s(x, u), s(x, w), s(y, u), s(y, w)}
    have hB_e : B.toSubgraph.edgeSet = {s(x, u), s(u, v), s(v, w), s(w, y)} := by
      ext e; simp only [B, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hQ2_e : Q₂.walk.toSubgraph.edgeSet = {s(x, w), s(w, u), s(u, y)} := by
      ext e; simp only [Q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hBQ2_disj : Disjoint B.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
      rw [hB_e, hQ2_e, Set.disjoint_left]; intro e h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
      simp [huv.ne.symm, hvw.ne, hwu.ne, hwu.ne.symm,
        hx_out.1, hx_out.1.symm, hx_out.2.1.symm, hx_out.2.2, hx_out.2.2.symm,
        hy_out.1, hy_out.1.symm, hy_out.2.1.symm, hy_out.2.2, hy_out.2.2.symm, hxy, hxy.symm] at h
    have hblk_eq : B.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet = E_blk := by
      rw [hB_e, hQ2_e]; ext e; simp only [E_blk, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;>
        solve | simp only [true_or, or_true] | (rw [Sym2.eq_swap]; simp only [true_or, or_true])
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        solve | simp only [true_or, or_true] | (rw [Sym2.eq_swap]; simp only [true_or, or_true])
    have hblk_disj : Disjoint ((Sym2.map Subtype.val) '' (H.edgeSet \ {s(xS, yS)})) E_blk := by
      rw [Set.disjoint_left]; rintro e ⟨e₀, _, rfl⟩ heB
      induction e₀ using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, E_blk, Set.mem_insert_iff, Set.mem_singleton_iff] at heB
      rcases heB with h | h | h | h | h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
      solve | (apply a.2; simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, l, true_or, or_true])
            | (apply b.2; simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, r, true_or, or_true])
    have hblk_cov : ((Sym2.map Subtype.val) '' (H.edgeSet \ {s(xS, yS)})) ∪ E_blk = G.edgeSet := by
      ext e; induction e using Sym2.ind with | _ p q =>
      simp only [Set.mem_union, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, E_blk, Set.mem_insert_iff]
      constructor
      · rintro (⟨e₀, ⟨he₀, hne⟩, heq⟩ | h | h | h | h | h | h | h)
        · induction e₀ using Sym2.ind with | _ a b => rw [← heq]; exact hother he₀ hne
        · rw [h]; exact huv
        · rw [h]; exact hvw
        · rw [h]; exact hwu
        · rw [h]; exact hxu
        · rw [h]; exact hxw
        · rw [h]; exact hyu
        · rw [h]; exact hyw
      · intro hpq; change G.Adj p q at hpq
        by_cases hp : p ∈ S
        · by_cases hq : q ∈ S
          · left; refine ⟨s(⟨p, hp⟩, ⟨q, hq⟩), ⟨Or.inl hpq, fun heq => ?_⟩, rfl⟩
            rcases Sym2.eq_iff.mp heq with ⟨l, r⟩ | ⟨l, r⟩
            · have hl : p = x := congrArg Subtype.val l; have hr : q = y := congrArg Subtype.val r
              rw [hl, hr] at hpq; exact hxy_adj hpq
            · have hl : p = y := congrArg Subtype.val l; have hr : q = x := congrArg Subtype.val r
              rw [hl, hr] at hpq; exact hxy_adj hpq.symm
          · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hq
            rcases hq with rfl | rfl | rfl
            · rcases hNu' p hpq.symm with rfl | rfl | rfl | rfl
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · right; simp
              · right; simp
            · rcases hNv p hpq.symm with rfl | rfl
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
            · rcases hNw' p hpq.symm with rfl | rfl | rfl | rfl
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · right; simp
              · right; simp
        · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hp
          rcases hp with rfl | rfl | rfl
          · rcases hNu' q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
          · rcases hNv q hpq with rfl | rfl <;> (right; simp)
          · rcases hNw' q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
    have hQ_allG : ∀ Q ∈ L', Q ≠ P₁ → ∀ e ∈ Q.walk.edges, e.map Subtype.val ∈ G.edgeSet := by
      intro Q hQL hQP1 e he
      induction e using Sym2.ind with | _ a b =>
      have hne : s(a, b) ≠ s(xS, yS) := fun h =>
        Set.disjoint_left.mp (hdisj_L' Q hQL P₁ hP1L hQP1) ((Walk.mem_edges_toSubgraph _).mpr he) (h ▸ hP1_xy)
      simpa only [Sym2.map_mk, SimpleGraph.mem_edgeSet] using hother (Walk.adj_of_mem_edges Q.walk he) hne
    let g : PathPiece H → PathPiece G := fun Q =>
      if h : Q = P₁ then R₁
      else if hL : Q ∈ L' then liftPathToG Q (hQ_allG Q hL h)
      else R₁
    have hg_P1 : g P₁ = R₁ := by simp [g]
    have hg_other : ∀ Q (hQL : Q ∈ L') (hne : Q ≠ P₁),
        (g Q).walk.toSubgraph.edgeSet = (Sym2.map Subtype.val) '' Q.walk.toSubgraph.edgeSet := by
      intro Q hQL hne; dsimp only [g]; rw [dif_neg hne, dif_pos hQL, liftPathToG_edgeSet]
    have hR1_e' : R₁.walk.toSubgraph.edgeSet =
        ((Sym2.map Subtype.val) '' (P₁.walk.toSubgraph.edgeSet \ {s(xS, yS)})) ∪ B.toSubgraph.edgeSet := by
      rw [hR1_e, Set.image_sdiff hmap_inj, Set.image_singleton, Sym2.map_mk]
    have hB_sub : B.toSubgraph.edgeSet ⊆ E_blk := fun e he => hblk_eq ▸ Or.inl he
    have hQ2_sub : Q₂.walk.toSubgraph.edgeSet ⊆ E_blk := fun e he => hblk_eq ▸ Or.inr he
    have hpd_map : PairwiseEdgeDisj (L'.map g) := by
      rw [PairwiseEdgeDisj, List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {A B'} hAL hBL hAB => ?_) hpd'
      have hAB_ne : A ≠ B' := by
        intro h; subst h; rcases A with ⟨a1, a2, wa, _, hnea⟩; dsimp only at hAB
        cases wa with
        | nil => exact hnea rfl
        | @cons _ z _ haz w' =>
          have hm : s(a1, z) ∈ (Walk.cons haz w').toSubgraph.edgeSet := by simp
          exact Set.disjoint_left.mp hAB hm hm
      by_cases hA1 : A = P₁
      · subst A; rw [hg_P1, hR1_e', hg_other B' hBL hAB_ne.symm, Set.disjoint_union_left]
        refine ⟨Set.disjoint_image_of_injective hmap_inj (Disjoint.mono_left Set.sdiff_subset hAB), ?_⟩
        refine (Disjoint.mono ?_ hB_sub hblk_disj).symm
        exact Set.image_mono (fun e he => ⟨B'.walk.toSubgraph.edgeSet_subset he, fun h =>
          Set.disjoint_left.mp hAB (h ▸ hP1_xy) he⟩)
      · by_cases hB1 : B' = P₁
        · subst B'; rw [hg_P1, hR1_e', hg_other A hAL hA1, Set.disjoint_union_right]
          refine ⟨Set.disjoint_image_of_injective hmap_inj (Disjoint.mono_right Set.sdiff_subset hAB), ?_⟩
          refine Disjoint.mono ?_ hB_sub hblk_disj
          exact Set.image_mono (fun e he => ⟨A.walk.toSubgraph.edgeSet_subset he, fun h =>
            Set.disjoint_left.mp hAB he (h ▸ hP1_xy)⟩)
        · rw [hg_other A hAL hA1, hg_other B' hBL hB1]
          exact Set.disjoint_image_of_injective hmap_inj hAB
    have hQ2_disj : ∀ Q ∈ L'.map g, Disjoint Q₂.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
      intro Q hQ; rcases List.mem_map.mp hQ with ⟨Q', hQ'L, rfl⟩
      by_cases h1 : Q' = P₁
      · subst Q'; rw [hg_P1, hR1_e', Set.disjoint_union_right]
        exact ⟨(Disjoint.mono (Set.image_mono (Set.sdiff_subset_sdiff_left P₁.walk.toSubgraph.edgeSet_subset)) hQ2_sub hblk_disj).symm, hBQ2_disj.symm⟩
      · rw [hg_other Q' hQ'L h1]
        refine (Disjoint.mono ?_ hQ2_sub hblk_disj).symm
        exact Set.image_mono (fun e he => ⟨Q'.walk.toSubgraph.edgeSet_subset he, fun h =>
          Set.disjoint_left.mp (hdisj_L' Q' hQ'L P₁ hP1L h1) he (h ▸ hP1_xy)⟩)
    have hpd_all : PairwiseEdgeDisj (Q₂ :: L'.map g) := by
      rw [PairwiseEdgeDisj, List.pairwise_cons]; exact ⟨hQ2_disj, hpd_map⟩
    have hu_all : edgeUnion (Q₂ :: L'.map g) = G.edgeSet := by
      rw [← hblk_cov, ← hblk_eq]; ext e
      simp only [mem_edgeUnion_iff'', List.mem_cons, List.mem_map, Set.mem_union]
      constructor
      · rintro ⟨R, rfl | ⟨Q', hQ'L, rfl⟩, heR⟩
        · exact Or.inr (Or.inr heR)
        · by_cases h1 : Q' = P₁
          · subst Q'; rw [hg_P1, hR1_e'] at heR
            rcases heR with ⟨e₀, ⟨he₀, hne⟩, rfl⟩ | hB
            · exact Or.inl ⟨e₀, ⟨P₁.walk.toSubgraph.edgeSet_subset he₀, hne⟩, rfl⟩
            · exact Or.inr (Or.inl hB)
          · rw [hg_other Q' hQ'L h1] at heR
            rcases heR with ⟨e₀, he₀, rfl⟩
            exact Or.inl ⟨e₀, ⟨Q'.walk.toSubgraph.edgeSet_subset he₀, fun h =>
              Set.disjoint_left.mp (hdisj_L' Q' hQ'L P₁ hP1L h1) he₀ (h ▸ hP1_xy)⟩, rfl⟩
      · rintro (⟨e₀, ⟨he₀H, hne⟩, rfl⟩ | hB | hQ2)
        · obtain ⟨Q', hQ'L, heQ'⟩ := (mem_edgeUnion_iff'' L' e₀).mp (hu'.symm ▸ he₀H)
          by_cases h1 : Q' = P₁
          · subst Q'; exact ⟨g P₁, Or.inr ⟨P₁, hP1L, rfl⟩, by rw [hg_P1, hR1_e']; exact Or.inl ⟨e₀, ⟨heQ', hne⟩, rfl⟩⟩
          · exact ⟨g Q', Or.inr ⟨Q', hQ'L, rfl⟩, by rw [hg_other Q' hQ'L h1]; exact ⟨e₀, heQ', rfl⟩⟩
        · exact ⟨g P₁, Or.inr ⟨P₁, hP1L, rfl⟩, by rw [hg_P1, hR1_e']; exact Or.inr hB⟩
        · exact ⟨Q₂, Or.inl rfl, hQ2⟩
    refine strongBP_of_le_half ⟨hpd_all, hu_all⟩ ?_
    simp only [List.length_cons, List.length_map, Fintype.card_fin]; omega

/-! ## Section 4B: `c5_deg2_step` and `c5_444_is_block` -/

/-- Helper: given `G.degree u = 4` and adjacent triangle `u - v - w`, extract `b₁ ≠ b₂` outside `{u, v, w}`
with `G.neighborFinset u = {v, w, b₁, b₂}`. -/
private lemma deg4_triangle_ext_nbrs {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) (hu4 : G.degree u = 4) :
    ∃ b₁ b₂ : V, b₁ ≠ b₂ ∧
      (b₁ ≠ u ∧ b₁ ≠ v ∧ b₁ ≠ w) ∧ (b₂ ≠ u ∧ b₂ ≠ v ∧ b₂ ≠ w) ∧
      G.neighborFinset u = {v, w, b₁, b₂} := by
  have hsub : ({v, w} : Finset V) ⊆ G.neighborFinset u := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]; rcases hz with rfl | rfl; exact huv; exact hwu.symm
  have hcard : (G.neighborFinset u \ {v, w}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hu4, Finset.card_pair hvw.ne]
  obtain ⟨b₁, b₂, hb12, heq⟩ := Finset.card_eq_two.mp hcard
  have hb1m : b₁ ∈ G.neighborFinset u \ {v, w} := by rw [heq]; simp
  have hb2m : b₂ ∈ G.neighborFinset u \ {v, w} := by rw [heq]; simp
  simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hb1m hb2m
  refine ⟨b₁, b₂, hb12, ⟨hb1m.1.ne.symm, hb1m.2.1, hb1m.2.2⟩, ⟨hb2m.1.ne.symm, hb2m.2.1, hb2m.2.2⟩, ?_⟩
  ext z
  have hu := Finset.sdiff_union_of_subset hsub
  rw [heq] at hu
  rw [← hu]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- **All `C5` Deg-2 Cases (`c5_deg2_step`):**
Handles ANY triangle `(u, v, w)` with `deg u = 4`, `deg v = 2`, `deg w ∈ {2, 4}` when `6 ≤ n` and `¬ HasC3 G`! -/
private lemma c5_deg2_step {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ z : Fin n, G.degree z ≤ 5) (h6 : 6 ≤ n)
    (hC3 : ¬ HasC3 G)
    {u v w : Fin n} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hu4 : G.degree u = 4) (hv2 : G.degree v = 2) (hw24 : G.degree w = 2 ∨ G.degree w = 4)
    (ih : ∀ (m : ℕ), m < n → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → (∀ z : Fin m, H.degree z ≤ 5) → StrongBP H) :
    StrongBP G := by
  classical
  rcases hw24 with hw2 | hw4
  · -- **`C5a` (`deg u = 4, deg v = 2, deg w = 2`)!**
    obtain ⟨hHconn, hScard, hHdeg, hHexc, hHlift⟩ := bp_C5a_lift G hconn huv hvw hwu hu4 hv2 hw2
    let S : Set (Fin n) := ({v, w}ᶜ : Set (Fin n))
    let H : SimpleGraph S := G.induce S
    by_cases he : Erdos583.C2BPExceptionsAndC5.IsBPException H
    · obtain ⟨L, hL, hlen⟩ := hHexc he
      exact strongBP_of_le_half hL hlen
    · have hHΔ : ∀ z : S, H.degree z ≤ 5 := fun z => (hHdeg.2 z).trans (hΔ z.1)
      obtain ⟨L', hL', _, hL'_non⟩ := strongBP_of_ih_arb ih H (by rw [hScard, Fintype.card_fin]; omega) hHconn hHΔ
      have hn3 : ¬ Erdos583.C3BPComponentAssembly.IsBPException H := fun h => he ((isBPException_c3_iff_c2 H).mp h)
      have hlen' := hL'_non hn3
      obtain ⟨L, hL, hlen⟩ := hHlift L' hL'
      refine strongBP_of_le_half hL ?_
      rw [hScard, Fintype.card_fin] at hlen'
      rw [hlen, Fintype.card_fin]; omega
  · -- **`C5b` / Twin-`C5b` (`deg u = 4, deg v = 2, deg w = 4`)!**
    obtain ⟨b₁, b₂, hb12, hb1_out, hb2_out, hNu⟩ := deg4_triangle_ext_nbrs huv hvw hwu hu4
    obtain ⟨c₁, c₂, hc12, hc1_out, hc2_out, hNw⟩ := deg4_triangle_ext_nbrs hwu huv hvw hw4
    -- Rewrite `hNw` into `{u, v, c₁, c₂}` and orient `hc1_out`/`hc2_out` as `(≠ u, ≠ v, ≠ w)`:
    have hc1_o : c₁ ≠ u ∧ c₁ ≠ v ∧ c₁ ≠ w := ⟨hc1_out.2.1, hc1_out.2.2, hc1_out.1⟩
    have hc2_o : c₂ ≠ u ∧ c₂ ≠ v ∧ c₂ ≠ w := ⟨hc2_out.2.1, hc2_out.2.2, hc2_out.1⟩
    -- Check overlap between `{b₁, b₂}` and `{c₁, c₂}`!
    by_cases h11 : b₁ = c₁
    · subst c₁
      by_cases h22 : b₂ = c₂
      · subst c₂
        exact bp_C5b_twin_lift G hconn hΔ h6 huv hvw hwu hv2 hNu hNw hb12 hb1_out hb2_out ih
      · exfalso; apply hC3
        refine ⟨u, w, v, b₁, b₂, c₂, hwu.symm, hu4, hw4, hb1_out.2.1.symm, h22, ?_, hNw⟩
        rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    · by_cases h12 : b₁ = c₂
      · subst c₂
        by_cases h21 : b₂ = c₁
        · subst c₁
          have hNw' : G.neighborFinset w = {u, v, b₁, b₂} := by
            rw [hNw]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
          exact bp_C5b_twin_lift G hconn hΔ h6 huv hvw hwu hv2 hNu hNw' hb12 hb1_out hb2_out ih
        · exfalso; apply hC3
          refine ⟨u, w, v, b₁, b₂, c₁, hwu.symm, hu4, hw4, hb1_out.2.1.symm, h21, ?_, ?_⟩
          · rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
          · rw [hNw]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
      · by_cases h21 : b₂ = c₁
        · subst c₁
          exfalso; apply hC3
          refine ⟨u, w, v, b₂, b₁, c₂, hwu.symm, hu4, hw4, hb2_out.2.1.symm, h12, ?_, hNw⟩
          rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
        · by_cases h22 : b₂ = c₂
          · subst c₂
            exfalso; apply hC3
            refine ⟨u, w, v, b₂, b₁, c₁, hwu.symm, hu4, hw4, hb2_out.2.1.symm, h11, ?_, ?_⟩
            · rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
            · rw [hNw]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
          · -- Disjoint `{b₁, b₂} ∩ {c₁, c₂} = ∅` → exact `bp_C5b_lift`!
            obtain ⟨hHconn, hScard, hHdeg, hHexc, hHlift⟩ :=
              bp_C5b_lift G hconn huv hvw hwu hv2 hNu hNw hb12 hc12 h11 h12 h21 h22 hb1_out hb2_out hc1_o hc2_o
            let S : Set (Fin n) := ({u, w}ᶜ : Set (Fin n))
            let H : SimpleGraph S := bpC5bGraph G u v w
            by_cases he : Erdos583.C2BPExceptionsAndC5.IsBPException H
            · obtain ⟨L, hL, hlen⟩ := hHexc he
              exact strongBP_of_le_half hL hlen
            · have hHΔ : ∀ z : S, H.degree z ≤ 5 := fun z => by
                by_cases hzv : z.1 = v
                · have hz_eq : z = ⟨v, by simp [S, huv.ne.symm, hvw.ne]⟩ := Subtype.ext hzv
                  rw [hz_eq, hHdeg.1]; omega
                · rw [hHdeg.2 z hzv]; exact hΔ z.1
              obtain ⟨L', hL', _, hL'_non⟩ := strongBP_of_ih_arb ih H (by rw [hScard, Fintype.card_fin]; omega) hHconn hHΔ
              have hn3 : ¬ Erdos583.C3BPComponentAssembly.IsBPException H := fun h => he ((isBPException_c3_iff_c2 H).mp h)
              have hlen' := hL'_non hn3
              obtain ⟨L, hL, hlen⟩ := hHlift L' hL'
              refine strongBP_of_le_half hL ?_
              rw [hScard, Fintype.card_fin] at hlen'
              rw [Fintype.card_fin]; omega

/-- **Key Structural Lemma (`c5_444_is_block`):**
If `(u, v, w)` is a triangle with `deg u = deg v = deg w = 4` and `¬ HasC3 G`, `¬ HasC4 G`,
then `u, v, w` share the EXACT SAME two external neighbors `x ≠ y` (`{u, v, w, x, y}` is a
`K₅ - e` or `K₅` block)! -/
private lemma c5_444_is_block {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hC3 : ¬ HasC3 G) (hC4 : ¬ HasC4 G)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hu4 : G.degree u = 4) (hv4 : G.degree v = 4) (hw4 : G.degree w = 4) :
    ∃ x y : V, x ≠ y ∧
      (x ≠ u ∧ x ≠ v ∧ x ≠ w) ∧ (y ≠ u ∧ y ≠ v ∧ y ≠ w) ∧
      G.neighborFinset u = {v, w, x, y} ∧
      G.neighborFinset v = {u, w, x, y} ∧
      G.neighborFinset w = {u, v, x, y} := by
  -- Helper: any two adjacent vertices `p, q` in the `(4,4,4)` triangle `(p, q, r)` MUST have the same 2 outside neighbors!
  have hpair : ∀ {p q r : V}, G.Adj p q → G.Adj q r → G.Adj r p →
      G.degree p = 4 → G.degree q = 4 → G.degree r = 4 →
      ∃ x y : V, x ≠ y ∧ (x ≠ p ∧ x ≠ q ∧ x ≠ r) ∧ (y ≠ p ∧ y ≠ q ∧ y ≠ r) ∧
        G.neighborFinset p = {q, r, x, y} ∧ G.neighborFinset q = {p, r, x, y} := by
    intro p q r hpq hqr hrp hp4 hq4 hr4
    obtain ⟨a₁, a₂, ha12, ha1o, ha2o, hNp⟩ := deg4_triangle_ext_nbrs hpq hqr hrp hp4
    obtain ⟨b₁, b₂, hb12, hb1o, hb2o, hNq0⟩ := deg4_triangle_ext_nbrs hqr hrp hpq hq4
    have hNq : G.neighborFinset q = {p, r, b₁, b₂} := by rw [hNq0]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hb1_o : b₁ ≠ p ∧ b₁ ≠ q ∧ b₁ ≠ r := ⟨hb1o.2.2, hb1o.1, hb1o.2.1⟩
    have hb2_o : b₂ ≠ p ∧ b₂ ≠ q ∧ b₂ ≠ r := ⟨hb2o.2.2, hb2o.1, hb2o.2.1⟩
    -- Check overlap between `{a₁, a₂}` and `{b₁, b₂}`:
    by_cases h11 : a₁ = b₁
    · subst b₁
      by_cases h22 : a₂ = b₂
      · subst b₂; exact ⟨a₁, a₂, ha12, ha1o, ha2o, hNp, hNq⟩
      · exfalso; apply hC3
        exact ⟨p, q, r, a₁, a₂, b₂, hpq, hp4, hq4, ha1o.2.2.symm, h22, hNp, hNq⟩
    · by_cases h12 : a₁ = b₂
      · subst b₂
        by_cases h21 : a₂ = b₁
        · subst b₁
          exact ⟨a₁, a₂, ha12, ha1o, ha2o, hNp, by
            rw [hNq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩⟩
        · exfalso; apply hC3
          refine ⟨p, q, r, a₁, a₂, b₁, hpq, hp4, hq4, ha1o.2.2.symm, h21, hNp, ?_⟩
          rw [hNq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
      · by_cases h21 : a₂ = b₁
        · subst b₁
          exfalso; apply hC3
          refine ⟨p, q, r, a₂, a₁, b₂, hpq, hp4, hq4, ha2o.2.2.symm, h12, ?_, hNq⟩
          rw [hNp]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
        · by_cases h22 : a₂ = b₂
          · subst b₂
            exfalso; apply hC3
            refine ⟨p, q, r, a₂, a₁, b₁, hpq, hp4, hq4, ha2o.2.2.symm, h11, ?_, ?_⟩
            · rw [hNp]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
            · rw [hNq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
          · -- Disjoint `{a₁, a₂} ∩ {b₁, b₂} = ∅` → derive `HasC4 G` contradiction!
            exfalso
            -- Helper: if `¬G.Adj r a_i` and `¬G.Adj r b_j`, `HasC4` fires on `(p, q)`!
            have hc4_pq : ∀ {ai ao bj bo : V},
                G.neighborFinset p = {q, r, ai, ao} → G.neighborFinset q = {p, r, bj, bo} →
                ¬G.Adj r ai → ¬G.Adj r bj → ao ≠ bo → ai ≠ bj → False := by
              intro ai ao bj bo h1 h2 hna hnb hne_o hne_i
              exact hC4 ⟨p, q, r, ai, ao, r, bj, bo, hpq, hp4, hq4, h1, h2, hna, hnb, hne_o,
                fun h => by
                  rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
                  · exact hne_i h'
                  · -- `r = bj`, impossible since `bj ∈ N(q) \ {p, r}`... wait pass `r ≠ bj`? Use `ai ≠ bj` via `h1`/`h2`:
                    have hq_card : ({p, r, bj, bo} : Finset V).card = 4 := by
                      rw [← h2, card_neighborFinset_eq_degree, hq4]
                    have hr_ne_bj : r ≠ bj := by
                      intro heq; subst heq
                      have : ({p, r, r, bo} : Finset V) = {p, r, bo} := by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
                      rw [this] at hq_card
                      have h3 : ({p, r, bo} : Finset V).card ≤ 3 :=
                        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
                      omega
                    exact hr_ne_bj h'⟩
            -- Can `r` be adjacent to BOTH `a₁, a₂` AND at least one of `b₁, b₂`? No, `deg r = 4` and `p, q ∈ N(r)`!
            have hNr_sub : ∀ c₁ c₂ c₃ : V, c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
                c₁ ≠ p → c₁ ≠ q → c₂ ≠ p → c₂ ≠ q → c₃ ≠ p → c₃ ≠ q →
                G.Adj r c₁ → G.Adj r c₂ → G.Adj r c₃ → False := by
              intro c1 c2 c3 h12' h13' h23' h1p h1q h2p h2q h3p h3q ha1 ha2 ha3
              have hsub : ({p, q, c1, c2, c3} : Finset V) ⊆ G.neighborFinset r := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl | rfl
                exact hrp; exact hqr.symm; exact ha1; exact ha2; exact ha3
              have h5 : ({p, q, c1, c2, c3} : Finset V).card = 5 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_insert_of_notMem, Finset.card_pair h23']
                · simp [h12', h13']
                · simp [h1q.symm, h2q.symm, h3q.symm]
                · simp [hpq.ne, h1p.symm, h2p.symm, h3p.symm]
              have hle := Finset.card_le_card hsub
              rw [h5, card_neighborFinset_eq_degree, hr4] at hle; omega
            by_cases hra1 : G.Adj r a₁
            · by_cases hra2 : G.Adj r a₂
              · -- `N(r) = {p, q, a₁, a₂}`! So `r` is NOT adj to `b₁`, and `q` is NOT adj to `a₁` or `a₂`!
                have hNr : G.neighborFinset r = {p, q, a₁, a₂} := by
                  symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
                  · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl
                    exact hrp; exact hqr.symm; exact hra1; exact hra2
                  · rw [card_neighborFinset_eq_degree, hr4, Finset.card_insert_of_notMem,
                      Finset.card_insert_of_notMem, Finset.card_pair ha12]
                    · simp [ha1o.2.1.symm, ha2o.2.1.symm]
                    · simp [hpq.ne, ha1o.1.symm, ha2o.1.symm]
                have hnqa1 : ¬G.Adj q a₁ := fun h => by
                  have hm : a₁ ∈ ({p, r, b₁, b₂} : Finset V) := hNq ▸ (mem_neighborFinset G q a₁).mpr h
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h' | h' | h' | h'
                  · exact ha1o.1 h'
                  · exact ha1o.2.2 h'
                  · exact h11 h'
                  · exact h12 h'
                have hnqa2 : ¬G.Adj q a₂ := fun h => by
                  have hm : a₂ ∈ ({p, r, b₁, b₂} : Finset V) := hNq ▸ (mem_neighborFinset G q a₂).mpr h
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h' | h' | h' | h'
                  · exact ha2o.1 h'
                  · exact ha2o.2.2 h'
                  · exact h21 h'
                  · exact h22 h'
                -- `HasC4 G` fires on `(p, r)` with `(t₁, t₂, t₃) = (q, a₁, a₂)` and `(w₁, w₂, w₃) = (q, a₂, a₁)`!
                exact hC4 ⟨p, r, q, a₁, a₂, q, a₂, a₁, hrp.symm, hp4, hr4,
                  by rw [hNp]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩,
                  by rw [hNr]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩,
                  hnqa1, hnqa2, ha12.symm, fun h => by
                    rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
                    · exact ha12 h'
                    · exact ha2o.2.1.symm h'⟩
              · -- `¬G.Adj r a₂`! Check `b₁, b₂`:
                by_cases hrb1 : G.Adj r b₁
                · by_cases hrb2 : G.Adj r b₂
                  · exact hNr_sub a₁ b₁ b₂ h11 h12 hb12 ha1o.1 ha1o.2.1 hb1_o.1 hb1_o.2.1 hb2_o.1 hb2_o.2.1 hra1 hrb1 hrb2
                  · exact hc4_pq
                      (by rw [hNp]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
                      (by rw [hNq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
                      hra2 hrb2 h11 h22
                · exact hc4_pq
                    (by rw [hNp]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
                    hNq hra2 hrb1 h12 h21
            · -- `¬G.Adj r a₁`! Check `b₁, b₂`:
              by_cases hrb1 : G.Adj r b₁
              · by_cases hrb2 : G.Adj r b₂
                · -- `N(r) = {p, q, b₁, b₂}`! `HasC4 G` fires on `(q, r)` with `(p, b₁, b₂)` and `(p, b₂, b₁)`!
                  have hNr : G.neighborFinset r = {p, q, b₁, b₂} := by
                    symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
                    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                      rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl
                      exact hrp; exact hqr.symm; exact hrb1; exact hrb2
                    · rw [card_neighborFinset_eq_degree, hr4, Finset.card_insert_of_notMem,
                        Finset.card_insert_of_notMem, Finset.card_pair hb12]
                      · simp [hb1_o.2.1.symm, hb2_o.2.1.symm]
                      · simp [hpq.ne, hb1_o.1.symm, hb2_o.1.symm]
                  have hnpb1 : ¬G.Adj p b₁ := fun h => by
                    have hm : b₁ ∈ ({q, r, a₁, a₂} : Finset V) := hNp ▸ (mem_neighborFinset G p b₁).mpr h
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with h' | h' | h' | h'
                    · exact hb1_o.2.1 h'
                    · exact hb1_o.2.2 h'
                    · exact h11 h'.symm
                    · exact h21 h'.symm
                  have hnpb2 : ¬G.Adj p b₂ := fun h => by
                    have hm : b₂ ∈ ({q, r, a₁, a₂} : Finset V) := hNp ▸ (mem_neighborFinset G p b₂).mpr h
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with h' | h' | h' | h'
                    · exact hb2_o.2.1 h'
                    · exact hb2_o.2.2 h'
                    · exact h12 h'.symm
                    · exact h22 h'.symm
                  exact hC4 ⟨q, r, p, b₁, b₂, p, b₂, b₁, hqr, hq4, hr4,
                    by rw [hNq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩,
                    by rw [hNr]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩,
                    hnpb1, hnpb2, hb12.symm, fun h => by
                      rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
                      · exact hb12 h'
                      · exact hb2_o.1.symm h'⟩
                · exact hc4_pq hNp (by rw [hNq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩) hra1 hrb2 h21 h12
              · exact hc4_pq hNp hNq hra1 hrb1 h22 h11
  -- Apply `hpair` to `(u, v, w)` AND to `(u, w, v)`!
  obtain ⟨x, y, hxy, hxo, hyo, hNu, hNv⟩ := hpair huv hvw hwu hu4 hv4 hw4
  obtain ⟨x', y', _, hx'o, hy'o, hNu', hNw'⟩ := hpair hwu.symm hvw.symm huv.symm hu4 hw4 hv4
  have hxy_eq : ({x', y'} : Finset V) = {x, y} := by
    have heq : ({v, w, x, y} : Finset V) = {w, v, x', y'} := hNu.symm.trans hNu'
    ext z
    have hzm := congrArg (fun s => z ∈ s) heq
    simp only [Finset.mem_insert, Finset.mem_singleton, eq_iff_iff] at hzm ⊢
    constructor
    · intro hz
      have h1 : z = v ∨ z = w ∨ z = x ∨ z = y := hzm.mpr (Or.inr (Or.inr hz))
      rcases h1 with hzv | hzw | h | h
      · subst z; rcases hz with h' | h'; exact absurd h'.symm hx'o.2.2; exact absurd h'.symm hy'o.2.2
      · subst z; rcases hz with h' | h'; exact absurd h'.symm hx'o.2.1; exact absurd h'.symm hy'o.2.1
      · exact Or.inl h
      · exact Or.inr h
    · intro hz
      have h1 : z = w ∨ z = v ∨ z = x' ∨ z = y' := hzm.mp (Or.inr (Or.inr hz))
      rcases h1 with hzw | hzv | h | h
      · subst z; rcases hz with h' | h'; exact absurd h'.symm hxo.2.2; exact absurd h'.symm hyo.2.2
      · subst z; rcases hz with h' | h'; exact absurd h'.symm hxo.2.1; exact absurd h'.symm hyo.2.1
      · exact Or.inl h
      · exact Or.inr h
  refine ⟨x, y, hxy, hxo, hyo, hNu, hNv, ?_⟩
  rw [hNw']; ext z
  have hzm := congrArg (fun s => z ∈ s) hxy_eq
  simp only [Finset.mem_insert, Finset.mem_singleton, eq_iff_iff] at hzm ⊢
  tauto

/-! ## Section 4C: `C5c` Double-`K₅ - e` Bridge Merger & Complete `c5_444_step` -/

/-- Helper: given a `K₅ - e` graph `G` with an odd-degree vertex `x`, `G` decomposes into 3 paths
`[A₁, A₂, A₃]` with `A₁.fst = x` AND `A₂.fst = x`! -/
private lemma k5me_three_ends_at_odd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hK5me : Erdos583.C2BPExceptionsAndC5.IsK5MinusE G)
    {x : V} (hodd : Odd (G.degree x)) :
    ∃ A₁ A₂ A₃ : PathPiece G,
      IsPathListDecomp G [A₁, A₂, A₃] ∧ A₁.fst = x ∧ A₂.fst = x := by
  obtain ⟨hcard5, x₀, y₀, hxy₀, hadj⟩ := hK5me
  -- `x` MUST be `x₀` or `y₀` (all other vertices have degree 4, which is even!)
  have hx_eq : x = x₀ ∨ x = y₀ := by
    by_contra hne; push Not at hne
    have hnb : G.neighborFinset x = Finset.univ.erase x := by
      ext z; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true, hadj]
      refine ⟨fun h => h.1.symm, fun h => ⟨h.symm, fun heq => ?_⟩⟩
      rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
      · exact hne.1 l
      · exact hne.2 l
    have hd4 : G.degree x = 4 := by
      rw [← card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard5]
    rw [hd4] at hodd; rcases hodd with ⟨k, hk⟩; omega
  have hrun : ∀ {y : V}, x ≠ y → (∀ p q : V, G.Adj p q ↔ p ≠ q ∧ s(p, q) ≠ s(x, y)) →
      ∃ A₁ A₂ A₃ : PathPiece G, IsPathListDecomp G [A₁, A₂, A₃] ∧ A₁.fst = x ∧ A₂.fst = x := by
    intro y hxy hadj'
    obtain ⟨u, v, w, huv, huw, hvw, hux, huy, hvx, hvy, hwx, hwy, hall⟩ :=
      exists_five_verts_from_two' hcard5 hxy
    obtain ⟨A₁, A₂, A₃, hdec, h1, _, h2, _⟩ :=
      k5_minus_e_three_ends G hxy huv huw hvw hux huy hvx hvy hwx hwy hall hadj'
    exact ⟨A₁, A₂, A₃, hdec, h1, h2⟩
  rcases hx_eq with rfl | rfl
  · exact hrun hxy₀ hadj
  · exact hrun hxy₀.symm (fun p q => by rw [hadj, Sym2.eq_swap (a := x₀) (b := x)])

/-- Helper: if `H' = H.deleteEdges {s(x', y')}` splits into two disjoint `K₅ - e` components `C₁` (containing `x'`
with odd `C₁`-degree) and `C₂` (containing `y'` with odd `C₂`-degree), then `H` itself decomposes into **5 paths**
with one path ending at `x'`! -/
private lemma double_k5me_bridge_decomp_H {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    {x' y' : W} (hxy' : H.Adj x' y')
    (hreach_all : ∀ z : W, (H.deleteEdges {s(x', y')}).Reachable x' z ∨ (H.deleteEdges {s(x', y')}).Reachable y' z)
    (hnot_reach : ¬ (H.deleteEdges {s(x', y')}).Reachable x' y')
    (hC1_k5me : Erdos583.C2BPExceptionsAndC5.IsK5MinusE
      ((H.deleteEdges {s(x', y')}).induce {z : W | (H.deleteEdges {s(x', y')}).Reachable x' z}))
    (hC2_k5me : Erdos583.C2BPExceptionsAndC5.IsK5MinusE
      ((H.deleteEdges {s(x', y')}).induce {z : W | (H.deleteEdges {s(x', y')}).Reachable y' z}))
    (hodd1 : Odd (((H.deleteEdges {s(x', y')}).induce {z : W | (H.deleteEdges {s(x', y')}).Reachable x' z}).degree
      ⟨x', SimpleGraph.Reachable.refl _⟩))
    (hodd2 : Odd (((H.deleteEdges {s(x', y')}).induce {z : W | (H.deleteEdges {s(x', y')}).Reachable y' z}).degree
      ⟨y', SimpleGraph.Reachable.refl _⟩)) :
    ∃ L' : List (PathPiece H), IsPathListDecomp H L' ∧ L'.length = 5 ∧
      (∃ P' ∈ L', x' = P'.fst ∨ x' = P'.snd) := by
  classical
  let H' : SimpleGraph W := H.deleteEdges {s(x', y')}
  let S₁ : Set W := {z : W | H'.Reachable x' z}
  let S₂ : Set W := {z : W | H'.Reachable y' z}
  let C₁ : SimpleGraph S₁ := H'.induce S₁
  let C₂ : SimpleGraph S₂ := H'.induce S₂
  have hS12_disj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    exact hnot_reach (hz1.trans hz2.symm)
  obtain ⟨A₁, A₂, A₃, ⟨hpdA, huA⟩, hA1_fst, hA2_fst⟩ := k5me_three_ends_at_odd C₁ hC1_k5me hodd1
  obtain ⟨B₁, B₂, B₃, ⟨hpdB, huB⟩, hB1_fst, _⟩ := k5me_three_ends_at_odd C₂ hC2_k5me hodd2
  have hC1_in_H : ∀ {a b : S₁}, C₁.Adj a b → H.Adj a.1 b.1 := fun h => (SimpleGraph.deleteEdges_adj.mp h).1
  have hC2_in_H : ∀ {a b : S₂}, C₂.Adj a b → H.Adj a.1 b.1 := fun h => (SimpleGraph.deleteEdges_adj.mp h).1
  let lift1 : PathPiece C₁ → PathPiece H := fun Q =>
    liftPathToG Q (fun e he => by
      induction e using Sym2.ind with | _ a b =>
      simpa only [Sym2.map_mk, SimpleGraph.mem_edgeSet] using hC1_in_H (Walk.adj_of_mem_edges Q.walk he))
  let lift2 : PathPiece C₂ → PathPiece H := fun Q =>
    liftPathToG Q (fun e he => by
      induction e using Sym2.ind with | _ a b =>
      simpa only [Sym2.map_mk, SimpleGraph.mem_edgeSet] using hC2_in_H (Walk.adj_of_mem_edges Q.walk he))
  let A1H := lift1 A₁; let A2H := lift1 A₂; let A3H := lift1 A₃
  let B1H := lift2 B₁; let B2H := lift2 B₂; let B3H := lift2 B₃
  -- Merge `A1H` (starts at `x'`, inside `S₁`) + `s(x', y')` + `B1H` (starts at `y'`, inside `S₂`) into ONE path `M₁`!
  let E_xy : PathPiece H := ⟨x', y', Walk.cons hxy' Walk.nil, by rw [Walk.isPath_def]; simp [hxy'.ne], hxy'.ne⟩
  have hA1_S1 : ∀ z ∈ A1H.walk.support, z ∈ S₁ := fun z hz => by
    rw [liftPathToG_support, List.mem_map] at hz; rcases hz with ⟨q, _, rfl⟩; exact q.2
  have hB1_S2 : ∀ z ∈ B1H.walk.support, z ∈ S₂ := fun z hz => by
    rw [liftPathToG_support, List.mem_map] at hz; rcases hz with ⟨q, _, rfl⟩; exact q.2
  obtain ⟨M0, hM0_e, _, hM0_snd, hM0_supp⟩ := merge_fst A1H E_xy (congrArg Subtype.val hA1_fst) rfl (fun z hz1 hz2 => by
    simp only [E_xy, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
    rcases hz2 with h | h
    · exact h
    · subst z; exact absurd (SimpleGraph.Reachable.refl y') (Set.disjoint_left.mp hS12_disj (hA1_S1 y' hz1)))
  obtain ⟨M0r, hM0r_fst, hM0r_e, hM0r_supp⟩ := orient_fst M0 (Or.inr hM0_snd.symm)
  obtain ⟨M₁, hM1_e, _, _, _⟩ := merge_fst M0r B1H hM0r_fst (congrArg Subtype.val hB1_fst) (fun z hz1 hz2 => by
    have hz0 := (hM0_supp z).mp ((hM0r_supp z).mp hz1)
    rcases hz0 with hA | hE
    · exact absurd (hB1_S2 z hz2) (Set.disjoint_left.mp hS12_disj (hA1_S1 z hA))
    · simp only [E_xy, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with h | h
      · subst z; exact absurd (hB1_S2 x' hz2) (Set.disjoint_left.mp hS12_disj (SimpleGraph.Reachable.refl x'))
      · exact h)
  have hM1_e' : M₁.walk.toSubgraph.edgeSet =
      A1H.walk.toSubgraph.edgeSet ∪ {s(x', y')} ∪ B1H.walk.toSubgraph.edgeSet := by
    rw [hM1_e, hM0r_e, hM0_e]; congr 1; congr 1; ext e
    simp only [E_xy, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_singleton_iff]
  -- Pairwise disjointness across `C₁`, `C₂`, and `{s(x', y')}`!
  have hmap1_inj : Function.Injective (Sym2.map (Subtype.val : S₁ → W)) := Sym2.map.injective Subtype.val_injective
  have hmap2_inj : Function.Injective (Sym2.map (Subtype.val : S₂ → W)) := Sym2.map.injective Subtype.val_injective
  have hS1_disj_S2_e : Disjoint ((Sym2.map Subtype.val) '' C₁.edgeSet) ((Sym2.map Subtype.val) '' C₂.edgeSet) := by
    rw [Set.disjoint_left]; rintro e ⟨e1, _, rfl⟩ ⟨e2, _, heq⟩
    induction e1 using Sym2.ind with | _ a b =>
    induction e2 using Sym2.ind with | _ c d =>
    simp only [Sym2.map_mk] at heq
    rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
    · exact Set.disjoint_left.mp hS12_disj (l ▸ a.2) c.2
    · exact Set.disjoint_left.mp hS12_disj (l.symm ▸ b.2) c.2
  have hxy_not_C1 : s(x', y') ∉ (Sym2.map Subtype.val) '' C₁.edgeSet := by
    rintro ⟨e1, _, heq⟩; induction e1 using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk] at heq
    rcases Sym2.eq_iff.mp heq with ⟨_, r⟩ | ⟨l, _⟩
    · exact Set.disjoint_left.mp hS12_disj (r ▸ b.2) (SimpleGraph.Reachable.refl y')
    · exact Set.disjoint_left.mp hS12_disj (l ▸ a.2) (SimpleGraph.Reachable.refl y')
  have hxy_not_C2 : s(x', y') ∉ (Sym2.map Subtype.val) '' C₂.edgeSet := by
    rintro ⟨e2, _, heq⟩; induction e2 using Sym2.ind with | _ c d =>
    simp only [Sym2.map_mk] at heq
    rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨_, r⟩
    · exact Set.disjoint_left.mp hS12_disj (SimpleGraph.Reachable.refl x') (l ▸ c.2)
    · exact Set.disjoint_left.mp hS12_disj (SimpleGraph.Reachable.refl x') (r ▸ d.2)
  have hA_sub : ∀ Q : PathPiece C₁, (lift1 Q).walk.toSubgraph.edgeSet ⊆ (Sym2.map Subtype.val) '' C₁.edgeSet :=
    fun Q => by simp only [lift1, liftPathToG_edgeSet]; exact Set.image_mono Q.walk.toSubgraph.edgeSet_subset
  have hB_sub : ∀ Q : PathPiece C₂, (lift2 Q).walk.toSubgraph.edgeSet ⊆ (Sym2.map Subtype.val) '' C₂.edgeSet :=
    fun Q => by simp only [lift2, liftPathToG_edgeSet]; exact Set.image_mono Q.walk.toSubgraph.edgeSet_subset
  have hpdA' := hpdA; rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons] at hpdA'
  have hA12 : Disjoint A1H.walk.toSubgraph.edgeSet A2H.walk.toSubgraph.edgeSet := by
    simp only [A1H, A2H, lift1, liftPathToG_edgeSet]; exact Set.disjoint_image_of_injective hmap1_inj (hpdA'.1 A₂ (by simp))
  have hA13 : Disjoint A1H.walk.toSubgraph.edgeSet A3H.walk.toSubgraph.edgeSet := by
    simp only [A1H, A3H, lift1, liftPathToG_edgeSet]; exact Set.disjoint_image_of_injective hmap1_inj (hpdA'.1 A₃ (by simp))
  have hA23 : Disjoint A2H.walk.toSubgraph.edgeSet A3H.walk.toSubgraph.edgeSet := by
    simp only [A2H, A3H, lift1, liftPathToG_edgeSet]; exact Set.disjoint_image_of_injective hmap1_inj (hpdA'.2.1 A₃ (by simp))
  have hpdB' := hpdB; rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons] at hpdB'
  have hB12 : Disjoint B1H.walk.toSubgraph.edgeSet B2H.walk.toSubgraph.edgeSet := by
    simp only [B1H, B2H, lift2, liftPathToG_edgeSet]; exact Set.disjoint_image_of_injective hmap2_inj (hpdB'.1 B₂ (by simp))
  have hB13 : Disjoint B1H.walk.toSubgraph.edgeSet B3H.walk.toSubgraph.edgeSet := by
    simp only [B1H, B3H, lift2, liftPathToG_edgeSet]; exact Set.disjoint_image_of_injective hmap2_inj (hpdB'.1 B₃ (by simp))
  have hB23 : Disjoint B2H.walk.toSubgraph.edgeSet B3H.walk.toSubgraph.edgeSet := by
    simp only [B2H, B3H, lift2, liftPathToG_edgeSet]; exact Set.disjoint_image_of_injective hmap2_inj (hpdB'.2.1 B₃ (by simp))
  have hAB_disj : ∀ P : PathPiece C₁, ∀ Q : PathPiece C₂, Disjoint (lift1 P).walk.toSubgraph.edgeSet (lift2 Q).walk.toSubgraph.edgeSet :=
    fun P Q => Disjoint.mono (hA_sub P) (hB_sub Q) hS1_disj_S2_e
  have hxy_disj_A : ∀ P : PathPiece C₁, Disjoint ({s(x', y')} : Set (Sym2 W)) (lift1 P).walk.toSubgraph.edgeSet :=
    fun P => Set.disjoint_singleton_left.mpr (fun h => hxy_not_C1 (hA_sub P h))
  have hxy_disj_B : ∀ Q : PathPiece C₂, Disjoint ({s(x', y')} : Set (Sym2 W)) (lift2 Q).walk.toSubgraph.edgeSet :=
    fun Q => Set.disjoint_singleton_left.mpr (fun h => hxy_not_C2 (hB_sub Q h))
  have hpd5 : PairwiseEdgeDisj [M₁, A2H, A3H, B2H, B3H] := by
    rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, ?_, ?_, List.pairwise_singleton _ _⟩
    · intro Q hQ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rw [hM1_e', Set.disjoint_union_left, Set.disjoint_union_left]
      rcases hQ with rfl | rfl | rfl | rfl
      · exact ⟨⟨hA12, hxy_disj_A A₂⟩, (hAB_disj A₂ B₁).symm⟩
      · exact ⟨⟨hA13, hxy_disj_A A₃⟩, (hAB_disj A₃ B₁).symm⟩
      · exact ⟨⟨hAB_disj A₁ B₂, hxy_disj_B B₂⟩, hB12⟩
      · exact ⟨⟨hAB_disj A₁ B₃, hxy_disj_B B₃⟩, hB13⟩
    · intro Q hQ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl | rfl
      · exact hA23
      · exact hAB_disj A₂ B₂
      · exact hAB_disj A₂ B₃
    · intro Q hQ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl
      · exact hAB_disj A₃ B₂
      · exact hAB_disj A₃ B₃
    · intro Q hQ; rw [List.mem_singleton.mp hQ]; exact hB23
  have hu5 : edgeUnion [M₁, A2H, A3H, B2H, B3H] = H.edgeSet := by
    ext e; simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨Q, hQ_mem, hQ⟩
      exact Q.walk.toSubgraph.edgeSet_subset hQ
    · intro heH
      by_cases heq : e = s(x', y')
      · exact ⟨M₁, Or.inl rfl, hM1_e' ▸ Or.inl (Or.inr heq)⟩
      · induction e using Sym2.ind with | _ p q =>
        have hpq' : H'.Adj p q := SimpleGraph.deleteEdges_adj.mpr ⟨heH, heq⟩
        rcases hreach_all p with hp1 | hp2
        · have hq1 : H'.Reachable x' q := hp1.trans hpq'.reachable
          have hm : s(⟨p, hp1⟩, ⟨q, hq1⟩) ∈ edgeUnion [A₁, A₂, A₃] := huA.symm ▸ hpq'
          simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with ⟨Q, rfl | rfl | rfl, hQ⟩
          · exact ⟨M₁, Or.inl rfl, hM1_e' ▸ Or.inl (Or.inl (by simp only [A1H, lift1, liftPathToG_edgeSet]; exact ⟨_, hQ, rfl⟩))⟩
          · exact ⟨A2H, Or.inr (Or.inl rfl), by simp only [A2H, lift1, liftPathToG_edgeSet]; exact ⟨_, hQ, rfl⟩⟩
          · exact ⟨A3H, Or.inr (Or.inr (Or.inl rfl)), by simp only [A3H, lift1, liftPathToG_edgeSet]; exact ⟨_, hQ, rfl⟩⟩
        · have hq2 : H'.Reachable y' q := hp2.trans hpq'.reachable
          have hm : s(⟨p, hp2⟩, ⟨q, hq2⟩) ∈ edgeUnion [B₁, B₂, B₃] := huB.symm ▸ hpq'
          simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with ⟨Q, rfl | rfl | rfl, hQ⟩
          · exact ⟨M₁, Or.inl rfl, hM1_e' ▸ Or.inr (by simp only [B1H, lift2, liftPathToG_edgeSet]; exact ⟨_, hQ, rfl⟩)⟩
          · exact ⟨B2H, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp only [B2H, lift2, liftPathToG_edgeSet]; exact ⟨_, hQ, rfl⟩⟩
          · exact ⟨B3H, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by simp only [B3H, lift2, liftPathToG_edgeSet]; exact ⟨_, hQ, rfl⟩⟩
  exact ⟨[M₁, A2H, A3H, B2H, B3H], ⟨hpd5, hu5⟩, rfl, ⟨A2H, by simp, Or.inl (congrArg Subtype.val hA2_fst).symm⟩⟩

/-- **All `C5c` `(4,4,4)`-Triangle Cases (`c5_444_step`):**
Handles ANY triangle `(u, v, w)` with `deg u = deg v = deg w = 4` when `6 ≤ n`, `¬ HasC3 G`, `¬ HasC4 G`! -/
private lemma c5_444_step {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ z : Fin n, G.degree z ≤ 5) (h6 : 6 ≤ n)
    (hC3 : ¬ HasC3 G) (hC4 : ¬ HasC4 G)
    {u v w : Fin n} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hu4 : G.degree u = 4) (hv4 : G.degree v = 4) (hw4 : G.degree w = 4)
    (ih : ∀ (m : ℕ), m < n → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      H.Connected → (∀ z : Fin m, H.degree z ≤ 5) → StrongBP H) :
    StrongBP G := by
  classical
  obtain ⟨x, y, hxy, hxo, hyo, hNu, hNv, hNw⟩ := c5_444_is_block hC3 hC4 huv hvw hwu hu4 hv4 hw4
  have hxu : G.Adj x u := ((mem_neighborFinset G u x).mp (by rw [hNu]; simp)).symm
  have hxv : G.Adj x v := ((mem_neighborFinset G v x).mp (by rw [hNv]; simp)).symm
  have hxw : G.Adj x w := ((mem_neighborFinset G w x).mp (by rw [hNw]; simp)).symm
  have hyu : G.Adj y u := ((mem_neighborFinset G u y).mp (by rw [hNu]; simp)).symm
  have hyv : G.Adj y v := ((mem_neighborFinset G v y).mp (by rw [hNv]; simp)).symm
  have hyw : G.Adj y w := ((mem_neighborFinset G w y).mp (by rw [hNw]; simp)).symm
  have hNu' : ∀ z, G.Adj u z → z = v ∨ z = w ∨ z = x ∨ z = y := fun z hz => by
    have hm : z ∈ ({v, w, x, y} : Finset (Fin n)) := hNu ▸ (mem_neighborFinset G u z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNv' : ∀ z, G.Adj v z → z = u ∨ z = w ∨ z = x ∨ z = y := fun z hz => by
    have hm : z ∈ ({u, w, x, y} : Finset (Fin n)) := hNv ▸ (mem_neighborFinset G v z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNw' : ∀ z, G.Adj w z → z = u ∨ z = v ∨ z = x ∨ z = y := fun z hz => by
    have hm : z ∈ ({u, v, x, y} : Finset (Fin n)) := hNw ▸ (mem_neighborFinset G w z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  -- Because `6 ≤ n` and `G.Connected`, there exists an edge leaving `{u, v, w, x, y}` (so `x` or `y` has an outside neighbor)!
  have hex_out : ∃ z : Fin n, (z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ z ≠ x ∧ z ≠ y) ∧ (G.Adj x z ∨ G.Adj y z) := by
    have hlt5 : ({u, v, w, x, y} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have h5 : ({u, v, w, x, y} : Finset (Fin n)).card ≤ 5 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))))
      omega
    obtain ⟨z₀, _, hz₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt5
    obtain ⟨walk⟩ := hconn u z₀
    have hfirst : ∀ {a b : Fin n} (p : G.Walk a b), a ∈ ({u, v, w, x, y} : Finset (Fin n)) →
        b ∉ ({u, v, w, x, y} : Finset (Fin n)) →
        ∃ c d : Fin n, c ∈ ({u, v, w, x, y} : Finset (Fin n)) ∧ d ∉ ({u, v, w, x, y} : Finset (Fin n)) ∧ G.Adj c d := by
      intro a b p; induction p with
      | nil => intro ha hb; exact absurd ha hb
      | @cons s1 s2 _ hs12 r ihp =>
        intro hs1 hb
        by_cases hs2 : s2 ∈ ({u, v, w, x, y} : Finset (Fin n))
        · exact ihp hs2 hb
        · exact ⟨s1, s2, hs1, hs2, hs12⟩
    obtain ⟨c, d, hc, hd, hcd⟩ := hfirst walk (by simp) hz₀_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rcases hNu' d hcd with rfl | rfl | rfl | rfl <;> simp at hd
    · rcases hNv' d hcd with rfl | rfl | rfl | rfl <;> simp at hd
    · rcases hNw' d hcd with rfl | rfl | rfl | rfl <;> simp at hd
    · exact ⟨d, hd, Or.inl hcd⟩
    · exact ⟨d, hd, Or.inr hcd⟩
  by_cases hxy_adj : G.Adj x y
  · -- **SUBCASE 3.2: `K₅` BLOCK (`G.Adj x y`)!**
    have hdeg_ge4 : ∀ {a b : Fin n}, G.Adj a u → G.Adj a v → G.Adj a w → G.Adj a b →
        b ≠ u → b ≠ v → b ≠ w → 4 ≤ G.degree a := by
      intro a b hau hav haw hab hbu hbv hbw
      have hsub : ({u, v, w, b} : Finset (Fin n)) ⊆ G.neighborFinset a := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl; exact hau; exact hav; exact haw; exact hab
      have h4 : ({u, v, w, b} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hbw.symm]
        · simp [hvw.ne, hbv.symm]
        · simp [huv.ne, hwu.ne.symm, hbu.symm]
      have hle := Finset.card_le_card hsub; rw [h4, card_neighborFinset_eq_degree] at hle; exact hle
    have hx_ge4 : 4 ≤ G.degree x := hdeg_ge4 hxu hxv hxw hxy_adj hyo.1 hyo.2.1 hyo.2.2
    have hy_ge4 : 4 ≤ G.degree y := hdeg_ge4 hyu hyv hyw hxy_adj.symm hxo.1 hxo.2.1 hxo.2.2
    have hx_le5 : G.degree x ≤ 5 := hΔ x
    have hy_le5 : G.degree y ≤ 5 := hΔ y
    -- Helper for 1-exit `K₅` block (`deg a = 5`, `deg b = 4`):
    have hone_exit : ∀ {a b : Fin n}, G.Adj a u → G.Adj a v → G.Adj a w →
        G.Adj b u → G.Adj b v → G.Adj b w → G.Adj a b →
        G.degree a = 5 → G.degree b = 4 →
        (∀ z, G.Adj u z → z = v ∨ z = w ∨ z = a ∨ z = b) →
        (∀ z, G.Adj v z → z = u ∨ z = w ∨ z = a ∨ z = b) →
        (∀ z, G.Adj w z → z = u ∨ z = v ∨ z = a ∨ z = b) →
        StrongBP G := by
      intro a b hau hav haw hbu hbv hbw hab ha5 hb4 hNu_ab hNv_ab hNw_ab
      obtain ⟨hScard, hHdeg_a, hHlift⟩ := bp_C5c_k5_one_exit_lift G huv hvw hwu hau hav haw hbu hbv hbw hab hu4 hv4 hw4 hb4 ha5
      let S : Set (Fin n) := ({u, v, w, b}ᶜ : Set (Fin n))
      let H : SimpleGraph S := G.induce S
      have haS : a ∈ S := by simp [S, hau.ne, hav.ne, haw.ne, hab.ne]
      have hNb : ∀ z, G.Adj b z → z = u ∨ z = v ∨ z = w ∨ z = a := by
        have heq : G.neighborFinset b = {u, v, w, a} := by
          symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl; exact hbu; exact hbv; exact hbw; exact hab.symm
          · rw [card_neighborFinset_eq_degree, hb4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair haw.ne.symm]
            · simp [hvw.ne, hav.ne.symm]
            · simp [huv.ne, hwu.ne.symm, hau.ne.symm]
        intro z hz; have hm : z ∈ ({u, v, w, a} : Finset (Fin n)) := heq ▸ (mem_neighborFinset G b z).mpr hz
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      have hcut : ∀ p : Fin n, p ∉ S → ∀ q : S, G.Adj p q.1 → q = ⟨a, haS⟩ ∨ q = ⟨a, haS⟩ := by
        intro p hp q hpq
        simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · rcases hNu_ab q.1 hpq with h | h | h | h
          · exact absurd (by simp [S, h]) q.2
          · exact absurd (by simp [S, h]) q.2
          · exact Or.inl (Subtype.ext h)
          · exact absurd (by simp [S, h]) q.2
        · rcases hNv_ab q.1 hpq with h | h | h | h
          · exact absurd (by simp [S, h]) q.2
          · exact absurd (by simp [S, h]) q.2
          · exact Or.inl (Subtype.ext h)
          · exact absurd (by simp [S, h]) q.2
        · rcases hNw_ab q.1 hpq with h | h | h | h
          · exact absurd (by simp [S, h]) q.2
          · exact absurd (by simp [S, h]) q.2
          · exact Or.inl (Subtype.ext h)
          · exact absurd (by simp [S, h]) q.2
        · rcases hNb q.1 hpq with h | h | h | h
          · exact absurd (by simp [S, h]) q.2
          · exact absurd (by simp [S, h]) q.2
          · exact absurd (by simp [S, h]) q.2
          · exact Or.inl (Subtype.ext h)
      have hHconn : H.Connected := connected_of_block_two_exits hconn (fun _ _ h => h) (SimpleGraph.Reachable.refl _) hcut
      have hHΔ : ∀ z : S, H.degree z ≤ 5 := fun z => by
        have hsub : (H.neighborFinset z).image Subtype.val ⊆ G.neighborFinset z.1 := by
          intro q hq; rcases Finset.mem_image.mp hq with ⟨w', hw', rfl⟩
          exact (mem_neighborFinset G z.1 w'.1).mpr ((mem_neighborFinset H z w').mp hw')
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
        exact hle.trans (hΔ z.1)
      have hH_not_exc : ¬ Erdos583.C3BPComponentAssembly.IsBPException H := fun he => by
        have h2 := (degree_ge_of_isBPException he ⟨a, haS⟩).2.2.2
        rw [hHdeg_a] at h2; omega
      obtain ⟨L', hL', _, hL'_non⟩ := strongBP_of_ih_arb ih H (by rw [hScard, Fintype.card_fin]; omega) hHconn hHΔ
      have hlen' := hL'_non hH_not_exc
      obtain ⟨L, hL, hlen⟩ := hHlift L' hL'
      refine strongBP_of_le_half hL ?_
      rw [hScard, Fintype.card_fin] at hlen'; rw [hlen, Fintype.card_fin]; omega
    by_cases hy4 : G.degree y = 4
    · have hx5 : G.degree x = 5 := by
        obtain ⟨z, hz_out, hxz | hyz⟩ := hex_out
        · have hsub : ({u, v, w, y, z} : Finset (Fin n)) ⊆ G.neighborFinset x := by
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl | rfl
            exact hxu; exact hxv; exact hxw; exact hxy_adj; exact hxz
          have h5 : ({u, v, w, y, z} : Finset (Fin n)).card = 5 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hz_out.2.2.2.2.symm]
            · simp [hyo.2.2.symm, hz_out.2.2.1.symm]
            · simp [hvw.ne, hyo.2.1.symm, hz_out.2.1.symm]
            · simp [huv.ne, hwu.ne.symm, hyo.1.symm, hz_out.1.symm]
          have hle := Finset.card_le_card hsub; rw [h5, card_neighborFinset_eq_degree] at hle; omega
        · exfalso
          have hsub : ({u, v, w, x, z} : Finset (Fin n)) ⊆ G.neighborFinset y := by
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl | rfl
            exact hyu; exact hyv; exact hyw; exact hxy_adj.symm; exact hyz
          have h5 : ({u, v, w, x, z} : Finset (Fin n)).card = 5 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hz_out.2.2.2.1.symm]
            · simp [hxo.2.2.symm, hz_out.2.2.1.symm]
            · simp [hvw.ne, hxo.2.1.symm, hz_out.2.1.symm]
            · simp [huv.ne, hwu.ne.symm, hxo.1.symm, hz_out.1.symm]
          have hle := Finset.card_le_card hsub; rw [h5, card_neighborFinset_eq_degree, hy4] at hle; omega
      exact hone_exit hxu hxv hxw hyu hyv hyw hxy_adj hx5 hy4 hNu' hNv' hNw'
    · by_cases hx4 : G.degree x = 4
      · have hy5 : G.degree y = 5 := by omega
        exact hone_exit hyu hyv hyw hxu hxv hxw hxy_adj.symm hy5 hx4
          (fun z hz => by rcases hNu' z hz with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)))
          (fun z hz => by rcases hNv' z hz with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)))
          (fun z hz => by rcases hNw' z hz with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)))
      · -- Both `deg x = 5` and `deg y = 5`! Extract unique outside neighbors `x'` of `x` and `y'` of `y`!
        have hx5 : G.degree x = 5 := by omega
        have hy5 : G.degree y = 5 := by omega
        have hex_x' : ∃ x' : Fin n, G.Adj x x' ∧ (x' ≠ u ∧ x' ≠ v ∧ x' ≠ w ∧ x' ≠ x ∧ x' ≠ y) ∧
            ∀ z, G.Adj x z → z = u ∨ z = v ∨ z = w ∨ z = y ∨ z = x' := by
          have hsub : ({u, v, w, y} : Finset (Fin n)) ⊆ G.neighborFinset x := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl; exact hxu; exact hxv; exact hxw; exact hxy_adj
          have hc : (G.neighborFinset x \ {u, v, w, y}).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hx5,
              Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hyo.2.2.symm]
            · simp [hvw.ne, hyo.2.1.symm]
            · simp [huv.ne, hwu.ne.symm, hyo.1.symm]
          obtain ⟨x', hx'_eq⟩ := Finset.card_eq_one.mp hc
          have hm : x' ∈ G.neighborFinset x \ {u, v, w, y} := by rw [hx'_eq]; simp
          simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          refine ⟨x', hm.1, ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.1.ne.symm, hm.2.2.2.2⟩, fun z hz => ?_⟩
          have hu_eq := Finset.sdiff_union_of_subset hsub
          rw [hx'_eq] at hu_eq
          have hzm : z ∈ ({x'} : Finset (Fin n)) ∪ {u, v, w, y} := hu_eq.symm ▸ (mem_neighborFinset G x z).mpr hz
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzm
          rcases hzm with rfl | rfl | rfl | rfl | rfl <;> simp
        have hex_y' : ∃ y' : Fin n, G.Adj y y' ∧ (y' ≠ u ∧ y' ≠ v ∧ y' ≠ w ∧ y' ≠ x ∧ y' ≠ y) ∧
            ∀ z, G.Adj y z → z = u ∨ z = v ∨ z = w ∨ z = x ∨ z = y' := by
          have hsub : ({u, v, w, x} : Finset (Fin n)) ⊆ G.neighborFinset y := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl; exact hyu; exact hyv; exact hyw; exact hxy_adj.symm
          have hc : (G.neighborFinset y \ {u, v, w, x}).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hy5,
              Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxo.2.2.symm]
            · simp [hvw.ne, hxo.2.1.symm]
            · simp [huv.ne, hwu.ne.symm, hxo.1.symm]
          obtain ⟨y', hy'_eq⟩ := Finset.card_eq_one.mp hc
          have hm : y' ∈ G.neighborFinset y \ {u, v, w, x} := by rw [hy'_eq]; simp
          simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          refine ⟨y', hm.1, ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, hm.1.ne.symm⟩, fun z hz => ?_⟩
          have hu_eq := Finset.sdiff_union_of_subset hsub
          rw [hy'_eq] at hu_eq
          have hzm : z ∈ ({y'} : Finset (Fin n)) ∪ {u, v, w, x} := hu_eq.symm ▸ (mem_neighborFinset G y z).mpr hz
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzm
          rcases hzm with rfl | rfl | rfl | rfl | rfl <;> simp
        obtain ⟨x', hxx', hx'_out, hNx'⟩ := hex_x'
        obtain ⟨y', hyy', hy'_out, hNy'⟩ := hex_y'
        let S : Set (Fin n) := ({u, v, w, x, y}ᶜ : Set (Fin n))
        have hx'S : x' ∈ S := by simp [S, hx'_out]
        have hy'S : y' ∈ S := by simp [S, hy'_out]
        have hcut5 : ∀ p : Fin n, p ∉ S → ∀ q : S, G.Adj p q.1 → q = ⟨x', hx'S⟩ ∨ q = ⟨y', hy'S⟩ := by
          intro p hp q hpq
          simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · rcases hNu' q.1 hpq with h | h | h | h <;> exact absurd (by simp [S, h]) q.2
          · rcases hNv' q.1 hpq with h | h | h | h <;> exact absurd (by simp [S, h]) q.2
          · rcases hNw' q.1 hpq with h | h | h | h <;> exact absurd (by simp [S, h]) q.2
          · rcases hNx' q.1 hpq with h | h | h | h | h
            · exact absurd (by simp [S, h]) q.2
            · exact absurd (by simp [S, h]) q.2
            · exact absurd (by simp [S, h]) q.2
            · exact absurd (by simp [S, h]) q.2
            · exact Or.inl (Subtype.ext h)
          · rcases hNy' q.1 hpq with h | h | h | h | h
            · exact absurd (by simp [S, h]) q.2
            · exact absurd (by simp [S, h]) q.2
            · exact absurd (by simp [S, h]) q.2
            · exact absurd (by simp [S, h]) q.2
            · exact Or.inr (Subtype.ext h)
        by_cases hxy' : x' = y'
        · -- **Shared Exit (`x' = y'`):** `bp_C5c_k5_shared_exit_lift`!
          subst y'
          obtain ⟨hScard, hHemp, hHlift⟩ :=
            bp_C5c_k5_shared_exit_lift G huv hvw hwu hxu hxv hxw hyu hyv hyw hxy_adj hxx' hyy' hx'_out hu4 hv4 hw4 hx5 hy5
          let H : SimpleGraph S := G.induce S
          have hHconn : H.Connected := connected_of_block_two_exits hconn (fun _ _ h => h) (SimpleGraph.Reachable.refl _) hcut5
          by_cases h6eq : n = 6
          · have h1 : Fintype.card S = 1 := by rw [hScard, Fintype.card_fin, h6eq]
            have hemp : H.edgeSet = ∅ := by
              ext e; simp only [Set.mem_empty_iff_false, iff_false]
              induction e using Sym2.ind with | _ a b =>
              intro hab
              have : a = b := Fintype.card_le_one_iff.mp (by omega) a b
              exact hab.ne (congrArg Subtype.val this)
            obtain ⟨L, hL, hlen⟩ := hHemp hemp
            refine strongBP_of_le_half hL ?_
            rw [hlen, Fintype.card_fin, h6eq]
          · have hge2 : 2 ≤ Fintype.card S := by rw [hScard, Fintype.card_fin]; omega
            have hpos_deg : 0 < H.degree ⟨x', hx'S⟩ := by
              have hlt : ({⟨x', hx'S⟩} : Finset S).card < (Finset.univ : Finset S).card := by
                rw [Finset.card_singleton, Finset.card_univ]; omega
              obtain ⟨q, _, hq_ne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
              obtain ⟨walk⟩ := hHconn ⟨x', hx'S⟩ q
              cases walk with
              | nil => exact absurd (Finset.mem_singleton_self _) hq_ne
              | @cons _ z _ hz _ =>
                rw [← card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨z, (mem_neighborFinset H _ _).mpr hz⟩
            have hHΔ : ∀ z : S, H.degree z ≤ 5 := fun z => by
              have hsub : (H.neighborFinset z).image Subtype.val ⊆ G.neighborFinset z.1 := by
                intro q hq; rcases Finset.mem_image.mp hq with ⟨w', hw', rfl⟩
                exact (mem_neighborFinset G z.1 w'.1).mpr ((mem_neighborFinset H z w').mp hw')
              have hle := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
              exact hle.trans (hΔ z.1)
            obtain ⟨L', hL', hL'_exc, hL'_non⟩ := strongBP_of_ih_arb ih H (by rw [hScard, Fintype.card_fin]; omega) hHconn hHΔ
            obtain ⟨L, hL, hlen⟩ := hHlift hpos_deg L' hL'
            refine strongBP_of_le_half hL ?_
            rw [hlen, Fintype.card_fin]
            by_cases he : Erdos583.C3BPComponentAssembly.IsBPException H
            · have hc := card_of_isBPException he; have hl := hL'_exc he
              rw [hScard, Fintype.card_fin] at hc hl; omega
            · have hl := hL'_non he; rw [hScard, Fintype.card_fin] at hl; omega
        · by_cases hx'y'_adj : G.Adj x' y'
          · -- **Two Adjacent Exits (`x' ≠ y'`, `G.Adj x' y'`):** `bp_C5c_k5_two_exits_adj_lift` (Version A + Version B + double-`K₅-e`)!
            obtain ⟨hScard, hLiftA, hLiftB⟩ :=
              bp_C5c_k5_two_exits_adj_lift G huv hvw hwu hxu hxv hxw hyu hyv hyw hxy_adj hxx' hyy' hx'y'_adj hx'_out hy'_out hu4 hv4 hw4 hx5 hy5
            let H : SimpleGraph S := G.induce S
            let x'S : S := ⟨x', hx'S⟩
            let y'S : S := ⟨y', hy'S⟩
            have hHconn : H.Connected := connected_of_block_two_exits hconn (fun _ _ h => h) (show H.Adj x'S y'S from hx'y'_adj).reachable hcut5
            have hHΔ : ∀ z : S, H.degree z ≤ 5 := fun z => by
              have hsub : (H.neighborFinset z).image Subtype.val ⊆ G.neighborFinset z.1 := by
                intro q hq; rcases Finset.mem_image.mp hq with ⟨w', hw', rfl⟩
                exact (mem_neighborFinset G z.1 w'.1).mpr ((mem_neighborFinset H z w').mp hw')
              have hle := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
              exact hle.trans (hΔ z.1)
            by_cases hodd_x' : Odd (H.degree x'S)
            · -- Version A at `x'`!
              obtain ⟨L', hL', hL'_exc, hL'_non⟩ := strongBP_of_ih_arb ih H (by rw [hScard, Fintype.card_fin]; omega) hHconn hHΔ
              obtain ⟨L, hL, hlen⟩ := hLiftA L' hL' (exists_end_of_odd_degree hL' hodd_x')
              refine strongBP_of_le_half hL ?_
              rw [hlen, Fintype.card_fin]
              by_cases he : Erdos583.C3BPComponentAssembly.IsBPException H
              · have hc := card_of_isBPException he; have hl := hL'_exc he
                rw [hScard, Fintype.card_fin] at hc hl; omega
              · have hl := hL'_non he; rw [hScard, Fintype.card_fin] at hl; omega
            · by_cases hodd_y' : Odd (H.degree y'S)
              · -- Version A at `y'` (swap `(x, x') ↔ (y, y')`)!
                obtain ⟨_, hLiftA_y, _⟩ :=
                  bp_C5c_k5_two_exits_adj_lift G huv hvw hwu hyu hyv hyw hxu hxv hxw hxy_adj.symm hyy' hxx' hx'y'_adj.symm
                    ⟨hy'_out.1, hy'_out.2.1, hy'_out.2.2.1, hy'_out.2.2.2.2, hy'_out.2.2.2.1⟩
                    ⟨hx'_out.1, hx'_out.2.1, hx'_out.2.2.1, hx'_out.2.2.2.2, hx'_out.2.2.2.1⟩ hu4 hv4 hw4 hy5 hx5
                -- Transport `H` to `G.induce ({u, v, w, y, x}ᶜ)` via exact set equality!
                have hSeq : ({u, v, w, y, x}ᶜ : Set (Fin n)) = S := by
                  ext q; simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
                  exact not_congr ⟨by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp⟩
                let S_yx : Set (Fin n) := ({u, v, w, y, x}ᶜ : Set (Fin n))
                let H_yx : SimpleGraph S_yx := G.induce S_yx
                let eS : S ≃ S_yx := Equiv.setCongr hSeq.symm
                let iso : H ≃g H_yx := { toEquiv := eS, map_rel_iff' := fun {_ _} => Iff.rfl }
                have hHyx_conn : H_yx.Connected := by
                  obtain ⟨w0⟩ := hHconn.nonempty
                  refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨eS w0⟩
                  obtain ⟨p⟩ := hHconn (eS.symm a) (eS.symm b)
                  exact ⟨(p.map iso.toHom).copy (by simp [iso]) (by simp [iso])⟩
                have hHyx_Δ : ∀ z : S_yx, H_yx.degree z ≤ 5 := fun z => by
                  have hsub : (H_yx.neighborFinset z).image Subtype.val ⊆ G.neighborFinset z.1 := by
                    intro q hq; rcases Finset.mem_image.mp hq with ⟨w', hw', rfl⟩
                    exact (mem_neighborFinset G z.1 w'.1).mpr ((mem_neighborFinset H_yx z w').mp hw')
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
                  exact hle.trans (hΔ z.1)
                have hHyx_card : Fintype.card S_yx = Fintype.card S := Fintype.card_congr eS.symm
                obtain ⟨L', hL', hL'_exc, hL'_non⟩ := strongBP_of_ih_arb ih H_yx (by rw [hHyx_card, hScard, Fintype.card_fin]; omega) hHyx_conn hHyx_Δ
                have hy'S_yx : y' ∈ S_yx := by simpa only [S_yx, hSeq] using hy'S
                have hdeg_eq : H_yx.degree ⟨y', hy'S_yx⟩ = H.degree y'S := by
                  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
                  have hmap : (H.neighborFinset y'S).image eS = H_yx.neighborFinset ⟨y', hy'S_yx⟩ := by
                    ext q; simp only [Finset.mem_image, mem_neighborFinset]
                    constructor
                    · rintro ⟨z, hz, rfl⟩; exact hz
                    · intro hq; exact ⟨eS.symm q, hq, by simp⟩
                  rw [← hmap, Finset.card_image_of_injective _ eS.injective]
                have hodd_y'_yx : Odd (H_yx.degree ⟨y', hy'S_yx⟩) := hdeg_eq ▸ hodd_y'
                obtain ⟨L, hL, hlen⟩ := hLiftA_y L' hL' (exists_end_of_odd_degree hL' hodd_y'_yx)
                refine strongBP_of_le_half hL ?_
                rw [hlen, Fintype.card_fin]
                by_cases he : Erdos583.C3BPComponentAssembly.IsBPException H_yx
                · have hc := card_of_isBPException he; have hl := hL'_exc he
                  rw [hHyx_card, hScard, Fintype.card_fin] at hc hl; omega
                · have hl := hL'_non he; rw [hHyx_card, hScard, Fintype.card_fin] at hl; omega
              · -- BOTH `H.degree x'S` and `H.degree y'S` are EVEN → pass to `H' = H.deleteEdges {s(x'S, y'S)}`!
                let H' : SimpleGraph S := H.deleteEdges {s(x'S, y'S)}
                have heven_x' : Even (H.degree x'S) := Nat.not_odd_iff_even.mp hodd_x'
                have heven_y' : Even (H.degree y'S) := Nat.not_odd_iff_even.mp hodd_y'
                have hdeg_H'_x' : H'.degree x'S + 1 = H.degree x'S := by
                  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
                  have heq : H'.neighborFinset x'S = (H.neighborFinset x'S).erase y'S := by
                    ext z; simp only [H', mem_neighborFinset, SimpleGraph.deleteEdges_adj,
                      Set.mem_singleton_iff, Finset.mem_erase, Sym2.eq_iff]
                    constructor
                    · rintro ⟨hz, hne⟩
                      exact ⟨fun h => hne (Or.inl ⟨trivial, h⟩), hz⟩
                    · rintro ⟨hne, hz⟩
                      refine ⟨hz, ?_⟩
                      rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
                      · exact hne rfl
                      · exact hxy' (congrArg Subtype.val h1)
                  rw [heq, Finset.card_erase_of_mem ((mem_neighborFinset H x'S y'S).mpr hx'y'_adj)]
                  have hpos : 0 < (H.neighborFinset x'S).card := Finset.card_pos.mpr ⟨y'S, (mem_neighborFinset H x'S y'S).mpr hx'y'_adj⟩
                  omega
                have hdeg_H'_y' : H'.degree y'S + 1 = H.degree y'S := by
                  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
                  have heq : H'.neighborFinset y'S = (H.neighborFinset y'S).erase x'S := by
                    ext z; simp only [H', mem_neighborFinset, SimpleGraph.deleteEdges_adj,
                      Set.mem_singleton_iff, Finset.mem_erase, Sym2.eq_iff]
                    constructor
                    · rintro ⟨hz, hne⟩
                      exact ⟨fun h => hne (Or.inr ⟨trivial, h⟩), hz⟩
                    · rintro ⟨hne, hz⟩
                      refine ⟨hz, ?_⟩
                      rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
                      · exact hxy' (congrArg Subtype.val h1).symm
                      · exact hne rfl
                  rw [heq, Finset.card_erase_of_mem ((mem_neighborFinset H y'S x'S).mpr hx'y'_adj.symm)]
                  have hpos : 0 < (H.neighborFinset y'S).card := Finset.card_pos.mpr ⟨x'S, (mem_neighborFinset H y'S x'S).mpr hx'y'_adj.symm⟩
                  omega
                have hodd'_x' : Odd (H'.degree x'S) := by rcases heven_x' with ⟨k, hk⟩; refine ⟨k - 1, ?_⟩; omega
                have hodd'_y' : Odd (H'.degree y'S) := by rcases heven_y' with ⟨k, hk⟩; refine ⟨k - 1, ?_⟩; omega
                have hH'Δ : ∀ z : S, H'.degree z ≤ 5 := fun z => by
                  have hle : H'.degree z ≤ H.degree z := by
                    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
                    exact Finset.card_le_card (fun q hq => (mem_neighborFinset H z q).mpr
                      (SimpleGraph.deleteEdges_adj.mp ((mem_neighborFinset H' z q).mp hq)).1)
                  exact hle.trans (hHΔ z)
                -- Every `z : S` is `H'`-reachable from `x'S` or `y'S`!
                have hreach_all : ∀ z : S, H'.Reachable x'S z ∨ H'.Reachable y'S z := by
                  intro z
                  obtain ⟨walk⟩ := hHconn x'S z
                  have hrec : ∀ {a b : S} (p : H.Walk a b),
                      (H'.Reachable x'S a ∨ H'.Reachable y'S a) →
                      (H'.Reachable x'S b ∨ H'.Reachable y'S b) := by
                    intro a b p; induction p with
                    | nil => intro h; exact h
                    | @cons s1 s2 _ hs12 r ihr =>
                      intro h1
                      by_cases heq : s(s1, s2) = s(x'S, y'S)
                      · apply ihr
                        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
                        · exact Or.inr (SimpleGraph.Reachable.refl _)
                        · exact Or.inl (SimpleGraph.Reachable.refl _)
                      · have h' : H'.Adj s1 s2 := SimpleGraph.deleteEdges_adj.mpr ⟨hs12, heq⟩
                        apply ihr
                        rcases h1 with h | h
                        · exact Or.inl (h.trans h'.reachable)
                        · exact Or.inr (h.trans h'.reachable)
                  exact hrec walk (Or.inl (SimpleGraph.Reachable.refl _))
                by_cases hreach_xy' : H'.Reachable x'S y'S
                · -- `H'` is CONNECTED → Version B of `bp_C5c_k5_two_exits_adj_lift`!
                  have hH'conn : H'.Connected := by
                    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨x'S⟩
                    have hax : H'.Reachable x'S a := by
                      rcases hreach_all a with h | h; exact h; exact hreach_xy'.trans h
                    have hbx : H'.Reachable x'S b := by
                      rcases hreach_all b with h | h; exact h; exact hreach_xy'.trans h
                    exact hax.symm.trans hbx
                  obtain ⟨L', hL', hL'_exc, hL'_non⟩ := strongBP_of_ih_arb ih H' (by rw [hScard, Fintype.card_fin]; omega) hH'conn hH'Δ
                  obtain ⟨L, hL, hlen⟩ := hLiftB L' hL' (exists_end_of_odd_degree hL' hodd'_x')
                  refine strongBP_of_le_half hL ?_
                  rw [hlen, Fintype.card_fin]
                  by_cases he : Erdos583.C3BPComponentAssembly.IsBPException H'
                  · have hc := card_of_isBPException he; have hl := hL'_exc he
                    rw [hScard, Fintype.card_fin] at hc hl; omega
                  · have hl := hL'_non he; rw [hScard, Fintype.card_fin] at hl; omega
                · -- `H'` splits into EXACTLY 2 connected components `C₁` (containing `x'S`) and `C₂` (containing `y'S`)!
                  let c₁ : H'.ConnectedComponent := H'.connectedComponentMk x'S
                  let c₂ : H'.ConnectedComponent := H'.connectedComponentMk y'S
                  have hc12 : c₁ ≠ c₂ := fun h => hreach_xy' (ConnectedComponent.exact h)
                  have hall_c : ∀ c : H'.ConnectedComponent, c = c₁ ∨ c = c₂ := fun c => by
                    induction c using ConnectedComponent.ind with | _ z =>
                    rcases hreach_all z with h | h
                    · exact Or.inl (ConnectedComponent.sound h.symm)
                    · exact Or.inr (ConnectedComponent.sound h.symm)
                  let C₁ := H'.induce {z : S | H'.connectedComponentMk z = c₁}
                  let C₂ := H'.induce {z : S | H'.connectedComponentMk z = c₂}
                  have hC1_conn : C₁.Connected := connected_induce_component c₁
                  have hC2_conn : C₂.Connected := connected_induce_component c₂
                  have hC1_Δ : ∀ z, C₁.degree z ≤ 5 := fun z => by rw [degree_induce_component]; exact hH'Δ z.1
                  have hC2_Δ : ∀ z, C₂.degree z ≤ 5 := fun z => by rw [degree_induce_component]; exact hH'Δ z.1
                  have hsum_c : Fintype.card {z : S | H'.connectedComponentMk z = c₁} +
                      Fintype.card {z : S | H'.connectedComponentMk z = c₂} = Fintype.card S := by
                    have htot := sum_card_components H'
                    have huniv : (Finset.univ : Finset H'.ConnectedComponent) = {c₁, c₂} := by
                      ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
                      exact hall_c c
                    rw [huniv, Finset.sum_pair hc12] at htot
                    exact htot
                  have hC1_pos : 0 < Fintype.card {z : S | H'.connectedComponentMk z = c₁} :=
                    Fintype.card_pos_iff.mpr ⟨⟨x'S, rfl⟩⟩
                  have hC2_pos : 0 < Fintype.card {z : S | H'.connectedComponentMk z = c₂} :=
                    Fintype.card_pos_iff.mpr ⟨⟨y'S, rfl⟩⟩
                  by_cases hboth_exc : Erdos583.C3BPComponentAssembly.IsBPException C₁ ∧
                      Erdos583.C3BPComponentAssembly.IsBPException C₂
                  · -- **DOUBLE-`K₅ - e` (`n = 15`) CASE:** merge via `double_k5me_bridge_decomp_H` → 5 paths of `H` → Version A!
                    have hC1_k5me : Erdos583.C2BPExceptionsAndC5.IsK5MinusE C₁ := by
                      have hodd1 : Odd (C₁.degree ⟨x'S, rfl⟩) := by rw [degree_induce_component]; exact hodd'_x'
                      rcases (isBPException_c3_iff_c2 C₁).mp hboth_exc.1 with h3 | h5 | h5e
                      · have hd2 := (degree_ge_of_isBPException hboth_exc.1 ⟨x'S, rfl⟩).1 ((isK3_c3_iff_c2 C₁).mpr h3)
                        rw [hd2] at hodd1; rcases hodd1 with ⟨k, hk⟩; omega
                      · have hd4 := (degree_ge_of_isBPException hboth_exc.1 ⟨x'S, rfl⟩).2.1 ((isK5_c3_iff_c2 C₁).mpr h5)
                        rw [hd4] at hodd1; rcases hodd1 with ⟨k, hk⟩; omega
                      · exact h5e
                    have hC2_k5me : Erdos583.C2BPExceptionsAndC5.IsK5MinusE C₂ := by
                      have hodd2 : Odd (C₂.degree ⟨y'S, rfl⟩) := by rw [degree_induce_component]; exact hodd'_y'
                      rcases (isBPException_c3_iff_c2 C₂).mp hboth_exc.2 with h3 | h5 | h5e
                      · have hd2 := (degree_ge_of_isBPException hboth_exc.2 ⟨y'S, rfl⟩).1 ((isK3_c3_iff_c2 C₂).mpr h3)
                        rw [hd2] at hodd2; rcases hodd2 with ⟨k, hk⟩; omega
                      · have hd4 := (degree_ge_of_isBPException hboth_exc.2 ⟨y'S, rfl⟩).2.1 ((isK5_c3_iff_c2 C₂).mpr h5)
                        rw [hd4] at hodd2; rcases hodd2 with ⟨k, hk⟩; omega
                      · exact h5e
                    -- Transport `C₁, C₂` (indexed by `connectedComponentMk z = cᵢ`) to `{z | H'.Reachable ... z}`!
                    have hset1 : {z : S | H'.connectedComponentMk z = c₁} = {z : S | H'.Reachable x'S z} := by
                      ext z; exact ⟨fun h => (ConnectedComponent.exact h).symm, fun h => ConnectedComponent.sound h.symm⟩
                    have hset2 : {z : S | H'.connectedComponentMk z = c₂} = {z : S | H'.Reachable y'S z} := by
                      ext z; exact ⟨fun h => (ConnectedComponent.exact h).symm, fun h => ConnectedComponent.sound h.symm⟩
                    let e1 : {z : S | H'.connectedComponentMk z = c₁} ≃ {z : S | H'.Reachable x'S z} := Equiv.setCongr hset1
                    let e2 : {z : S | H'.connectedComponentMk z = c₂} ≃ {z : S | H'.Reachable y'S z} := Equiv.setCongr hset2
                    have hC1_r : Erdos583.C2BPExceptionsAndC5.IsK5MinusE (H'.induce {z : S | H'.Reachable x'S z}) := by
                      rcases hC1_k5me with ⟨hc5, a, b, hab, hadj⟩
                      refine ⟨by rw [← Fintype.card_congr e1]; exact hc5, e1 a, e1 b, fun h => hab (e1.injective h), fun p q => ?_⟩
                      have hpq := hadj (e1.symm p) (e1.symm q)
                      have hne_iff : e1.symm p ≠ e1.symm q ↔ p ≠ q := e1.symm.injective.ne_iff
                      have hs_iff : s(e1.symm p, e1.symm q) ≠ s(a, b) ↔ s(p, q) ≠ s(e1 a, e1 b) := by
                        constructor <;> intro h heq <;> apply h <;> rcases Sym2.eq_iff.mp heq with ⟨l, r⟩ | ⟨l, r⟩
                        · rw [e1.symm_apply_eq.mpr l, e1.symm_apply_eq.mpr r]
                        · rw [e1.symm_apply_eq.mpr l, e1.symm_apply_eq.mpr r, Sym2.eq_swap]
                        · rw [← e1.apply_symm_apply p, ← e1.apply_symm_apply q, l, r]
                        · rw [← e1.apply_symm_apply p, ← e1.apply_symm_apply q, l, r, Sym2.eq_swap]
                      have hadj_iff : (H'.induce {z : S | H'.Reachable x'S z}).Adj p q ↔ C₁.Adj (e1.symm p) (e1.symm q) := Iff.rfl
                      rw [hadj_iff, hpq, hne_iff, hs_iff]
                    have hC2_r : Erdos583.C2BPExceptionsAndC5.IsK5MinusE (H'.induce {z : S | H'.Reachable y'S z}) := by
                      rcases hC2_k5me with ⟨hc5, a, b, hab, hadj⟩
                      refine ⟨by rw [← Fintype.card_congr e2]; exact hc5, e2 a, e2 b, fun h => hab (e2.injective h), fun p q => ?_⟩
                      have hpq := hadj (e2.symm p) (e2.symm q)
                      have hne_iff : e2.symm p ≠ e2.symm q ↔ p ≠ q := e2.symm.injective.ne_iff
                      have hs_iff : s(e2.symm p, e2.symm q) ≠ s(a, b) ↔ s(p, q) ≠ s(e2 a, e2 b) := by
                        constructor <;> intro h heq <;> apply h <;> rcases Sym2.eq_iff.mp heq with ⟨l, r⟩ | ⟨l, r⟩
                        · rw [e2.symm_apply_eq.mpr l, e2.symm_apply_eq.mpr r]
                        · rw [e2.symm_apply_eq.mpr l, e2.symm_apply_eq.mpr r, Sym2.eq_swap]
                        · rw [← e2.apply_symm_apply p, ← e2.apply_symm_apply q, l, r]
                        · rw [← e2.apply_symm_apply p, ← e2.apply_symm_apply q, l, r, Sym2.eq_swap]
                      have hadj_iff : (H'.induce {z : S | H'.Reachable y'S z}).Adj p q ↔ C₂.Adj (e2.symm p) (e2.symm q) := Iff.rfl
                      rw [hadj_iff, hpq, hne_iff, hs_iff]
                    let _ : DecidableRel (H'.induce {z : S | H'.Reachable x'S z}).Adj := Classical.decRel _
                    let _ : DecidableRel (H'.induce {z : S | H'.Reachable y'S z}).Adj := Classical.decRel _
                    have hodd1_r : Odd ((H'.induce {z : S | H'.Reachable x'S z}).degree ⟨x'S, SimpleGraph.Reachable.refl _⟩) := by
                      have heq : (H'.induce {z : S | H'.Reachable x'S z}).degree ⟨x'S, SimpleGraph.Reachable.refl _⟩ = C₁.degree ⟨x'S, rfl⟩ := by
                        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
                        have hmap : (C₁.neighborFinset ⟨x'S, rfl⟩).image e1 =
                            (H'.induce {z : S | H'.Reachable x'S z}).neighborFinset ⟨x'S, SimpleGraph.Reachable.refl _⟩ := by
                          ext q; simp only [Finset.mem_image, mem_neighborFinset]
                          exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun hq => ⟨e1.symm q, hq, by simp⟩⟩
                        rw [← hmap, Finset.card_image_of_injective _ e1.injective]
                      rw [heq, degree_induce_component]; exact hodd'_x'
                    have hodd2_r : Odd ((H'.induce {z : S | H'.Reachable y'S z}).degree ⟨y'S, SimpleGraph.Reachable.refl _⟩) := by
                      have heq : (H'.induce {z : S | H'.Reachable y'S z}).degree ⟨y'S, SimpleGraph.Reachable.refl _⟩ = C₂.degree ⟨y'S, rfl⟩ := by
                        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
                        have hmap : (C₂.neighborFinset ⟨y'S, rfl⟩).image e2 =
                            (H'.induce {z : S | H'.Reachable y'S z}).neighborFinset ⟨y'S, SimpleGraph.Reachable.refl _⟩ := by
                          ext q; simp only [Finset.mem_image, mem_neighborFinset]
                          exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun hq => ⟨e2.symm q, hq, by simp⟩⟩
                        rw [← hmap, Finset.card_image_of_injective _ e2.injective]
                      rw [heq, degree_induce_component]; exact hodd'_y'
                    obtain ⟨L', hL', hL'_len, hL'_end⟩ :=
                      double_k5me_bridge_decomp_H H (show H.Adj x'S y'S from hx'y'_adj)
                        hreach_all hreach_xy' hC1_r hC2_r (by convert hodd1_r) (by convert hodd2_r)
                    obtain ⟨L, hL, hlen⟩ := hLiftA L' hL' hL'_end
                    refine strongBP_of_le_half hL ?_
                    have hn15 : n = 15 := by
                      have hc1 := hC1_k5me.1; have hc2 := hC2_k5me.1
                      rw [hc1, hc2, hScard, Fintype.card_fin] at hsum_c; omega
                    rw [hlen, hL'_len, Fintype.card_fin]; omega
                  · -- AT MOST ONE of `C₁, C₂` is an exception → combine via `decomp_of_components` → Version B!
                    obtain ⟨L₁, hL₁, hL₁_exc, hL₁_non⟩ :=
                      strongBP_of_ih_arb ih C₁ (by rw [hScard, Fintype.card_fin] at hsum_c; omega) hC1_conn hC1_Δ
                    obtain ⟨L₂, hL₂, hL₂_exc, hL₂_non⟩ :=
                      strongBP_of_ih_arb ih C₂ (by rw [hScard, Fintype.card_fin] at hsum_c; omega) hC2_conn hC2_Δ
                    let L_of : ∀ c : H'.ConnectedComponent,
                        List (PathPiece (H'.induce {z : S | H'.connectedComponentMk z = c})) := fun c =>
                      if h : c = c₁ then h ▸ L₁
                      else if h2 : c = c₂ then h2 ▸ L₂
                      else []
                    have hL_of : ∀ c : H'.ConnectedComponent,
                        IsPathListDecomp (H'.induce {z : S | H'.connectedComponentMk z = c}) (L_of c) := fun c => by
                      dsimp only [L_of]
                      split_ifs with h1 h2
                      · subst h1; exact hL₁
                      · subst h2; exact hL₂
                      · rcases hall_c c with h | h; exact absurd h h1; exact absurd h h2
                    obtain ⟨L', hL', hL'_sum⟩ := decomp_of_components H' L_of hL_of
                    have hL'_len : L'.length = L₁.length + L₂.length := by
                      rw [hL'_sum]
                      have huniv : (Finset.univ : Finset H'.ConnectedComponent) = {c₁, c₂} := by
                        ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
                        exact hall_c c
                      rw [huniv, Finset.sum_pair hc12]
                      simp only [L_of, ↓reduceDIte, hc12.symm]
                    obtain ⟨L, hL, hlen⟩ := hLiftB L' hL' (exists_end_of_odd_degree hL' hodd'_x')
                    refine strongBP_of_le_half hL ?_
                    rw [hlen, hL'_len, Fintype.card_fin]
                    rw [hScard, Fintype.card_fin] at hsum_c
                    by_cases he1 : Erdos583.C3BPComponentAssembly.IsBPException C₁
                    · have hne2 : ¬ Erdos583.C3BPComponentAssembly.IsBPException C₂ := fun h2 => hboth_exc ⟨he1, h2⟩
                      have hc1 := card_of_isBPException he1
                      have h1 := hL₁_exc he1; have h2 := hL₂_non hne2
                      omega
                    · by_cases he2 : Erdos583.C3BPComponentAssembly.IsBPException C₂
                      · have hc2 := card_of_isBPException he2
                        have h1 := hL₁_non he1; have h2 := hL₂_exc he2
                        omega
                      · have h1 := hL₁_non he1; have h2 := hL₂_non he2
                        omega
          · -- **Two Non-Adjacent Exits (`x' ≠ y'`, `¬G.Adj x' y'`):** `bp_C5c_k5_two_exits_nonadj_lift`!
            obtain ⟨hScard, hHlift⟩ :=
              bp_C5c_k5_two_exits_nonadj_lift G huv hvw hwu hxu hxv hxw hyu hyv hyw hxy_adj hxx' hyy' hxy' hx'y'_adj hx'_out hy'_out hu4 hv4 hw4 hx5 hy5
            let x'S : S := ⟨x', hx'S⟩
            let y'S : S := ⟨y', hy'S⟩
            let H : SimpleGraph S := bpAddVirtualEdge G S x'S y'S
            have hx'y'S : x'S ≠ y'S := fun h => hxy' (congrArg Subtype.val h)
            have hx'y'H : H.Adj x'S y'S := Or.inr ⟨hx'y'S, rfl⟩
            have hHconn : H.Connected := connected_of_block_two_exits hconn (fun _ _ h => Or.inl h) hx'y'H.reachable hcut5
            have hHΔ : ∀ z : S, H.degree z ≤ 5 := fun z => by
              by_cases hzx : z = x'S
              · subst z
                have hnb : insert y' (G.neighborFinset x') = insert x ((H.neighborFinset x'S).image Subtype.val) := by
                  ext q; simp only [Finset.mem_insert, mem_neighborFinset, Finset.mem_image, Subtype.exists]
                  constructor
                  · rintro (hqy | hxq)
                    · subst q; exact Or.inr ⟨y', hy'S, Or.inr ⟨hx'y'S, rfl⟩, rfl⟩
                    · by_cases hqx : q = x
                      · exact Or.inl hqx
                      · have hqS : q ∈ S := by
                          by_contra hqn
                          have h1 := hcut5 q hqn x'S hxq.symm
                          simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hqn
                          rcases hqn with rfl | rfl | rfl | rfl | rfl
                          · rcases hNu' x' hxq.symm with h | h | h | h <;> simp [h] at hx'_out
                          · rcases hNv' x' hxq.symm with h | h | h | h <;> simp [h] at hx'_out
                          · rcases hNw' x' hxq.symm with h | h | h | h <;> simp [h] at hx'_out
                          · exact hqx rfl
                          · rcases hNy' x' hxq.symm with h | h | h | h | h
                            · exact hx'_out.1 h
                            · exact hx'_out.2.1 h
                            · exact hx'_out.2.2.1 h
                            · exact hx'_out.2.2.2.1 h
                            · exact hxy' h
                        exact Or.inr ⟨q, hqS, Or.inl hxq, rfl⟩
                  · rintro (rfl | ⟨q, _, hxqH, rfl⟩)
                    · exact Or.inr hxx'.symm
                    · rcases hxqH with hG | ⟨_, heq⟩
                      · exact Or.inr hG
                      · rcases Sym2.eq_iff.mp heq with ⟨_, r⟩ | ⟨l, _⟩
                        · exact Or.inl (congrArg Subtype.val r)
                        · exact absurd (congrArg Subtype.val l) hxy'
                have hc := congrArg Finset.card hnb
                rw [Finset.card_insert_of_notMem (by rw [mem_neighborFinset]; exact hx'y'_adj),
                  Finset.card_insert_of_notMem (by simp only [Finset.mem_image, not_exists, not_and]; exact fun q _ hq => q.2 (by simp [S, hq])),
                  Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hc
                have := hΔ x'; omega
              · by_cases hzy : z = y'S
                · subst z
                  have hnb : insert x' (G.neighborFinset y') = insert y ((H.neighborFinset y'S).image Subtype.val) := by
                    ext q; simp only [Finset.mem_insert, mem_neighborFinset, Finset.mem_image, Subtype.exists]
                    constructor
                    · rintro (hqx | hyq)
                      · subst q; exact Or.inr ⟨x', hx'S, Or.inr ⟨hx'y'S.symm, Sym2.eq_swap⟩, rfl⟩
                      · by_cases hqy : q = y
                        · exact Or.inl hqy
                        · have hqS : q ∈ S := by
                            by_contra hqn
                            simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hqn
                            rcases hqn with rfl | rfl | rfl | rfl | rfl
                            · rcases hNu' y' hyq.symm with h | h | h | h <;> simp [h] at hy'_out
                            · rcases hNv' y' hyq.symm with h | h | h | h <;> simp [h] at hy'_out
                            · rcases hNw' y' hyq.symm with h | h | h | h <;> simp [h] at hy'_out
                            · rcases hNx' y' hyq.symm with h | h | h | h | h
                              · exact hy'_out.1 h
                              · exact hy'_out.2.1 h
                              · exact hy'_out.2.2.1 h
                              · exact hy'_out.2.2.2.2 h
                              · exact hxy' h.symm
                            · exact hqy rfl
                          exact Or.inr ⟨q, hqS, Or.inl hyq, rfl⟩
                    · rintro (rfl | ⟨q, _, hyqH, rfl⟩)
                      · exact Or.inr hyy'.symm
                      · rcases hyqH with hG | ⟨_, heq⟩
                        · exact Or.inr hG
                        · rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨_, r⟩
                          · exact absurd (congrArg Subtype.val l) (Ne.symm hxy')
                          · exact Or.inl (congrArg Subtype.val r)
                  have hc := congrArg Finset.card hnb
                  rw [Finset.card_insert_of_notMem (by rw [mem_neighborFinset]; exact fun h => hx'y'_adj h.symm),
                    Finset.card_insert_of_notMem (by simp only [Finset.mem_image, not_exists, not_and]; exact fun q _ hq => q.2 (by simp [S, hq])),
                    Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hc
                  have := hΔ y'; omega
                · have hsub : (H.neighborFinset z).image Subtype.val ⊆ G.neighborFinset z.1 := by
                    intro q hq; rcases Finset.mem_image.mp hq with ⟨w', hw', rfl⟩
                    rcases (mem_neighborFinset H z w').mp hw' with hG | ⟨_, heq⟩
                    · exact (mem_neighborFinset G z.1 w'.1).mpr hG
                    · rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
                      · exact absurd l hzx
                      · exact absurd l hzy
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
                  exact hle.trans (hΔ z.1)
            obtain ⟨L', hL', hL'_exc, hL'_non⟩ := strongBP_of_ih_arb ih H (by rw [hScard, Fintype.card_fin]; omega) hHconn hHΔ
            obtain ⟨L, hL, hlen⟩ := hHlift L' hL'
            refine strongBP_of_le_half hL ?_
            rw [hlen, Fintype.card_fin]
            by_cases he : Erdos583.C3BPComponentAssembly.IsBPException H
            · have hc := card_of_isBPException he; have hl := hL'_exc he
              rw [hScard, Fintype.card_fin] at hc hl; omega
            · have hl := hL'_non he; rw [hScard, Fintype.card_fin] at hl; omega
  · -- **SUBCASE 3.1: `K₅ - e` BLOCK (`¬ G.Adj x y`)!**
    have hdeg_ge3 : ∀ {a : Fin n}, G.Adj a u → G.Adj a v → G.Adj a w → 3 ≤ G.degree a := by
      intro a hau hav haw
      have hsub : ({u, v, w} : Finset (Fin n)) ⊆ G.neighborFinset a := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl; exact hau; exact hav; exact haw
      have h3 : ({u, v, w} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hvw.ne]; simp [huv.ne, hwu.ne.symm]
      have hle := Finset.card_le_card hsub; rw [h3, card_neighborFinset_eq_degree] at hle; exact hle
    have hx_ge3 : 3 ≤ G.degree x := hdeg_ge3 hxu hxv hxw
    have hy_ge3 : 3 ≤ G.degree y := hdeg_ge3 hyu hyv hyw
    -- Neither `x` nor `y` can have degree 4 (that yields `HasC3 G` on `(u, x)` or `(u, y)`)!
    have hne4 : ∀ {a b : Fin n}, G.Adj a u → G.Adj a v → G.Adj a w → ¬G.Adj a b →
        G.neighborFinset u = {v, w, a, b} → G.degree a ≠ 4 := by
      intro a b hau hav haw hnab hNu_ab ha4
      have hsub : ({u, v, w} : Finset (Fin n)) ⊆ G.neighborFinset a := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl; exact hau; exact hav; exact haw
      have hc : (G.neighborFinset a \ {u, v, w}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, ha4,
          Finset.card_insert_of_notMem, Finset.card_pair hvw.ne]; simp [huv.ne, hwu.ne.symm]
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc
      have hm : z ∈ G.neighborFinset a \ {u, v, w} := by rw [hz_eq]; simp
      simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      have hbz : b ≠ z := fun h => hnab (h ▸ hm.1)
      have hNa : G.neighborFinset a = {u, v, w, z} := by
        have hu_eq := Finset.sdiff_union_of_subset hsub
        rw [hz_eq] at hu_eq; rw [← hu_eq]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
      exact hC3 ⟨u, a, v, w, b, z, hau.symm, hu4, ha4, hvw.ne, hbz,
        by rw [hNu_ab]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
           exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩,
        hNa⟩
    have hx_ne4 : G.degree x ≠ 4 := hne4 hxu hxv hxw hxy_adj hNu
    have hy_ne4 : G.degree y ≠ 4 := hne4 hyu hyv hyw (fun h => hxy_adj h.symm)
      (by rw [hNu]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
    -- Helper when one of `x, y` has degree 3 and the other has degree 5 (`bp_C5c_k5me_deg3_lift`):
    have hdeg3_case : ∀ {a b : Fin n}, G.Adj a u → G.Adj a v → G.Adj a w →
        G.Adj b u → G.Adj b v → G.Adj b w → a ≠ b → G.degree a = 3 → G.degree b = 5 →
        (∀ z, G.Adj u z → z = v ∨ z = w ∨ z = a ∨ z = b) →
        (∀ z, G.Adj v z → z = u ∨ z = w ∨ z = a ∨ z = b) →
        (∀ z, G.Adj w z → z = u ∨ z = v ∨ z = a ∨ z = b) →
        StrongBP G := by
      intro a b hau hav haw hbu hbv hbw hab ha3 hb5 hNu_ab hNv_ab hNw_ab
      obtain ⟨hScard, hK3_case, hHlift⟩ := bp_C5c_k5me_deg3_lift G huv hvw hwu hau hav haw hbu hbv hbw hab hu4 hv4 hw4 ha3
      let S : Set (Fin n) := ({u, v, w, a}ᶜ : Set (Fin n))
      let H : SimpleGraph S := G.induce S
      have hbS : b ∈ S := by simp [S, hbu.ne, hbv.ne, hbw.ne, hab.symm]
      have hNa : ∀ z, G.Adj a z → z = u ∨ z = v ∨ z = w := by
        have heq : G.neighborFinset a = {u, v, w} := by
          symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_neighborFinset_eq_degree, ha3, Finset.card_insert_of_notMem, Finset.card_pair hvw.ne]; simp [huv.ne, hwu.ne.symm])
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl; exact hau; exact hav; exact haw
        intro z hz; have hm : z ∈ ({u, v, w} : Finset (Fin n)) := heq ▸ (mem_neighborFinset G a z).mpr hz
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      have hcut : ∀ p : Fin n, p ∉ S → ∀ q : S, G.Adj p q.1 → q = ⟨b, hbS⟩ ∨ q = ⟨b, hbS⟩ := by
        intro p hp q hpq
        simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · rcases hNu_ab q.1 hpq with h | h | h | h
          · exact absurd (by simp [S, h]) q.2
          · exact absurd (by simp [S, h]) q.2
          · exact absurd (by simp [S, h]) q.2
          · exact Or.inl (Subtype.ext h)
        · rcases hNv_ab q.1 hpq with h | h | h | h
          · exact absurd (by simp [S, h]) q.2
          · exact absurd (by simp [S, h]) q.2
          · exact absurd (by simp [S, h]) q.2
          · exact Or.inl (Subtype.ext h)
        · rcases hNw_ab q.1 hpq with h | h | h | h
          · exact absurd (by simp [S, h]) q.2
          · exact absurd (by simp [S, h]) q.2
          · exact absurd (by simp [S, h]) q.2
          · exact Or.inl (Subtype.ext h)
        · rcases hNa q.1 hpq with h | h | h <;> exact absurd (by simp [S, h]) q.2
      have hHconn : H.Connected := connected_of_block_two_exits hconn (fun _ _ h => h) (SimpleGraph.Reachable.refl _) hcut
      have hdeg_b : H.degree ⟨b, hbS⟩ = 2 := by
        have hnb : G.neighborFinset b = insert u (insert v (insert w ((H.neighborFinset ⟨b, hbS⟩).image Subtype.val))) := by
          ext z; simp only [Finset.mem_insert, mem_neighborFinset, Finset.mem_image, Subtype.exists]
          constructor
          · intro hbz
            by_cases h1 : z = u; · exact Or.inl h1
            by_cases h2 : z = v; · exact Or.inr (Or.inl h2)
            by_cases h3 : z = w; · exact Or.inr (Or.inr (Or.inl h3))
            have h4 : z ≠ a := fun h => by subst h; rcases hNa b hbz.symm with rfl | rfl | rfl; exact hbu.ne rfl; exact hbv.ne rfl; exact hbw.ne rfl
            exact Or.inr (Or.inr (Or.inr ⟨z, by simp [S, h1, h2, h3, h4], hbz, rfl⟩))
          · rintro (rfl | rfl | rfl | ⟨z, _, hbz, rfl⟩); exact hbu; exact hbv; exact hbw; exact hbz
        have hc := congrArg Finset.card hnb
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]; exact ⟨huv.ne, hwu.ne.symm, fun q _ hq => q.2 (by simp [S, hq])⟩),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]; exact ⟨hvw.ne, fun q _ hq => q.2 (by simp [S, hq])⟩),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_image, not_exists, not_and]; exact fun q _ hq => q.2 (by simp [S, hq])),
          Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hb5] at hc
        omega
      by_cases hK3 : Erdos583.C2BPExceptionsAndC5.IsK3 H
      · obtain ⟨L, hL, hlen⟩ := hK3_case hK3
        refine strongBP_of_le_half hL ?_
        have hn7 : n = 7 := by have hc := hK3.1; rw [hScard, Fintype.card_fin] at hc; omega
        rw [Fintype.card_fin]; omega
      · have hH_not_exc : ¬ Erdos583.C3BPComponentAssembly.IsBPException H := fun he => by
          rcases he with h3 | h5 | h5e
          · exact hK3 ((isK3_c3_iff_c2 H).mp h3)
          · have h4 := (degree_ge_of_isBPException (Or.inr (Or.inl h5)) ⟨b, hbS⟩).2.1 h5
            rw [hdeg_b] at h4; omega
          · have h3 := (degree_ge_of_isBPException (Or.inr (Or.inr h5e)) ⟨b, hbS⟩).2.2.1 h5e
            rw [hdeg_b] at h3; omega
        have hHΔ : ∀ z : S, H.degree z ≤ 5 := fun z => by
          have hsub : (H.neighborFinset z).image Subtype.val ⊆ G.neighborFinset z.1 := by
            intro q hq; rcases Finset.mem_image.mp hq with ⟨w', hw', rfl⟩
            exact (mem_neighborFinset G z.1 w'.1).mpr ((mem_neighborFinset H z w').mp hw')
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
          exact hle.trans (hΔ z.1)
        obtain ⟨L', hL', _, hL'_non⟩ := strongBP_of_ih_arb ih H (by rw [hScard, Fintype.card_fin]; omega) hHconn hHΔ
        have hlen' := hL'_non hH_not_exc
        obtain ⟨L, hL, hlen⟩ := hHlift (by rw [hdeg_b]; omega) L' hL'
        refine strongBP_of_le_half hL ?_
        rw [hScard, Fintype.card_fin] at hlen'; rw [hlen, Fintype.card_fin]; omega
    by_cases hx3 : G.degree x = 3
    · have hy5 : G.degree y = 5 := by
        obtain ⟨z, hz_out, hxz | hyz⟩ := hex_out
        · exfalso
          have hsub : ({u, v, w, z} : Finset (Fin n)) ⊆ G.neighborFinset x := by
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl; exact hxu; exact hxv; exact hxw; exact hxz
          have h4 : ({u, v, w, z} : Finset (Fin n)).card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hz_out.2.2.1.symm]
            · simp [hvw.ne, hz_out.2.1.symm]
            · simp [huv.ne, hwu.ne.symm, hz_out.1.symm]
          have hle := Finset.card_le_card hsub; rw [h4, card_neighborFinset_eq_degree, hx3] at hle; omega
        · have hsub : ({u, v, w, z} : Finset (Fin n)) ⊆ G.neighborFinset y := by
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl; exact hyu; exact hyv; exact hyw; exact hyz
          have h4 : ({u, v, w, z} : Finset (Fin n)).card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hz_out.2.2.1.symm]
            · simp [hvw.ne, hz_out.2.1.symm]
            · simp [huv.ne, hwu.ne.symm, hz_out.1.symm]
          have hle := Finset.card_le_card hsub; rw [h4, card_neighborFinset_eq_degree] at hle
          have := hΔ y; omega
      exact hdeg3_case hxu hxv hxw hyu hyv hyw hxy hx3 hy5 hNu' hNv' hNw'
    · by_cases hy3 : G.degree y = 3
      · have hx5 : G.degree x = 5 := by have := hΔ x; omega
        exact hdeg3_case hyu hyv hyw hxu hxv hxw hxy.symm hy3 hx5
          (fun z hz => by rcases hNu' z hz with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)))
          (fun z hz => by rcases hNv' z hz with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)))
          (fun z hz => by rcases hNw' z hz with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)))
      · -- Both `deg x = 5` and `deg y = 5` → `bp_C5c_k5me_deg5_lift`!
        have hx5 : G.degree x = 5 := by have := hΔ x; omega
        have hy5 : G.degree y = 5 := by have := hΔ y; omega
        obtain ⟨hScard, hHdeg_x, hHlift⟩ :=
          bp_C5c_k5me_deg5_lift G huv hvw hwu hxu hxv hxw hyu hyv hyw hxy hxy_adj hu4 hv4 hw4 hx5
        let S : Set (Fin n) := ({u, v, w}ᶜ : Set (Fin n))
        have hxS : x ∈ S := by simp [S, hxu.ne, hxv.ne, hxw.ne]
        have hyS : y ∈ S := by simp [S, hyu.ne, hyv.ne, hyw.ne]
        let xS : S := ⟨x, hxS⟩
        let yS : S := ⟨y, hyS⟩
        let H : SimpleGraph S := bpAddVirtualEdge G S xS yS
        have hxyS : xS ≠ yS := fun h => hxy (congrArg Subtype.val h)
        have hxyH : H.Adj xS yS := Or.inr ⟨hxyS, rfl⟩
        have hcut3 : ∀ p : Fin n, p ∉ S → ∀ q : S, G.Adj p q.1 → q = xS ∨ q = yS := by
          intro p hp q hpq
          simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hp
          rcases hp with rfl | rfl | rfl
          · rcases hNu' q.1 hpq with h | h | h | h
            · exact absurd (by simp [S, h]) q.2
            · exact absurd (by simp [S, h]) q.2
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr (Subtype.ext h)
          · rcases hNv' q.1 hpq with h | h | h | h
            · exact absurd (by simp [S, h]) q.2
            · exact absurd (by simp [S, h]) q.2
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr (Subtype.ext h)
          · rcases hNw' q.1 hpq with h | h | h | h
            · exact absurd (by simp [S, h]) q.2
            · exact absurd (by simp [S, h]) q.2
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr (Subtype.ext h)
        have hHconn : H.Connected := connected_of_block_two_exits hconn (fun _ _ h => Or.inl h) hxyH.reachable hcut3
        have hHΔ : ∀ z : S, H.degree z ≤ 5 := fun z => by
          by_cases hzx : z = xS
          · subst z; rw [hHdeg_x]; omega
          · by_cases hzy : z = yS
            · subst z
              have hnb : insert x (G.neighborFinset y) = insert u (insert v (insert w ((H.neighborFinset yS).image Subtype.val))) := by
                ext q; simp only [Finset.mem_insert, mem_neighborFinset, Finset.mem_image, Subtype.exists]
                constructor
                · rintro (hqx | hyq)
                  · subst q; exact Or.inr (Or.inr (Or.inr ⟨x, hxS, Or.inr ⟨hxyS.symm, Sym2.eq_swap⟩, rfl⟩))
                  · by_cases h1 : q = u; · exact Or.inl h1
                    by_cases h2 : q = v; · exact Or.inr (Or.inl h2)
                    by_cases h3 : q = w; · exact Or.inr (Or.inr (Or.inl h3))
                    exact Or.inr (Or.inr (Or.inr ⟨q, by simp [S, h1, h2, h3], Or.inl hyq, rfl⟩))
                · rintro (rfl | rfl | rfl | ⟨q, _, hyqH, rfl⟩)
                  · exact Or.inr hyu
                  · exact Or.inr hyv
                  · exact Or.inr hyw
                  · rcases hyqH with hG | ⟨_, heq⟩
                    · exact Or.inr hG
                    · rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨_, r⟩
                      · exact absurd (congrArg Subtype.val l) hxy.symm
                      · exact Or.inl (congrArg Subtype.val r)
              have hc := congrArg Finset.card hnb
              rw [Finset.card_insert_of_notMem (by rw [mem_neighborFinset]; exact fun h => hxy_adj h.symm),
                Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]; exact ⟨huv.ne, hwu.ne.symm, fun q _ hq => q.2 (by simp [S, hq])⟩),
                Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]; exact ⟨hvw.ne, fun q _ hq => q.2 (by simp [S, hq])⟩),
                Finset.card_insert_of_notMem (by simp only [Finset.mem_image, not_exists, not_and]; exact fun q _ hq => q.2 (by simp [S, hq])),
                Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hy5] at hc
              omega
            · have hsub : (H.neighborFinset z).image Subtype.val ⊆ G.neighborFinset z.1 := by
                intro q hq; rcases Finset.mem_image.mp hq with ⟨w', hw', rfl⟩
                rcases (mem_neighborFinset H z w').mp hw' with hG | ⟨_, heq⟩
                · exact (mem_neighborFinset G z.1 w'.1).mpr hG
                · rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
                  · exact absurd l hzx
                  · exact absurd l hzy
              have hle := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
              exact hle.trans (hΔ z.1)
        obtain ⟨L', hL', hL'_exc, hL'_non⟩ := strongBP_of_ih_arb ih H (by rw [hScard, Fintype.card_fin]; omega) hHconn hHΔ
        obtain ⟨L, hL, hlen⟩ := hHlift L' hL'
        refine strongBP_of_le_half hL ?_
        rw [hlen, Fintype.card_fin]
        by_cases he : Erdos583.C3BPComponentAssembly.IsBPException H
        · have hc := card_of_isBPException he; have hl := hL'_exc he
          rw [hScard, Fintype.card_fin] at hc hl; omega
        · have hl := hL'_non he; rw [hScard, Fintype.card_fin] at hl; omega

/-! ## Section 4D: Complete `c5StepHyp_proved : C5StepHyp` -/

theorem c5StepHyp_proved : C5StepHyp := by
  intro n G _ hconn hΔ h6 _ _ hC3 hC5 ih
  rcases hC5 with ⟨u, v, w, huv, hvw, hwu, hu4, hv4, hw2⟩ | ⟨hC4, ⟨u, v, w, huv, hvw, hwu, hu4, hv24, hw24⟩⟩
  · -- `HasC5Deg2 G`: triangle `(u, v, w)` with `deg u = 4, deg v = 4, deg w = 2` → swap `v, w`!
    exact c5_deg2_step G hconn hΔ h6 hC3 hwu.symm hvw.symm huv.symm hu4 hw2 (Or.inr hv4) ih
  · -- `¬ HasC4 G ∧ HasC5 G`:
    rcases hv24 with hv2 | hv4
    · exact c5_deg2_step G hconn hΔ h6 hC3 huv hvw hwu hu4 hv2 hw24 ih
    · rcases hw24 with hw2 | hw4
      · exact c5_deg2_step G hconn hΔ h6 hC3 hwu.symm hvw.symm huv.symm hu4 hw2 (Or.inr hv4) ih
      · exact c5_444_step G hconn hΔ h6 hC3 hC4 huv hvw hwu hu4 hv4 hw4 ih

/-! ## Section 5: Unconditional Landmark Theorems (Bonamy–Perrett 2019, `Δ ≤ 5`) -/

/-- **Bonamy–Perrett (2019) Strong Floor Theorem (`bonamy_perrett_2019_strong`):**
EVERY connected finite simple graph `G` with `∀ v, G.degree v ≤ 5` decomposes into
`≤ ⌊|V|/2⌋` edge-disjoint pure simple paths, EXCEPT when `G ∈ {K₃, K₅, K₅ - e}`
(which decompose into `⌈|V|/2⌉` pure simple paths)!
100% unconditional, zero-hypothesis, zero-`sorry`, strictly `[propext, Classical.choice, Quot.sound]`. -/
theorem bonamy_perrett_2019_strong {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v : V, G.degree v ≤ 5) :
    StrongBP G :=
  bonamy_perrett_2019_strong_of_C5_and_exceptions
    baseLeFiveHyp_proved endAvoidHyp_proved subdivK5meHyp_proved c3SingleExcHyp_proved c5StepHyp_proved
    G hconn hΔ

/-- **Gallai's Conjecture (1966) / Erdős #583 for ALL `Δ(G) ≤ 5` (`erdos_583_of_max_deg_le_five`):**
EVERY connected finite simple graph `G` with `∀ v, G.degree v ≤ 5` decomposes into
`≤ ⌈|V|/2⌉` edge-disjoint pure simple paths!
100% unconditional, zero-hypothesis, zero-`sorry`, strictly `[propext, Classical.choice, Quot.sound]`. -/
theorem erdos_583_of_max_deg_le_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v : V, G.degree v ≤ 5) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2 :=
  erdos_583_of_max_deg_le_five_of_C5_and_exceptions
    baseLeFiveHyp_proved endAvoidHyp_proved subdivK5meHyp_proved c3SingleExcHyp_proved c5StepHyp_proved
    G hconn hΔ

end Erdos583.BonamyPerrett2019
