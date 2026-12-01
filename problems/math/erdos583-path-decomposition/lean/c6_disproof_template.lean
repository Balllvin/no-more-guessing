import C6Api

/-!
# Erdős Problem 583 — Finite Counterexample Disproof Template (Coworker 6)

If Coworkers 1/2/3/5 discover a connected counterexample `G : SimpleGraph (Fin n)` requiring
strictly more than `⌈n / 2⌉ = (n + 1) / 2` edge-disjoint simple paths, this template immediately
converts a proof of `G.Connected` + `¬ HasPathDecomp G ((n + 1) / 2)` into:

  `theorem OMA.disproof : ¬ (type_of% @Erdos583.erdos_583)`

Handles arbitrary universe level `u` of `Erdos583.erdos_583` automatically via `ULift (Fin n)`!
Zero `sorry`, zero `native_decide`, standard axioms only.
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api

namespace Erdos583.C6Disproof

/-- Existence of a decomposition of `G` into at most `k` edge-disjoint simple paths. -/
def HasPathDecomp {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph,
    (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
    IsDecomposition G D ∧
    D.card ≤ k

/-- Master universe-polymorphic disproof bridge: any connected finite graph `G : SimpleGraph (Fin n)`
with no decomposition into `≤ (n + 1) / 2` simple paths refutes `Erdos583.erdos_583` at ANY
universe level. -/
theorem disproof_of_finite_counterexample
    (n : ℕ) (G : SimpleGraph (Fin n))
    (hconn : G.Connected)
    (hno : ¬ HasPathDecomp G ((n + 1) / 2)) :
    ¬ (type_of% @Erdos583.erdos_583) := by
  classical
  intro hconj
  let G' : SimpleGraph (ULift (Fin n)) := G.comap ULift.down
  let iso : G ≃g G' :=
    { toEquiv := Equiv.ulift.symm
      map_rel_iff' := by intro a b; rfl }
  have hconn' : G'.Connected := hconn.map iso.toHom iso.surjective
  obtain ⟨D', hP', hDec', hCard'⟩ := hconj G' hconn'
  rw [Fintype.card_ulift, Fintype.card_fin, ceil_div_two_eq] at hCard'
  refine hno ⟨D'.image (Subgraph.map iso.symm.toHom), ?_, ?_, ?_⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨H', hH', rfl⟩
    exact IsPathSubgraph.map_of_injective iso.symm.toHom iso.symm.injective (hP' H' hH')
  · exact isDecomposition_map_iso iso.symm hDec'
  · exact le_trans Finset.card_image_le hCard'

/-- Edge-set list formulation (useful when refuting via a bitmask/SAT/branch-and-bound certificate
checked in Lean's kernel with `decide`). -/
def IsPathEdgeSet {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.edgeSet = E

lemma hasPathDecomp_iff_exists_finset_edgeSets {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    HasPathDecomp G k →
    ∃ (L : List (Set (Sym2 V))),
      L.length ≤ k ∧
      (∀ E ∈ L, IsPathEdgeSet G E) ∧
      L.Pairwise Disjoint ∧
      (⋃ E ∈ L, E) = G.edgeSet := by
  rintro ⟨D, hP, ⟨hdisj, hunion⟩, hCard⟩
  classical
  refine ⟨D.toList.map (fun H => H.edgeSet), ?_, ?_, ?_, ?_⟩
  · simpa [Finset.length_toList] using hCard
  · intro E hE
    rcases List.mem_map.mp hE with ⟨H, hHD, rfl⟩
    rcases hP H (Finset.mem_toList.mp hHD) with ⟨u, v, p, hp, rfl⟩
    exact ⟨u, v, p, hp, (Walk.edgeSet_toSubgraph p).symm⟩
  · rw [List.pairwise_map]
    exact (Finset.nodup_toList D).imp_of_mem fun {H₁ H₂} h1 h2 hne =>
      hdisj (Finset.mem_toList.mp h1) (Finset.mem_toList.mp h2) hne
  · rw [← hunion]
    ext e
    simp only [Set.mem_iUnion, List.mem_map, Finset.mem_toList, exists_prop]
    constructor
    · rintro ⟨_, ⟨H, hH, rfl⟩, he⟩; exact ⟨H, hH, he⟩
    · rintro ⟨H, hH, he⟩; exact ⟨H.edgeSet, ⟨H, hH, rfl⟩, he⟩

end Erdos583.C6Disproof
