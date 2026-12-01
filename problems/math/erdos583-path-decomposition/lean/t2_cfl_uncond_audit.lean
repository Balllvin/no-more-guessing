import T2ChuFanLiu2021Uncond

/-!
# Axiom Audit for `T2ChuFanLiu2021Uncond.olean`

Verifies that EVERY exported theorem across Sections 1–5 of `Erdos583.T2ChuFanLiu2021Uncond`
depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

-- Section 1: Zero-Edge-Addition Two-Vertex Deletion Lifts
#print axioms Erdos583.T2ChuFanLiu2021Uncond.del_pair_common_even_nbrs_lift
#print axioms Erdos583.T2ChuFanLiu2021Uncond.del_pair_adj_even_nbrs_lift
#print axioms Erdos583.T2ChuFanLiu2021Uncond.del_4w4_tri_edge_lift
#print axioms Erdos583.T2ChuFanLiu2021Uncond.isV6Indep_deleteEdges
#print axioms Erdos583.T2ChuFanLiu2021Uncond.del_pair_common_even_nbrs_lift_induce
#print axioms Erdos583.T2ChuFanLiu2021Uncond.del_pair_adj_even_nbrs_lift_induce
#print axioms Erdos583.T2ChuFanLiu2021Uncond.del_4w4_tri_edge_lift_induce

-- Section 2: Zero-Exception Degree-2 Triangle, `C₄`, and `K₂,₂` Lifts
#print axioms Erdos583.T2ChuFanLiu2021Uncond.addOneEdgeGraph_isV6Indep_of_adj_both_and_one
#print axioms Erdos583.T2ChuFanLiu2021Uncond.addOneEdgeGraph_isV6Indep_of_adj_each_not_both6
#print axioms Erdos583.T2ChuFanLiu2021Uncond.subdivide_pathList_two
#print axioms Erdos583.T2ChuFanLiu2021Uncond.tri22d_lift
#print axioms Erdos583.T2ChuFanLiu2021Uncond.tri24d_lift_adj
#print axioms Erdos583.T2ChuFanLiu2021Uncond.tri24d_lift_nonadj
#print axioms Erdos583.T2ChuFanLiu2021Uncond.del_2deg2_C4_lift
#print axioms Erdos583.T2ChuFanLiu2021Uncond.del_2_4_K22_lift

-- Section 3: Degree-4 Edge Super-Lifts & `IsV6Indep` Closures
#print axioms Erdos583.T2ChuFanLiu2021Uncond.bpC3Graph_isV6Indep
#print axioms Erdos583.T2ChuFanLiu2021Uncond.bp_C4_cross_lift
#print axioms Erdos583.T2ChuFanLiu2021Uncond.twin4TwoEdgesGraph_isV6Indep
#print axioms Erdos583.T2ChuFanLiu2021Uncond.twin4_nonK5_lift_twoNonEdges
#print axioms Erdos583.T2ChuFanLiu2021Uncond.twin4_nonK5_lift_oneNonEdge
#print axioms Erdos583.T2ChuFanLiu2021Uncond.bp_C4_C3_splice_lift

-- Section 4: Generalized Ordered-Matching Engine & Shortest-Cycle Dichotomy (ALL `Δ`!)
#print axioms Erdos583.T2ChuFanLiu2021Uncond.isOrderMatchReducible_of_isDeg2Reducible
#print axioms Erdos583.T2ChuFanLiu2021Uncond.clean_gallai_of_orderMatchReducible_GE
#print axioms Erdos583.T2ChuFanLiu2021Uncond.strongBP_of_orderMatchReducible_GE
#print axioms Erdos583.T2ChuFanLiu2021Uncond.erdos_583_of_orderMatchReducible_GE
#print axioms Erdos583.T2ChuFanLiu2021Uncond.shortest_cycle_chordless
#print axioms Erdos583.T2ChuFanLiu2021Uncond.shortest_cycle_common_outside_nbr
#print axioms Erdos583.T2ChuFanLiu2021Uncond.shortest_cycle_deg3_matching_or_K23

-- Section 5: Master Upgraded Chu–Fan–Liu (2021) Strong-Induction Assembly
#print axioms Erdos583.T2ChuFanLiu2021Uncond.strongBP_of_twoVertex_subtype_lift
#print axioms Erdos583.T2ChuFanLiu2021Uncond.strongBP_of_twoVertex_set_lift
#print axioms Erdos583.T2ChuFanLiu2021Uncond.hasCFLFullReduction_of_hasCFLReduction
#print axioms Erdos583.T2ChuFanLiu2021Uncond.strongBP_of_isV6Indep_full_fin_of_remaining
#print axioms Erdos583.T2ChuFanLiu2021Uncond.strongBP_of_isV6Indep_full_of_remaining
#print axioms Erdos583.T2ChuFanLiu2021Uncond.erdos_583_of_isV6Indep_full_of_remaining
