import T2ChuFanLiu2021

/-!
# Axiom Audit for `T2ChuFanLiu2021.olean`

Verifies that EVERY exported theorem across Sections 1–5 of `Erdos583.T2ChuFanLiu2021`
depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

-- Section 1 (`C3_K23`)
#print axioms Erdos583.T2ChuFanLiu2021.bpC3K23Graph_degree_bounds
#print axioms Erdos583.T2ChuFanLiu2021.bpC3K23Graph_isV6Indep
#print axioms Erdos583.T2ChuFanLiu2021.bp_C3_K23_lift

-- Section 2 (`C4_4w4` + Zero-Exception `C₄` Splice)
#print axioms Erdos583.T2ChuFanLiu2021.bpC4_4w4Graph_degree_eq
#print axioms Erdos583.T2ChuFanLiu2021.bpC4_4w4Graph_isV6Indep
#print axioms Erdos583.T2ChuFanLiu2021.bp_C4_4w4_lift_distinct
#print axioms Erdos583.T2ChuFanLiu2021.splice_C4_into_path_avoiding_one
#print axioms Erdos583.T2ChuFanLiu2021.bp_C4_4w4_lift_C4_splice

-- Section 3 (`del_deg6_deg4_allEven_lift`)
#print axioms Erdos583.T2ChuFanLiu2021.del_deg6_deg4_allEven_lift
#print axioms Erdos583.T2ChuFanLiu2021.delDeg6Deg4Graph_isV6Indep
#print axioms Erdos583.T2ChuFanLiu2021.del_deg6_deg4_allEven_lift_induce

-- Section 4 (`C3H2Deg6Lifts` `v₀ ∈ B₀` Closures & Universal ALL-`Δ` `a = 1` `P₁`-Split)
#print axioms Erdos583.T2ChuFanLiu2021.halfClean_deg6_inB0_k3_oddB0'
#print axioms Erdos583.T2ChuFanLiu2021.halfClean_deg6_inB0_even_card
#print axioms Erdos583.T2ChuFanLiu2021.ec0_deg6_a1_split_piece
#print axioms Erdos583.T2ChuFanLiu2021.ec0_deg6_a1_split_lift
#print axioms Erdos583.T2ChuFanLiu2021.halfClean_deg6_inB0_ec0_le1

-- Section 5 (`StrongBP` Component Assembly & Master Route-B Chu–Fan–Liu Reduction)
#print axioms Erdos583.T2ChuFanLiu2021.isV6Indep_induce
#print axioms Erdos583.T2ChuFanLiu2021.isV6Indep_of_iso
#print axioms Erdos583.T2ChuFanLiu2021.balancedComponents_of_no_exc
#print axioms Erdos583.T2ChuFanLiu2021.decomp_floor_of_components_balanced
#print axioms Erdos583.T2ChuFanLiu2021.strongBP_of_reducible_GE
#print axioms Erdos583.T2ChuFanLiu2021.strongBP_of_maxDeg_le5
#print axioms Erdos583.T2ChuFanLiu2021.strongBP_of_C3_K23
#print axioms Erdos583.T2ChuFanLiu2021.strongBP_of_C4_4w4_distinct
#print axioms Erdos583.T2ChuFanLiu2021.strongBP_of_C4_4w4_C4_splice
#print axioms Erdos583.T2ChuFanLiu2021.strongBP_of_del_deg6_deg4_allEven
#print axioms Erdos583.T2ChuFanLiu2021.strongBP_of_isV6Indep_fin_of_remaining
#print axioms Erdos583.T2ChuFanLiu2021.strongBP_of_isV6Indep_of_remaining
#print axioms Erdos583.T2ChuFanLiu2021.erdos_583_of_isV6Indep_of_remaining
