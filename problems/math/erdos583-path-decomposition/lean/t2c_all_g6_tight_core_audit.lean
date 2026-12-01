import T2AllG6TightCore

/-!
# Standalone Axiom & Signature Audit for `T2AllG6TightCore.olean`
Confirms that every exported theorem in `Erdos583.T2AllG6TightCore` depends
strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`
with zero `sorry`, zero custom `axiom`, and zero `native_decide`.
-/

#print axioms Erdos583.T2AllG6TightCore.minimal_no_path_cycle_shorten
#print axioms Erdos583.T2AllG6TightCore.cycle_path_first_hit_posa
#print axioms Erdos583.T2AllG6TightCore.minimal_no_S4_first_hit
#print axioms Erdos583.T2AllG6TightCore.pc_split_triangle
#print axioms Erdos583.T2AllG6TightCore.minimal_no_triangle_touch
#print axioms Erdos583.T2AllG6TightCore.minimal_no_triangle_in_connected
#print axioms Erdos583.T2AllG6TightCore.cycle_path_gap_chord_shorten
#print axioms Erdos583.T2AllG6TightCore.minimal_no_gap_chord
#print axioms Erdos583.T2AllG6TightCore.erdos_583_of_g_le_six_pendant_to_VE
#print axioms Erdos583.T2AllG6TightCore.erdos_583_of_K6MinusEEven_deg3_odd_in_deg5
#print axioms Erdos583.T2AllG6TightCore.erdos_583_of_K6Even_deg6_nonuniv
#print axioms Erdos583.T2AllG6TightCore.erdos_583_of_K6Even_deg6_odd_deg_le5
#print axioms Erdos583.T2AllG6TightCore.erdos_583_of_g_le_six_card_eight_twoConnected
#print axioms Erdos583.T2AllG6TightCore.pcSplitHyp_of_tightCore
#print axioms Erdos583.T2AllG6TightCore.ccSplitHyp_of_tightCore
#print axioms Erdos583.T2AllG6TightCore.erdos_583_of_g_le_six_tight_core
