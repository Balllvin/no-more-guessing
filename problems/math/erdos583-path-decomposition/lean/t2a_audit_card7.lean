import T2Card7PTree

/-!
# Kernel Axiom Audit for `T2Card7PTree` (Milestone 2)

Verifies ZERO-HYPOTHESIS `pTree_of_card_seven` and `pTree_of_card_le_seven`
depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

#check @Erdos583.T2Card7PTree.halfClean_of_connected_card_ge_six_deg_le_five
#check @Erdos583.T2Card7PTree.pTree_of_card_seven
#check @Erdos583.T2Card7PTree.pTree_of_card_le_seven

#print axioms Erdos583.T2Card7PTree.halfClean_of_connected_card_ge_six_deg_le_five
#print axioms Erdos583.T2Card7PTree.pTree_of_card_seven
#print axioms Erdos583.T2Card7PTree.pTree_of_card_le_seven
