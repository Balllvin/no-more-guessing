import C6R2Check

/-! Exact `tools/check.sh` statement guard + axiom audit for `OMA.R_Erdos583_erdos_583_R2.main`. -/

example : _root_.OMA.R_Erdos583_erdos_583_R2.H1 → _root_.OMA.R_Erdos583_erdos_583_R2.H2 →
    type_of% @_root_.Erdos583.erdos_583 :=
  _root_.OMA.R_Erdos583_erdos_583_R2.main

#print axioms OMA.R_Erdos583_erdos_583_R2.main
