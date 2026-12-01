import Erdos583R2H1Final
import C6R2Check

/-!
# Historic Kernel Audit for `Erdos583R2H1Final`

Verifies:
1. Exact signature of `Erdos583.R2H1Final.erdos_583_R2_H1` (`PTree B` for ALL 2-connected `Δ ≤ 5`).
2. Definitional equality of `Erdos583.R2H1Final.erdos_583_R2_H1_unbundled` with
   `_root_.OMA.R_Erdos583_erdos_583_R2.H1` (PR `#134240` child goal `H1`).
3. Direct application into `_root_.OMA.R_Erdos583_erdos_583_R2.main`, reducing FULL
   `Erdos583.erdos_583` solely to `_root_.OMA.R_Erdos583_erdos_583_R2.H2`!
4. `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.
-/

#check @Erdos583.R2H1Final.hcC5444StepHyp_proved
#check @Erdos583.R2H1Final.erdos_583_R2_H1
#check @Erdos583.R2H1Final.erdos_583_R2_H1_unbundled

/-- Exact `tools/check.sh` guard: `erdos_583_R2_H1_unbundled` definitionally solves `H1`! -/
theorem exact_H1_guard : _root_.OMA.R_Erdos583_erdos_583_R2.H1 :=
  Erdos583.R2H1Final.erdos_583_R2_H1_unbundled

/-- Direct plug-in into `R2.main`: FULL `Erdos583.erdos_583` now depends ONLY on `H2` (`Δ ≥ 6`)! -/
theorem erdos_583_of_H2_only :
    _root_.OMA.R_Erdos583_erdos_583_R2.H2 → type_of% @_root_.Erdos583.erdos_583 :=
  _root_.OMA.R_Erdos583_erdos_583_R2.main exact_H1_guard

#print axioms Erdos583.R2H1Final.hcC5444StepHyp_proved
#print axioms Erdos583.R2H1Final.erdos_583_R2_H1
#print axioms Erdos583.R2H1Final.erdos_583_R2_H1_unbundled
#print axioms exact_H1_guard
#print axioms erdos_583_of_H2_only
