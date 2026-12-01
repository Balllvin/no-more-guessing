import C1HCBase
import C1HCC3
import C1HCC5Deg2
import C1HCC5444

/-!
# `C1HalfCleanC3AndC5`: Complete `HalfCleanExc` Base Cases + `C3` + `C5_deg2` + `C5_444` Lifts

Complements Coworker 5's `C5HalfCleanCore.olean` to seal FULL `Erdos583.erdos_583.R2.H1`
(`∀ B, IsTwoConnected B → Δ(B) ≤ 5 → PTree B`) with 0 `sorry` and strictly standard axioms!

## Exported Master Theorems (re-exported in `Erdos583.C1HalfCleanC3AndC5`)
1. `halfCleanExc_of_isExcGraph`: `HalfCleanExc` for `K₃`, `K₅`, and `K₅ - e`.
2. `halfCleanExc_of_card_le_five`: `HalfCleanExc` for ALL connected graphs with `|V| ≤ 5` and `Δ ≤ 5`.
3. `halfCleanExc_disconn`: disconnected `HalfCleanExc` lift across connected components.
4. `halfClean_C3_lift`: full `C3` (4-4-2 triangle) lift under `NoRule2`, `Δ ≤ 5`, `|V| ≥ 6`.
5. `halfClean_C5_deg2_lift`: full `C5_deg2` (4-4-4 triangle with a degree-2/3-split outside neighbor) lift
   under `NoRule2`, `¬HasC3`, `Δ ≤ 5`, `|V| ≥ 6` (all 6 subcases: `5A`, `5B.1`, `H_tri`, `K₄`, `sh1_add`, `sh1_del`).
6. `c5_444_forces_K5_or_K5me`: `¬HasC3 ∧ ¬HasC4` forces any 4-4-4 triangle into `K₅` or `K₅ - e`.
7. `halfClean_C5_444_lift`: full `C5_444` lift under `NoRule2`, `¬HasC3`, `¬HasC4`, `Δ ≤ 5`, `|V| ≥ 6`
   (covering `K₅ - e` cut & 2-conn including Gap #1 `Q`-split, and `K₅` 1-out, 2-out add, 2-out same,
   2-out del including `|V| = 7`, Gap #2 2-`exc_full`, and 4-piece Book surgery!).
-/

namespace Erdos583.C1HalfCleanC3AndC5

export Erdos583.C1HCBase
  (IsK5 IsK5MinusE IsExcGraph HalfCleanAt HalfCleanExc NoRule2 IsExcFullComp
   halfClean_implies_halfCleanExc hasCleanPair_implies_halfCleanExc
   K3_clean_decomp K3_ec2_decomp K5_clean_decomp
   K5MinusE_clean_decomp1 K5MinusE_clean_decomp2 K5MinusE_ec3_decomp
   halfCleanExc_of_isExcGraph halfCleanExc_of_card_le_five halfCleanExc_disconn)

export Erdos583.C1HCC3
  (halfClean_C3_lift)

export Erdos583.C1HCC5
  (halfClean_C5_deg2_lift
   c5_444_forces_K5_or_K5me
   halfClean_C5_444_K5me_cut halfClean_C5_444_K5me_2conn
   halfClean_C5_444_K5_1out halfClean_C5_444_K5_2out_add
   halfClean_C5_444_K5_2out_same halfClean_C5_444_K5_2out_del
   halfClean_C5_444_lift)

end Erdos583.C1HalfCleanC3AndC5
