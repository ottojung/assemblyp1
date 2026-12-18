import AssemblyP1.Noisy5BLGuardRAM25

/-!
# Review instance for the q32/q33 hypotheses (#506, E43)

Small, kernel-checked instances showing that the new hypothesis bundles are not
vacuous, at concrete admissible parameters:

* `GateFacts 84000000 2 40` from the weak gate `gateSmall` (q32/q33
  `GateFacts.of_gateSmall`), and `GateFacts 782000000 17 40` at `L = 17`;
* a `ScratchBelowLayout` at both parameter sets (q33
  `exists_scratchBelowLayout`), in the scratch-below direction.

The witnesses of the layout are existential on purpose: the numerals involve
`SB = 2 ^ 100`, and evaluating them is not needed for the point (the fields
are checked inside the theorem).  No large `Finset` cardinality or
`List.ofFn` is evaluated.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace AssemblyP1.Noisy5BLGuardRAM24ReviewInstance

open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardRAM24 (ScratchBelowLayout exists_scratchBelowLayout)

/-- The weak gate at `L = 2`, `u = 40`, `n = 84000000 = 10^6 * 2 * (40 + 1 + 1)`. -/
theorem gateSmall_two : AssemblyP1.Noisy5BLGuardQ7.gateSmall 2 40 84000000 = true := by
  decide

/-- The weak gate at `L = 17`, `u = 40`,
`n = 782000000 = 10^6 * 17 * (40 + 5 + 1)`. -/
theorem gateSmall_seventeen : AssemblyP1.Noisy5BLGuardQ7.gateSmall 17 40 782000000 = true := by
  decide

/-- `GateFacts` at a concrete small instance, from the weak gate. -/
theorem gateFacts_two : GateFacts 84000000 2 40 :=
  AssemblyP1.Noisy5BLGuardRAM24.GateFacts.of_gateSmall gateSmall_two
    (by norm_num) (by norm_num)

/-- `GateFacts` at `L = 17`, the largest small-`L` value of the `(S)` branch. -/
theorem gateFacts_seventeen : GateFacts 782000000 17 40 :=
  AssemblyP1.Noisy5BLGuardRAM24.GateFacts.of_gateSmall gateSmall_seventeen
    (by norm_num) (by norm_num)

/-- A `ScratchBelowLayout` at `n = 84000000`, `L = 2`, `u = 40`: the
scratch-below direction is inhabited, not only consistent on paper. -/
theorem scratchBelowLayout_two :
    ∃ bndBase rb gb cb qbase gBase : ℕ,
      ScratchBelowLayout 84000000 2 40 bndBase rb gb cb qbase gBase :=
  exists_scratchBelowLayout gateFacts_two

/-- A `ScratchBelowLayout` at `L = 17`. -/
theorem scratchBelowLayout_seventeen :
    ∃ bndBase rb gb cb qbase gBase : ℕ,
      ScratchBelowLayout 782000000 17 40 bndBase rb gb cb qbase gBase :=
  exists_scratchBelowLayout gateFacts_seventeen

end AssemblyP1.Noisy5BLGuardRAM24ReviewInstance
