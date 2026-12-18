import AssemblyP1.Noisy5BLGuardRAM27

/-!
# Concrete instance for the q34 endpoints (review of #506 q34)

This file inhabits the hypotheses of the new q34 endpoints at concrete
small values, so the review can check that they are not vacuous:

* the strong gate at `L = 2`, `u = 3`, `n = 10^7 * 2 * 7 = 140000000`
  (`review_gate`), with the exact threshold shown by
  `review_gate_threshold`;
* `gateSmall_at_u34_of_gate` at that gate (`review_gateSmall`);
* `GateFacts` at the same values (`review_gateFacts`), hence
  `exists_scratchBelowLayoutW` is inhabited (`review_layout`);
* `SBw_add_lt_width` at `k = 16`, the highest `GuardIn20` scratch offset
  (`review_SBw_add_16`).

All evaluations are on numerals (a gate comparison and a short `Nat.log`);
no large `Finset` cardinality or `List.ofFn` is evaluated.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM26

open CleanRAMArithmetic (width)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardQ7 (gateSmall)
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw SBw_add_lt_width ScratchBelowLayoutW
  exists_scratchBelowLayoutW)

/-- The concrete strong gate: `10^7 * 2 * (3 + 1 + 3) = 140000000`. -/
theorem review_gate : gate 2 3 140000000 = true := by decide

/-- One read below the threshold the gate fails, so the previous instance is
exact, not slack. -/
theorem review_gate_threshold : gate 2 3 139999999 = false := by decide

/-- `gateSmall_at_u34_of_gate` at the concrete gate. -/
theorem review_gateSmall : gateSmall 2 (3 + 34) 140000000 = true :=
  gateSmall_at_u34_of_gate review_gate (by norm_num)

/-- `GateFacts` at the same concrete values, derived from the gate. -/
theorem review_gateFacts : GateFacts 140000000 2 3 :=
  GateFacts.of_gate review_gate (by norm_num) (by norm_num)

/-- `exists_scratchBelowLayoutW` is inhabited at concrete admissible
`n = 140000000`, `L = 2`, `u = 3`. -/
theorem review_layout :
    ∃ bndBase rb gb cb qbase gBase,
      ScratchBelowLayoutW 140000000 2 3 bndBase rb gb cb qbase gBase :=
  exists_scratchBelowLayoutW review_gateFacts

/-- The repaired width fact covers `SBw + 16`, the highest `GuardIn20`
scratch cell (`hMemL`). -/
theorem review_SBw_add_16 : SBw 2 3 + 16 < 2 ^ width 2 3 :=
  SBw_add_lt_width 2 3 16 (by norm_num)

end AssemblyP1.Noisy5BLGuardRAM26
