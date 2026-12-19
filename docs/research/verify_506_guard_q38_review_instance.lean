import AssemblyP1.Noisy5BLGuardRAM32

/-!
# Concrete instance for the q38 review (#506 milestone 3, exactly
`epsilon = 1/20`, E43)

This file inhabits the hypotheses of the new q38 endpoints at concrete
values, so the review can check that they are not vacuous:

* the strong gate at `L = 2`, `u = 3`, `n = 10^7 * 2 * 7 = 140000000`
  (`review_gate`), hence `GateFacts 140000000 2 3` (`review_gateFacts`);
* `exists_guardIn20W` at those values, `B2 = 0`, the constant-zero genome
  read and the constant-zero read family (`review_exists`);
* `exists_guardIn20W_small` at the same values with the small branch's
  exact `B2 = 2 * 56^(L-1) = 112` (`review_exists_small`).

All evaluations are on numerals (a gate comparison and a short `Nat.log`);
no large `Finset` cardinality or `List.ofFn` is evaluated.

This file is documentation-level verification (not part of the library
glob); check it with
`lake env lean docs/research/verify_506_guard_q38_review_instance.lean`.

No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque` or
`extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM32

open CleanRAMArithmetic (width)
open CleanRAMMachine (State)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn)
open AssemblyP1.Noisy5BLGuardRAM30 (GuardIn20W)
open AssemblyP1.ResearchQuestions (DNARead)

/-- The concrete strong gate: `10^7 * 2 * (3 + 1 + 3) = 140000000`. -/
theorem review_gate : gate 2 3 140000000 = true := by decide

/-- `GateFacts` at the same concrete values, derived from the gate. -/
theorem review_gateFacts : GateFacts 140000000 2 3 :=
  GateFacts.of_gate review_gate (by norm_num) (by norm_num)

/-- The constant-zero genome read of length `2`. -/
def reviewG : DNARead 2 := fun _ => 0

/-- The constant-zero family of `140000000` reads of length `2`. -/
def reviewRR : Fin 140000000 → DNARead 2 := fun _ _ => 0

/-- `exists_guardIn20W` is inhabited at concrete admissible
`n = 140000000`, `L = 2`, `u = 3`, `B2 = 0`. -/
theorem review_exists :
    ∃ (st : State (width 140000000 2))
      (rb gb cb gBase qbase bndBase : ℕ),
      GuardIn20W st 2 140000000 3 0 rb gb cb gBase qbase bndBase reviewG
        reviewRR ∧
      SupIn st 2 140000000 3 0 rb gb reviewG reviewRR :=
  exists_guardIn20W review_gateFacts (by norm_num) 0 (by positivity)
    reviewG reviewRR

/-- `exists_guardIn20W_small` is inhabited at the same values with the small
branch's exact `B2 = 2 * 56^(L-1) = 112`. -/
theorem review_exists_small :
    ∃ (st : State (width 140000000 2))
      (rb gb cb gBase qbase bndBase : ℕ),
      GuardIn20W st 2 140000000 3 (2 * 56 ^ (2 - 1)) rb gb cb gBase qbase
        bndBase reviewG reviewRR ∧
      SupIn st 2 140000000 3 (2 * 56 ^ (2 - 1)) rb gb reviewG reviewRR :=
  exists_guardIn20W_small review_gateFacts (by norm_num) (by norm_num)
    reviewG reviewRR

end AssemblyP1.Noisy5BLGuardRAM32
