import AssemblyP1.Noisy5BLGuardRAM41

/-!
# Review instance for the q47 endpoints (#506 milestone 3, E43)

This file inhabits the hypotheses of the new endpoint
`AssemblyP1.Noisy5BLGuardRAM41.b2Code_runs_small` at concrete small values
(`n = 2`, `L = 2`): a concrete `State (width 2 2)` whose register `rL` holds
`2`.  Applying the endpoint then gives its conclusion at those values, so
the hypotheses are not vacuous.  Nothing here evaluates a large `Finset`
cardinality or `List.ofFn`; the state is a plain function.

It is a review artifact, not part of the library (`AssemblyP1.lean` does not
import it).
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM42Review

open CleanRAMArithmetic
open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM14 (rL)
open AssemblyP1.Noisy5BLGuardRAM15 (width_ge_128 memVal)
open AssemblyP1.Noisy5BLGuardRAM41 (b2Code b2Code_runs_small rAccB)

/-- The concrete state at `n`, `L`: `rL` holds `2`, every other register and
every memory cell is `0`, and the bit tape is empty. -/
def reviewState (n L : ℕ) : State (width n L) where
  regs r := if r = rL then
    ⟨2, lt_of_lt_of_le (by norm_num : 2 < 2 ^ 128)
      (Nat.pow_le_pow_right (by norm_num) (width_ge_128 n L))⟩
  else 0
  mem _ := 0
  bits := []

theorem reviewState_rL (n L : ℕ) : regVal (reviewState n L) rL = 2 := by
  have h : (reviewState n L).regs rL =
      (⟨2, lt_of_lt_of_le (by norm_num : 2 < 2 ^ 128)
        (Nat.pow_le_pow_right (by norm_num) (width_ge_128 n L))⟩ : Word (width n L)) := rfl
  show ((reviewState n L).regs rL).val = 2
  rw [h]

/-- The endpoint `b2Code_runs_small` at `n = 2`, `L = 2`, applied to the
concrete state: its hypotheses are inhabited and its conclusion holds there. -/
theorem review_instance_b2Code_runs_small :
    ∃ t, Runs b2Code (reviewState 2 2) t (6 * 2 + 11) ∧
      regVal t rAccB = 2 * 56 ^ (2 - 1) ∧
      memVal t 2 = 2 * 56 ^ (2 - 1) ∧
      regVal t 0 = regVal (reviewState 2 2) 0 ∧
      regVal t 1 = regVal (reviewState 2 2) 1 ∧
      (∀ x, x < 2 ^ width 2 2 → x ≠ 2 → memVal t x = memVal (reviewState 2 2) x) :=
  b2Code_runs_small (n := 2) (L := 2) (by norm_num) (by norm_num)
    (reviewState 2 2) (reviewState_rL 2 2)

end AssemblyP1.Noisy5BLGuardRAM42Review
