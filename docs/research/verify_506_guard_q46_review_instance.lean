import AssemblyP1.Noisy5BLGuardRAM40

/-!
# Kernel-checked non-vacuity instance for the q46 review (#506, E43)

The hypotheses of the new endpoint `letterAcc_pre_guard_runs` are inhabited
jointly at the smallest values the gate admits (`L = 2`, `u = 6`,
`n = 200000000`): `LayoutW n L u`, `UWordFits n L`, `17 <= n * L`, and both
input bundles `GuardIn20W` and `SupIn` at `guardState` with
`B2 = 2 * 56 ^ (L - 1)`.  The endpoint is then applied, so its full
existential conclusion (both bundles reassembled) is type-checked.

The `Runs` conclusion is only type-checked, never evaluated, and no `Finset`
card or `List.ofFn` over the 200000000 reads is ever computed.  This is a
non-vacuity check of the hypotheses, not a proof of any new mathematical
statement.

No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe` or `opaque` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM40

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.Noisy5BLGuardRAM30
  (GuardIn20W LayoutW cbW qBaseW gBaseW rbW gbW bndBaseW guardState)
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn)
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.ResearchQuestions (DNARead)

/-- At `L = 2`, `u = 6`, `n = 200000000` the gate holds, so `GateFacts`,
`LayoutW`, `UWordFits` and `17 <= n * L` hold; `guardState` carries both
`GuardIn20W` and `SupIn`; hence `letterAcc_pre_guard_runs` applies. -/
example : True := by
  have hgate : gate 2 6 200000000 = true := by decide
  have hF : GateFacts 200000000 2 6 :=
    GateFacts.of_gate hgate (by norm_num) (by norm_num)
  have hLa : LayoutW 200000000 2 6 :=
    AssemblyP1.Noisy5BLGuardRAM30.layoutW_facts hF (by norm_num)
  have hUF : AssemblyP1.Noisy5BLGuardRAM.UWordFits 200000000 2 :=
    AssemblyP1.Noisy5BLGuardRAM.uWordFits_of_gate hgate (by norm_num) (by norm_num)
  let g : DNARead 2 := fun _ => ⟨0, by norm_num⟩
  let rr : Fin 200000000 → DNARead 2 := fun _ _ => ⟨0, by norm_num⟩
  have hG : GuardIn20W (guardState 200000000 2 6 (2 * 56 ^ (2 - 1))
      (rbW 200000000 2 6) (gbW 200000000 2 6) cbW (gBaseW 200000000 2 6)
      (qBaseW 200000000 2) (bndBaseW 200000000 2 6) g rr) 2 200000000 6
      (2 * 56 ^ (2 - 1)) (rbW 200000000 2 6) (gbW 200000000 2 6) cbW
      (gBaseW 200000000 2 6) (qBaseW 200000000 2) (bndBaseW 200000000 2 6) g rr :=
    AssemblyP1.Noisy5BLGuardRAM32.guardIn20W_at hF (by norm_num)
  have hS : SupIn (guardState 200000000 2 6 (2 * 56 ^ (2 - 1))
      (rbW 200000000 2 6) (gbW 200000000 2 6) cbW (gBaseW 200000000 2 6)
      (qBaseW 200000000 2) (bndBaseW 200000000 2 6) g rr) 2 200000000 6
      (2 * 56 ^ (2 - 1)) (rbW 200000000 2 6) (gbW 200000000 2 6) g rr :=
    AssemblyP1.Noisy5BLGuardRAM32.supIn_at hF (by norm_num)
      (AssemblyP1.Noisy5BLGuardRAM15.b2_lt_width hF.hW (by norm_num))
  have h := letterAcc_pre_guard_runs hLa hUF (by norm_num) hG hS
  trivial

end AssemblyP1.Noisy5BLGuardRAM40
