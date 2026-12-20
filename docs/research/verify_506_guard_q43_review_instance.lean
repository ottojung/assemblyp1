/-
# Non-vacuity instances for the q43 review (#506 milestone 3, E43)

Kernel-checked inhabitants for the hypotheses of the new endpoints of
`AssemblyP1/Noisy5BLGuardRAM37.lean`, at concrete values:

* `DataDisj` at small numbers (so `DataDisj.cbGBase` and its siblings apply);
* the full hypothesis set of `e43_total_runsW_at` at the smallest values the
  gate admits (`L = 2`, `u = 6`, `n = 2 * 10 ^ 8`), which also inhabits
  `GateFacts`, `LayoutW`, `GuardIn20W` and `SupIn` at `guardState`.

Nothing here is evaluated beyond the gate and the small arithmetic: the
`Runs` conclusion is only type-checked, not run.
-/
import AssemblyP1.Noisy5BLGuardRAM37

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM37

open AssemblyP1.Noisy5BLGuardRAM30
  (GuardIn20W LayoutW cbW qBaseW gBaseW rbW gbW bndBaseW guardState)
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.ResearchQuestions (DNA DNARead)

/-- The disjointness bundle is inhabited at small concrete values
(`u = 3`, so `GQ u = 43`, and `SBw 3 2 = (2 ^ 11) ^ 2`). -/
example : DataDisj 3 2 3 5 400 10 500 500 :=
  { hCb5 := by norm_num
    hCbNL := by norm_num
    hQBaseNL := by norm_num
    hGBaseGb := by norm_num
    hGBaseRb := by norm_num
    hAccGBase := by norm_num
    hQBaseGBase := by decide
    hScratchGBase := by decide }

/-- The registered consequences of `DataDisj` at those values. -/
example (h : DataDisj 3 2 3 5 400 10 500 500) : 5 + 4 ≤ 400 := h.cbGBase
example (h : DataDisj 3 2 3 5 400 10 500 500) : 5 + 4 ≤ 500 := h.cbGb
example (h : DataDisj 3 2 3 5 400 10 500 500) : 5 + 4 ≤ 500 := h.cbRb
example (h : DataDisj 3 2 3 5 400 10 500 500) : 5 + 4 ≤ 10 := h.cbQBase

/-- `GateFacts` is inhabited at `L = 2`, `u = 6`, `n = 2 * 10 ^ 8` (the gate
is `10 ^ 7 * 2 * (6 + 1 + 3) ≤ n`). -/
example : GateFacts 200000000 2 6 :=
  GateFacts.of_gate (by decide : gate 2 6 200000000 = true)
    (by norm_num) (by norm_num)

/-- The whole hypothesis set of `e43_total_runsW_at` is inhabited there, so
the endpoint applies; its `Runs` conclusion is type-checked, not evaluated. -/
example : True := by
  have hF : GateFacts 200000000 2 6 :=
    GateFacts.of_gate (by decide : gate 2 6 200000000 = true)
      (by norm_num) (by norm_num)
  have h := e43_total_runsW_at (n := 200000000) (L := 2) (u := 6) hF
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide : gate 2 6 200000000 = true)
    (fun _ => (⟨0, by omega⟩ : DNA)) (fun _ => (fun _ => (⟨0, by omega⟩ : DNA)))
  trivial

end AssemblyP1.Noisy5BLGuardRAM37
