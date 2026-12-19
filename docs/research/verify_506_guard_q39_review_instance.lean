import AssemblyP1.Noisy5BLGuardRAM33

/-!
# Concrete instance of one ported endpoint's hypotheses (#506, E43 review)

This file inhabits the hypotheses of `AssemblyP1.Noisy5BLGuardRAM33.bndGuard_runsW`
at concrete values and applies the endpoint there.  It is the review's
kernel-checked witness that the ported statements are not vacuous.

The values are `L = 2`, `u = 6` and `n = 2 * 10^8`: the gate condition
`10^7 * L * (u + ceilLog2 L + 3) <= n` forces `n >= 2 * 10^8` at `L = 2`,
`u = 6`, so `n` cannot be small; `L` and `u` are the small ones.  The state is
the concrete `guardState` of `Noisy5BLGuardRAM32`, whose bundle fields are
proved there for every admissible `n, L`.

No large `Finset` card and no `List.ofFn` is evaluated by the kernel: the
state, the reads and the proof terms are abstract applications of already
checked theorems; only the small gate arithmetic is decided.

This file is not part of the library; it is checked with
`lake env lean docs/research/verify_506_guard_q39_review_instance.lean`.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM33

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.Noisy5BLGuardRAM30 (GuardIn20W LayoutW)
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.ResearchQuestions (DNARead)

namespace ReviewInstance

/-- The concrete read count. -/
def n0 : ℕ := 200000000

/-- The concrete read length. -/
def L0 : ℕ := 2

/-- The concrete exponent. -/
def u0 : ℕ := 6

/-- The strong gate holds at the concrete values. -/
theorem gate0 : AssemblyP1.Noisy5BLGuardPsi.gate L0 u0 n0 = true := by
  decide

/-- Hence the bundled numeric facts. -/
theorem gateFacts0 : GateFacts n0 L0 u0 :=
  GateFacts.of_gate gate0 (by decide) (by decide)

/-- And the width-dependent layout. -/
theorem layout0 : LayoutW n0 L0 u0 :=
  AssemblyP1.Noisy5BLGuardRAM30.layoutW_facts gateFacts0 (by decide)

/-- A concrete read of length `L0`. -/
def g0 : DNARead L0 := fun _ => ⟨0, by decide⟩

/-- A concrete family of `n0` reads. -/
def rr0 : Fin n0 → DNARead L0 := fun _ => g0

/-- **The bundle hypothesis of `bndGuard_runsW` is inhabited** at the
concrete values: the `guardState` carries `GuardIn20W` with the concrete
layout addresses. -/
theorem hypotheses_inhabited :
    GuardIn20W
      (AssemblyP1.Noisy5BLGuardRAM30.guardState n0 L0 u0 (2 * 56 ^ (L0 - 1))
        (AssemblyP1.Noisy5BLGuardRAM30.rbW n0 L0 u0)
        (AssemblyP1.Noisy5BLGuardRAM30.gbW n0 L0 u0)
        AssemblyP1.Noisy5BLGuardRAM30.cbW
        (AssemblyP1.Noisy5BLGuardRAM30.gBaseW n0 L0 u0)
        (AssemblyP1.Noisy5BLGuardRAM30.qBaseW n0 L0)
        (AssemblyP1.Noisy5BLGuardRAM30.bndBaseW n0 L0 u0) g0 rr0)
      L0 n0 u0 (2 * 56 ^ (L0 - 1))
      (AssemblyP1.Noisy5BLGuardRAM30.rbW n0 L0 u0)
      (AssemblyP1.Noisy5BLGuardRAM30.gbW n0 L0 u0)
      AssemblyP1.Noisy5BLGuardRAM30.cbW
      (AssemblyP1.Noisy5BLGuardRAM30.gBaseW n0 L0 u0)
      (AssemblyP1.Noisy5BLGuardRAM30.qBaseW n0 L0)
      (AssemblyP1.Noisy5BLGuardRAM30.bndBaseW n0 L0 u0) g0 rr0 :=
  AssemblyP1.Noisy5BLGuardRAM32.guardIn20W_at gateFacts0 (by decide)

/-- **The endpoint applies**: one run of `bndGuardCodeW` at the concrete
values costs at most `7000 * (n0 * L0 + 1)`. -/
theorem bndGuard_runsW_at :
    ∃ (st t : State (width n0 L0)) (K : ℕ),
      Runs (bndGuardCodeW n0 L0) st t K ∧ K ≤ 7000 * (n0 * L0 + 1) := by
  obtain ⟨st, rb, gb, cb, gBase, qbase, bndBase, hbin, _hsup⟩ :=
    AssemblyP1.Noisy5BLGuardRAM32.exists_guardIn20W_small gateFacts0
      (by decide) (by decide) g0 rr0
  obtain ⟨t, K, hrun, hK, _hout⟩ :=
    bndGuard_runsW (L := L0) (n := n0) (u := u0) layout0 (by decide) (by decide)
      (by decide) (by decide) gate0 st g0 rr0 hbin
  exact ⟨st, t, K, hrun, hK⟩

end ReviewInstance

end AssemblyP1.Noisy5BLGuardRAM33
