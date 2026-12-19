import AssemblyP1.Noisy5BLGuardRAM34

/-!
# Concrete instance of the new E43 endpoint (#506, E43 review)

This file inhabits the hypotheses of
`AssemblyP1.Noisy5BLGuardRAM34.e43_runsW_at` at concrete values and applies
the endpoint there.  It is the review's kernel-checked witness that the new
endpoint is not vacuous.

The values are `L = 2`, `u = 6` and `n = 2 * 10^8`: the gate condition
`10^7 * L * (u + ceilLog2 L + 3) <= n` forces `n >= 2 * 10^8` at `L = 2`,
`u = 6`, so `n` cannot be small; `L` and `u` are the small ones.  The state is
the concrete `guardState` of `Noisy5BLGuardRAM30`, whose bundle fields are
proved there for every admissible `n, L`.

No large `Finset` card and no `List.ofFn` is evaluated by the kernel: the
state, the reads and the proof terms are abstract applications of already
checked theorems; only the small gate arithmetic and the width numeral are
decided.

This file is not part of the library; it is checked with
`lake env lean docs/research/verify_506_guard_q40_review_instance.lean`.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM34

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardExact (psiOK)
open AssemblyP1.Noisy5BLGuardRAM19 (outOK)
open AssemblyP1.Noisy5BLGuardRAM30 (LayoutW)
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

/-- The machine width at the concrete values is `576` bits. -/
theorem width0 : width n0 L0 = 576 := by
  decide

/-- A concrete read of length `L0`. -/
def g0 : DNARead L0 := fun _ => ⟨0, by decide⟩

/-- A concrete family of `n0` reads. -/
def rr0 : Fin n0 → DNARead L0 := fun _ => g0

/-- The largest address expression of the ported chain, the genome-region
top `gbW n L u + L`, is a word at the concrete values (from `LayoutW.hGbW`,
with no evaluation of `Pw`). -/
theorem genome_top_word :
    AssemblyP1.Noisy5BLGuardRAM30.gbW n0 L0 u0 + L0 ≤ 2 ^ width n0 L0 :=
  layout0.hGbW

/-- The exact concrete value of that top (kernel arithmetic on numerals:
`Pw 200000000 2 = 2^36`, `SBw = 2^72`, plus the small layout offsets). -/
theorem genome_top_value :
    AssemblyP1.Noisy5BLGuardRAM30.gbW n0 L0 u0 + L0 = 4722366482870445214385 := by
  decide

/-- **The endpoint applies**: the whole guard started at `guardState`
computes `psiOK` in at most `800008 * (n0 * L0 + 1)` steps. -/
theorem e43_runsW_at_applies :
    ∃ t K,
      Runs (e43CodeW n0 L0)
        (AssemblyP1.Noisy5BLGuardRAM30.guardState n0 L0 u0 (2 * 56 ^ (L0 - 1))
          (AssemblyP1.Noisy5BLGuardRAM30.rbW n0 L0 u0)
          (AssemblyP1.Noisy5BLGuardRAM30.gbW n0 L0 u0)
          AssemblyP1.Noisy5BLGuardRAM30.cbW
          (AssemblyP1.Noisy5BLGuardRAM30.gBaseW n0 L0 u0)
          (AssemblyP1.Noisy5BLGuardRAM30.qBaseW n0 L0)
          (AssemblyP1.Noisy5BLGuardRAM30.bndBaseW n0 L0 u0) g0 rr0) t K ∧
      K ≤ 800008 * (n0 * L0 + 1) ∧
      regVal t outOK =
        (if psiOK gateFacts0.hn0 (by decide) (by decide) u0 g0 rr0 then 1 else 0) :=
  e43_runsW_at gateFacts0 (by decide) (by decide) (by decide) (by decide) gate0 g0 rr0

end ReviewInstance

end AssemblyP1.Noisy5BLGuardRAM34
