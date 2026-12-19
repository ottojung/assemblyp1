/-
# Concrete instance for the q36 review (#506 milestone 3, exactly
`epsilon = 1/20`, E43)

A small, kernel-checked inhabitant of the hypotheses of a new
`Noisy5BLGuardRAM29` endpoint, so that the statements are not vacuous:
`primTail_runs` at `n = 1`, `L = 2`, `gBase = 6` and `b = false`, with the
genome read `g` constantly the letter `0` and the state `reviewState`
(register `1` holds `2`, the cell `SB + 1` holds `6`, everything else is
zero).  The `(S)` bit is off, so the guarded primitivity stage takes its
failure leaf; `review_primTail_exact` records the exact four-step run.

This file is documentation-level verification (not part of the library
glob); check it with
`lake env lean docs/research/verify_506_guard_q36_review_instance.lean`.

No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque` or
`extern` is used.
-/
import AssemblyP1.Noisy5BLGuardRAM29

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM29

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM19 (SB SB_add_lt_width outOK fail_runs)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem)
open AssemblyP1.Noisy5BLGuardRAM (encode_ne)
open AssemblyP1.Noisy5BLGuardExact (primOK)
open AssemblyP1.ResearchQuestions (DNA DNARead)

/-- The genome read of length `2` that is constantly the letter `0`. -/
def reviewG : DNARead 2 := fun _ => 0

/-- The concrete state at `n = 1`, `L = 2`: register `1` holds `2`, the cell
`SB + 1` holds `6`, everything else is zero. -/
def reviewState : State (width 1 2) :=
  { regs := Function.update (fun _ => 0) 1 (encode _ 2),
    mem := Function.update (fun _ => 0) (encode _ (SB + 1)) (encode _ 6),
    bits := [] }

/-- Small numerals fit the machine width. -/
theorem review_lt_width {c : ℕ} (hc : c < 2 ^ 128) : c < 2 ^ width 1 2 :=
  lt_pow_width (n := 1) (L := 2) hc

/-- The read-length register holds `L = 2`. -/
theorem review_hLr : regVal reviewState 1 = 2 := by
  show (reviewState.regs 1).val = 2
  rw [show reviewState.regs 1 = encode (width 1 2) 2 by simp [reviewState]]
  exact encode_exact _ _ (review_lt_width (by norm_num))

/-- The genome-copy base is read from the cell `SB + 1`. -/
theorem review_hGBase : memVal reviewState (SB + 1) = 6 := by
  rw [memVal_def]
  rw [show reviewState.mem (encode (width 1 2) (SB + 1)) =
      encode (width 1 2) 6 by simp [reviewState]]
  exact encode_exact _ _ (review_lt_width (by norm_num))

/-- The genome copy at `gBase = 6` fits two words. -/
theorem review_hGw : 6 + 2 * 2 < 2 ^ width 1 2 :=
  review_lt_width (by norm_num)

/-- The genome copy at `gBase = 6` is the constant-zero read. -/
theorem review_hGmem : GMem reviewState 6 reviewG := by
  intro j
  have hj : j.val < 2 := j.isLt
  have hne : encode (width 1 2) (6 + j.val) ≠ encode (width 1 2) (SB + 1) :=
    encode_ne (review_lt_width (by omega))
      (SB_add_lt_width 1 2 1 (by norm_num)) (by unfold SB; omega)
  show reviewState.mem (encode (width 1 2) (6 + j.val)) =
    encode (width 1 2) (reviewG j).val
  rw [show reviewState.mem (encode (width 1 2) (6 + j.val)) = 0 by
    simp [reviewState, hne]]
  show (0 : Word (width 1 2)) = encode (width 1 2) 0
  ext
  simp [encode]

/-- The output bit is off (`b = false`). -/
theorem review_hOut : regVal reviewState outOK = (if false then 1 else 0) := by
  show regVal reviewState outOK = 0
  rw [show regVal reviewState outOK = 0 by
    show (reviewState.regs outOK).val = 0
    rw [show reviewState.regs outOK = 0 by
      simp [reviewState, outOK, AssemblyP1.Noisy5BLGuardRAM.rOK]]
    rfl]

/-- **`primTail_runs` inhabited** at `n = 1`, `L = 2`, `gBase = 6`, `b = false`:
every hypothesis is proved at a concrete state, so the endpoint is not
vacuous. -/
theorem review_primTail :
    ∃ t K, Runs primTailCode reviewState t K ∧ K ≤ 64 * (1 * 2) + 80 ∧
      regVal t outOK = (if false && primOK reviewG then 1 else 0) :=
  primTail_runs (L := 2) (n := 1) (gBase := 6) (by norm_num) (by norm_num)
    reviewState reviewG false review_hOut review_hLr review_hGBase review_hGw
    review_hGmem

/-- The exact run: with the output bit off the stage takes the failure leaf in
four steps, so the bound `64 nL + 80` of `primTail_runs` is slack but correct. -/
theorem review_primTail_exact :
    Runs primTailCode reviewState (execBlock [Instr.imm outOK 0] reviewState) 4 := by
  have hz : (reviewState.get outOK).val = 0 := by
    show (reviewState.regs outOK).val = 0
    rw [show reviewState.regs outOK = 0 by
      simp [reviewState, outOK, AssemblyP1.Noisy5BLGuardRAM.rOK]]
    rfl
  exact Runs.no hz (fail_runs reviewState)

end AssemblyP1.Noisy5BLGuardRAM29
