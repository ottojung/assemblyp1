import AssemblyP1.Noisy5BLGuardRAM35

/-!
# Concrete instance of the new E43 endpoint (#506, E43 review)

This file inhabits the hypotheses of
`AssemblyP1.Noisy5BLGuardRAM35.e43_after_pre_runs` at concrete values and
applies the endpoint there.  It is the review's kernel-checked witness that
the new endpoint is not vacuous.

The values are `L = 2`, `u = 6` and `n = 2 * 10^8`: the gate condition
`10^7 * L * (u + ceilLog2 L + 3) <= n` forces `n >= 2 * 10^8` at `L = 2`,
`u = 6`, so `n` cannot be small; `L` and `u` are the small ones.  The state is
the concrete `guardState` of `Noisy5BLGuardRAM30`, whose bundle fields are
proved there for every admissible `n, L`, and the preprocessing prefix is the
one-step identity program `Code.skip` (`Runs.skip`, cost 1), which is the
minimal genuine `Runs`.

The address bounds of the intended genome pass are also checked at the
instance: the largest address expression is the genome-region top
`gbW n L u + L` (Section 6 of the review), bounded by `LayoutW.hGbW`, and
the copy/count-table/scratch addresses are separately below the width.

No large `Finset` card and no `List.ofFn` is evaluated by the kernel: the
state, the reads and the proof terms are abstract applications of already
checked theorems; only the small gate arithmetic, the small bounds and the
width numerals are decided.

This file is not part of the library; it is checked with
`lake env lean docs/research/verify_506_guard_q41_review_instance.lean`.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM35

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardExact (psiOK)
open AssemblyP1.Noisy5BLGuardRAM19 (outOK)
open AssemblyP1.Noisy5BLGuardRAM (rJ rOne)
open AssemblyP1.Noisy5BLGuardRAM30 (LayoutW guardState rbW gbW cbW gBaseW qBaseW bndBaseW
  layoutW_facts)
open AssemblyP1.Noisy5BLGuardRAM34 (e43CodeW)
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardQ7 (gateSmall)
open AssemblyP1.ResearchQuestions (DNARead)

namespace ReviewInstance

/-- The concrete read count. -/
def n0 : ℕ := 200000000

/-- The concrete read length. -/
def L0 : ℕ := 2

/-- The concrete exponent. -/
def u0 : ℕ := 6

/-- The strong gate holds at the concrete values. -/
theorem gate0 : gate L0 u0 n0 = true := by
  decide

/-- Hence the bundled numeric facts. -/
theorem gateFacts0 : GateFacts n0 L0 u0 :=
  GateFacts.of_gate gate0 (by decide) (by decide)

/-- And the width-dependent layout. -/
theorem layout0 : LayoutW n0 L0 u0 :=
  layoutW_facts gateFacts0 (by decide)

/-- The small gate follows from the strong one (the `u + 34` form used by
`e43_after_pre_runs`). -/
theorem gateSmall0 : gateSmall L0 (u0 + 34) n0 = true :=
  AssemblyP1.Noisy5BLGuardRAM26.gateSmall_at_u34_of_gate gate0 (by decide)

/-- The small bounds passed to the endpoint. -/
theorem hL0p : 0 < L0 := by decide
theorem hL2p : 2 ≤ L0 := by decide
theorem hu3p : 3 ≤ u0 := by decide
theorem hu6p : 6 ≤ u0 := by decide
theorem h17p : L0 ≤ 17 := by decide

/-- `B2 = 2 * 56^(L-1)` is a word. -/
theorem hB2w : 2 * 56 ^ (L0 - 1) < 2 ^ width n0 L0 :=
  AssemblyP1.Noisy5BLGuardRAM15.b2_lt_width gateFacts0.hW h17p

/-- A concrete read of length `L0`. -/
def g0 : DNARead L0 := fun _ => ⟨0, by decide⟩

/-- A concrete family of `n0` reads. -/
def rr0 : Fin n0 → DNARead L0 := fun _ => g0

/-- The concrete guard state used as both ends of the identity prefix. -/
def mid0 : State (width n0 L0) :=
  guardState n0 L0 u0 (2 * 56 ^ (L0 - 1)) (rbW n0 L0 u0) (gbW n0 L0 u0) cbW
    (gBaseW n0 L0 u0) (qBaseW n0 L0) (bndBaseW n0 L0 u0) g0 rr0

/-- The guard bundle holds at `mid0`. -/
theorem hbin0 :
    AssemblyP1.Noisy5BLGuardRAM30.GuardIn20W mid0 L0 n0 u0 (2 * 56 ^ (L0 - 1))
      (rbW n0 L0 u0) (gbW n0 L0 u0) cbW (gBaseW n0 L0 u0) (qBaseW n0 L0)
      (bndBaseW n0 L0 u0) g0 rr0 :=
  AssemblyP1.Noisy5BLGuardRAM32.guardIn20W_at gateFacts0 hL2p

/-- The supplementary bundle holds at `mid0`. -/
theorem hsup0 :
    AssemblyP1.Noisy5BLGuardRAM15.SupIn mid0 L0 n0 u0 (2 * 56 ^ (L0 - 1))
      (rbW n0 L0 u0) (gbW n0 L0 u0) g0 rr0 :=
  AssemblyP1.Noisy5BLGuardRAM32.supIn_at gateFacts0 hL2p hB2w

/-- The explicit lower bounds on the count-table and genome-copy bases. -/
theorem hCb1 : 1 < cbW := by unfold cbW; norm_num
theorem hG6 : 6 ≤ gBaseW n0 L0 u0 := by unfold gBaseW; omega

/-- The width gate on the bump value, from the layout fields (no evaluation
of `Pw`). -/
theorem hUw : u0 + 34 < 2 ^ width n0 L0 := by
  have h34 : 34 ≤ AssemblyP1.Noisy5BLGuardCost.Pw n0 L0 :=
    le_trans (by norm_num : (34 : ℕ) ≤ 2 ^ 35) gateFacts0.h235
  have h1 : u0 + 34 ≤ AssemblyP1.Noisy5BLGuardCost.Pw n0 L0 +
      AssemblyP1.Noisy5BLGuardCost.Pw n0 L0 := Nat.add_le_add gateFacts0.huP h34
  exact lt_of_le_of_lt (le_trans h1 layout0.hPP) layout0.hPw2W

/-- The largest address expression of the intended genome pass is the
genome-region top `gbW + L`, a word by `LayoutW.hGbW`. -/
theorem genome_top_word : gbW n0 L0 u0 + L0 ≤ 2 ^ width n0 L0 :=
  layout0.hGbW

/-- Its exact value at the instance (kernel arithmetic on numerals). -/
theorem genome_top_value :
    gbW n0 L0 u0 + L0 = 4722366482870445214385 := by
  decide

/-- The copy-loop top `gBase + (L - 1)` is a word (the loop index is
`j < L`), from `LayoutW.hGw` (`gBase + 2L < 2^width`). -/
theorem gbase_loop_word : gBaseW n0 L0 u0 + (L0 - 1) < 2 ^ width n0 L0 := by
  have h := layout0.hGw
  omega

/-- The count-table top `cb + 3` is a word, from `LayoutW.hCb4`. -/
theorem cb_top_word : cbW + 3 < 2 ^ width n0 L0 := by
  have h := layout0.hCb4
  omega

/-- The scratch top `SBw + 1` is a word, from `LayoutW.hSB` and
`LayoutW.hBndW`. -/
theorem sB_top_word :
    AssemblyP1.Noisy5BLGuardRAM27.SBw n0 L0 + 1 < 2 ^ width n0 L0 := by
  have h1 := layout0.hSB
  have h2 := layout0.hBndW
  omega

/-- **The endpoint applies**: with the identity prefix the whole guard
computes `psiOK` in `1 + 1 + K` steps with `K <= 800008 * (n0 * L0 + 1)`. -/
theorem e43_after_pre_runs_applies :
    ∃ t K,
      Runs (.seq .skip (e43CodeW n0 L0)) mid0 t (1 + 1 + K) ∧
      K ≤ 800008 * (n0 * L0 + 1) ∧
      regVal t outOK = (if psiOK gateFacts0.hn0 hL0p hL2p u0 g0 rr0 then 1 else 0) :=
  e43_after_pre_runs layout0 gateFacts0.hn0 hL0p hL2p hu3p hu6p gate0 gateSmall0 rfl
    .skip mid0 mid0 1 (Runs.skip mid0) hbin0 hsup0 hCb1 hG6 hUw

/-! ## The intended genome pass does not run its loop

`preCode` is `.seq (block (preSetup n L)) (.loop rJ (block preBody))`, and
`preSetup` ends with `.imm rJ 0, .imm rOne 1` (`rJ = 3`, `rOne = 10`), while
`preBody` increments `rJ`.  Under the operational loop semantics
(`Runs.done` at a zero register) the loop therefore exits at once: the
program does not copy the genome or count its letters.  These two lemmas
check that kernel-side; the pass has to be redesigned before it can be
proved. -/

/-- Folding a block over an appended instruction list. -/
theorem execBlock_append {w : ℕ} (a b : List Instr) (s : State w) :
    execBlock (a ++ b) s = execBlock b (execBlock a s) := by
  simp [execBlock, List.foldl_append]

/-- The setup leaves `rJ = 0`: its last two instructions are
`.imm rJ 0` and `.imm rOne 1`. -/
theorem get_execBlock_preSetup_rJ {w : ℕ} (n L : ℕ) (s : State w) :
    (execBlock (preSetup n L) s).get rJ = 0 := by
  have hsplit : preSetup n L =
      (preSetup n L).dropLast.dropLast ++ [.imm rJ 0, .imm rOne 1] := rfl
  rw [hsplit, execBlock_append]
  show (((execBlock (preSetup n L).dropLast.dropLast s).put rJ 0).put
    rOne 1).get rJ = 0
  rw [get_put_other _ _ _ _ (by decide : rJ ≠ rOne), get_put_same]

/-- Hence the loop of `preCode` takes its `done` branch at once, for every
start state: the body never runs. -/
theorem preCode_loop_exits {w : ℕ} (n L : ℕ) (s : State w) :
    Runs (.loop rJ (block preBody)) (execBlock (preSetup n L) s)
      (execBlock (preSetup n L) s) 1 :=
  Runs.done (by rw [get_execBlock_preSetup_rJ]; rfl)

end ReviewInstance

end AssemblyP1.Noisy5BLGuardRAM35
