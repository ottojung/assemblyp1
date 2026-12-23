import AssemblyP1.Noisy5BLGuardRAM49
import AssemblyP1.Noisy5BLGuardVUMChain45

/-!
# Re-threading `3 <= u`: the small-`L` global branch of `RAM49`
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

* `e43_global_runsW_small_any`: `e43_global_runsW_small` at `3 <= u`; its only
  use of `6 <= u` was the `e43_global_runsW` call, now
  `e43_global_runsW_any` (`AssemblyP1/Noisy5BLGuardVUMChain45.lean`).  The
  remaining `3 <= u` binder is passed through; the `B2` word fit
  (`b2_lt_width`), the setup `setup_runs49` and the constant `803843` are
  unchanged.

Same statement, cost and output bit as the original in
`Noisy5BLGuardRAM49`.  The original still declares `6 <= u`; E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/
set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardVUMChain49


open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  regVal_execBlock_of_preserves mem_execBlock_of_all preserves_of_all)
open AssemblyP1.Noisy5BLGuardRAM6 (execBlock_append)
open AssemblyP1.Noisy5BLGuardRAM4 (mov_val)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def memVal_store_same memVal_store_other
  load_memVal one_lt_pow_width lt_pow_width)
open AssemblyP1.CleanRAMRegisterFrame (preservesInstr)
open AssemblyP1.Noisy5BLGuardCost (GateFacts Pw)
open AssemblyP1.CleanScoreWidth (W)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw SBw_add_lt_width)
open AssemblyP1.Noisy5BLGuardRAM30 (LayoutW layoutW_facts cbW qBaseW gBaseW rbW gbW bndBaseW
  nL_ge)
open AssemblyP1.Noisy5BLGuardRAM (ReadsFlat CntMem)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM19 (cellN cellRb cellGb)
open AssemblyP1.Noisy5BLGuardRAM45 (GuardIn20W0 globalCode e43_global_runsW)
open AssemblyP1.Noisy5BLGuardRAM37 (mem_eq_of_memVal_eq)
open AssemblyP1.Noisy5BLGuardRAM46 (powCode powCode_runs)
open AssemblyP1.Noisy5BLGuardRAM47 (Src rN rL rU rV rT rSB rK rAdr rW rY valCode cellCode
  cellValue flat specs offsets prepCode prep_runs)
open AssemblyP1.Noisy5BLGuardRAM48 (offsets48 specs48 specs48_fst hOffNe11_48 hOffLe48
  scratch_runs48)
open AssemblyP1.Noisy5BLGuardRAM7 (bT bDen GB)
open AssemblyP1.Noisy5BLGuardRAM18 (outOK)
open AssemblyP1.Noisy5BLGuardPsi (GQ ceilLog2 gate)
open AssemblyP1.Noisy5BLGuardExact (psiOK)
open AssemblyP1.Noisy5BLGuardRAM15 (b2_lt_width)
open AssemblyP1.Noisy5BLGuardRAM30 (le_two_pow)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.ResearchQuestions (DNA DNARead)

open AssemblyP1.Noisy5BLGuardRAM49
open AssemblyP1.Noisy5BLGuardVUMChain45 (e43_global_runsW_any)

theorem e43_global_runsW_small_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hL17 : L ≤ 17) (hu3 : 3 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hpre : GuardIn20Pre49 st L n u g rr) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  have hnL : 17 ≤ n * L := nL_ge hF.hW hL2 hF.hLN
  have hLn : L ≤ n * L := Nat.le_mul_of_pos_left L hF.hn0
  have hfit : 2 * 56 ^ (L - 1) < 2 ^ width n L := b2_lt_width hF.hW hL17
  obtain ⟨t1, hsetup, hG⟩ := setup_runs49 hF hL2 hpre
  obtain ⟨t2, K2, hglob, hK2, hout⟩ :=
    e43_global_runsW_any hF hL2 hu3 hgate hfit hG
  refine ⟨t2, _, Runs.seq hsetup hglob, ?_, hout⟩
  have hlog : Nat.log 2 (n * L + L + 2) ≤ 4 * (n * L + 1) := by
    have h1 : Nat.log 2 (n * L + L + 2) ≤ n * L + L + 2 := Nat.log_le_self _ _
    omega
  have hclog : ceilLog2 (16 * L) ≤ 16 * (n * L + 1) := by
    have h1 : ceilLog2 (16 * L) ≤ 16 * L := Nat.clog_le_of_le_pow (le_two_pow (16 * L))
    omega
  have hK1 : 1 + (11 * Nat.log 2 (n * L + L + 2) + 36) +
      (1 + 5 + (1 + (10 * ceilLog2 (16 * L) + 31) + (2 * (flat specs48).length + 1))) ≤
      300 * (n * L + 1) := by
    rw [flat_specs48_length]
    omega
  omega


end AssemblyP1.Noisy5BLGuardVUMChain49
