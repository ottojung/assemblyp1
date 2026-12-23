import AssemblyP1.Noisy5BLGuardRAM35
import AssemblyP1.Noisy5BLGuardVUMChain34

/-!
# Re-threading `3 <= u`: the preprocessing composition of `RAM35`
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

* `e43_after_pre_runs_any`: `e43_after_pre_runs` at `3 <= u`; its only use
  of `6 <= u` was the `e43_runsW` call, now `e43_runsW_any`
  (`AssemblyP1/Noisy5BLGuardVUMChain34.lean`).  The preprocessing prefix is
  still an arbitrary `Runs` parameter, and the composition `1 + Kpre + K`
  is unchanged.

Same statement, cost (`800008 * (n * L + 1)` for the guard part) and output
bit as the original in `Noisy5BLGuardRAM35`.  The original still declares
`6 <= u`; E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardVUMChain35

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.Noisy5BLGuardRAM (rJ rA rAdr rOne rPtr rBase rCnt rTmp rAdr2 rTmp2 rA2
  CntMem prefixCount prefixCount_zero prefixCount_succ prefixCount_eq encode_ne)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def lt_pow_width one_lt_pow_width
  load_memVal memVal_store_same memVal_store_other)
open AssemblyP1.Noisy5BLGuardRAM19 (cellGb)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw)
open AssemblyP1.Noisy5BLGuardRAM30 (LayoutW)
open AssemblyP1.Noisy5BLGuardRAM32 (SBw_add_lt_width)
open AssemblyP1.CleanRAMSparseAccum (get_of_regVal regVal at_put_same at_put_other)
open AssemblyP1.ResearchQuestions (DNA DNARead)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ regVal_carry)
open AssemblyP1.Noisy5BLGuardRAM20 (Runs.det)
open AssemblyP1.Noisy5BLGuardRAM34 (e43CodeW e43_runsW)
open AssemblyP1.Noisy5BLGuardVUMChain34 (e43_runsW_any)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val)
open AssemblyP1.CleanRAMRegisterFrame (preservesInstr)

/-- **The E43 composition with an arbitrary preprocessing prefix, at
`3 <= u`.**  If `pre` runs to `mid` in `Kpre` steps and `mid` satisfies the
guard bundle, then `pre; e43CodeW n L` computes `psiOK` in `1 + Kpre + K`
steps with `K <= 800008 (nL + 1)`. -/
theorem e43_after_pre_runs_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u)
    (hgate : AssemblyP1.Noisy5BLGuardPsi.gate L u n = true)
    (hgateS : AssemblyP1.Noisy5BLGuardQ7.gateSmall L (u + 34) n = true)
    {g : DNARead L} {rr : Fin n → DNARead L}
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (pre : Code) (st mid : State (width n L)) (Kpre : ℕ) (hpre : Runs pre st mid Kpre)
    (hbin : AssemblyP1.Noisy5BLGuardRAM30.GuardIn20W mid L n u B2 rb gb cb gBase qbase
      bndBase g rr)
    (hsup : AssemblyP1.Noisy5BLGuardRAM15.SupIn mid L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs (.seq pre (e43CodeW n L)) st t (1 + Kpre + K) ∧
      K ≤ 800008 * (n * L + 1) ∧
      regVal t AssemblyP1.Noisy5BLGuardRAM19.outOK =
        (if AssemblyP1.Noisy5BLGuardExact.psiOK hn hL0 hL2 u g rr then 1 else 0) := by
  obtain ⟨t, K, hrun, hK, hout⟩ :=
    e43_runsW_any hLa hn hL0 hL2 hu3 hgate hgateS mid g rr hB2def hbin hsup hCb1 hG6 hUw
  exact ⟨t, K, Runs.seq hpre hrun, hK, hout⟩

end AssemblyP1.Noisy5BLGuardVUMChain35
