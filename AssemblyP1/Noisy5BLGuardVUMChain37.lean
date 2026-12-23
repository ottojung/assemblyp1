import AssemblyP1.Noisy5BLGuardRAM37
import AssemblyP1.Noisy5BLGuardVUMChain35

/-!
# Re-threading `3 <= u`: the total E43 composition of `RAM37`
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

* `e43_total_runsW_any`: `e43_total_runsW` at `3 <= u`; its only use of
  `6 <= u` was the `e43_after_pre_runs` call, now
  `e43_after_pre_runs_any` (`AssemblyP1/Noisy5BLGuardVUMChain35.lean`).
  The preprocessing pass `preCodeW`, its `30 L + 43` cost and the `psiOK`
  output are unchanged.
* `e43_total_boundW_any`: the explicit total constant `C = 800045` at
  `3 <= u`, consuming `e43_total_runsW_any`.
* `e43_total_runsW_at_any`: the concrete instance at `guardState`,
  consuming `e43_total_boundW_any`.

Same statements, costs and output bits as the originals in
`Noisy5BLGuardRAM37`.  The originals still declare `6 <= u`; E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardVUMChain37

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM (rJ rOne rAdr rPtr rBase rCnt rTmp rA rAdr2 rTmp2
  ReadsFlat CntMem AccMem innerCode innerBody innerStep regVal_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem)
open AssemblyP1.Noisy5BLGuardRAM6 (QTabMem)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM14 (rL)
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn sL memVal memVal_def lt_pow_width
  one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM19 (cellN cellRb cellGb rLdTmp ldList outOK)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw SBw_add_lt_width)
open AssemblyP1.Noisy5BLGuardRAM30 (GuardIn20W GuardInW LayoutW cbW qBaseW gBaseW rbW
  gbW bndBaseW guardState)
open AssemblyP1.Noisy5BLGuardRAM32 (guardIn20W_at supIn_at)
open AssemblyP1.Noisy5BLGuardRAM34 (e43CodeW e43_runsW_at)
open AssemblyP1.Noisy5BLGuardQ7 (gateSmall)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardRAM35 (OutFrame e43_after_pre_runs)
open AssemblyP1.Noisy5BLGuardRAM36 (preSetupW preTailW preCopyBodyW preCodeW preCodeW_runs)
open AssemblyP1.CleanRAMRegisterFrame (preserves preservesInstr run_frame preserves_block)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.Noisy5BLGuardPsi (GQ qGroup)
open AssemblyP1.Noisy5BLGuardExact (psiOK groupLetterSum groupLetterSqSum)
open AssemblyP1.Noisy5BLGuardRAM7 (GB bT bDen)
open AssemblyP1.ResearchQuestions (DNA DNARead)
open AssemblyP1.Noisy5BLGuardRAM37
open AssemblyP1.Noisy5BLGuardVUMChain35 (e43_after_pre_runs_any)

/-- **The E43 composition with the real pass.**  The preprocessing cost
`30 L + 43` is added exactly and the guard's own bound and output are
unchanged. -/
theorem e43_total_runsW_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (h : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr)
    (hsup : SupIn st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) g rr) :
    ∃ t K, Runs (.seq (preCodeW n L) (e43CodeW n L)) st t (1 + (30 * L + 43) + K) ∧
      K ≤ 800008 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  have hLa := AssemblyP1.Noisy5BLGuardRAM30.layoutW_facts hF hL2
  have hgateS : gateSmall L (u + 34) n = true :=
    AssemblyP1.Noisy5BLGuardRAM26.gateSmall_at_u34_of_gate hgate hL2
  have hUw : u + 34 < 2 ^ width n L := by
    have h34 : 34 ≤ AssemblyP1.Noisy5BLGuardCost.Pw n L := le_trans (by norm_num) hF.h235
    have h1 : u + 34 ≤ AssemblyP1.Noisy5BLGuardCost.Pw n L + AssemblyP1.Noisy5BLGuardCost.Pw n L :=
      Nat.add_le_add hF.huP h34
    exact lt_of_le_of_lt (le_trans h1 hLa.hPP) hLa.hPw2W
  have hCb1 : 1 < cbW := by unfold cbW; norm_num
  have hG6 : 6 ≤ gBaseW n L u := by unfold gBaseW; omega
  have hnL : 17 ≤ n * L := AssemblyP1.Noisy5BLGuardRAM30.nL_ge hF.hW hL2 hF.hLN
  obtain ⟨mid, hrun, hbin, hsup'⟩ := preCodeW_guard_runs hLa (by omega) hnL h hsup
  exact e43_after_pre_runs_any hLa hF.hn0 (by omega) hL2 hu3 hgate hgateS rfl
    (preCodeW n L) st mid (30 * L + 43) hrun hbin hsup' hCb1 hG6 hUw

/-- **The explicit total constant.**  `C = 800045` covers the pass, the
sequencing and the guard: `800045 (nL + 1) >= (30 L + 43) + 1 +
800008 (nL + 1)` for `n >= 1`, `L >= 2`. -/
theorem e43_total_boundW_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (h : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr)
    (hsup : SupIn st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) g rr) :
    ∃ t K, Runs (.seq (preCodeW n L) (e43CodeW n L)) st t K ∧
      K ≤ 800045 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  obtain ⟨t, K, hrun, hK, hout⟩ := e43_total_runsW_any hF hL2 hu3 hgate h hsup
  refine ⟨t, 1 + (30 * L + 43) + K, hrun, ?_, hout⟩
  have hn0 : 0 < n := hF.hn0
  have hL0 : 0 < L := by omega
  have hnL1 : 1 ≤ n * L := (Nat.mul_pos hn0 hL0)
  have hLx : L ≤ n * L := by
    calc L = 1 * L := (one_mul L).symm
      _ ≤ n * L := Nat.mul_le_mul_right L hn0
  omega

/-- **The concrete instance.**  At `guardState` (the inhabitant of both
bundles) the assembled program runs in at most `800045 (nL + 1)` steps and
outputs `psiOK`. -/
theorem e43_total_runsW_at_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (h17 : L ≤ 17) (hu3 : 3 ≤ u) (hgate : gate L u n = true)
    (g : DNARead L) (rr : Fin n → DNARead L) :
    ∃ t K,
      Runs (.seq (preCodeW n L) (e43CodeW n L))
        (guardState n L u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
          (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) t K ∧
      K ≤ 800045 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  have hB2 : 2 * 56 ^ (L - 1) < 2 ^ width n L :=
    AssemblyP1.Noisy5BLGuardRAM15.b2_lt_width hF.hW h17
  exact e43_total_boundW_any hF hL2 hu3 hgate
    (guardIn20W_at (B2 := 2 * 56 ^ (L - 1)) hF hL2)
    (supIn_at hF hL2 hB2)

end AssemblyP1.Noisy5BLGuardVUMChain37
