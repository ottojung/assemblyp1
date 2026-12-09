import AssemblyP1.CleanSuffixRAMWalkLoop

/-!
# Root missing-transition branch of the suffix-link walk

Issue #506, clean model only.  Extends the checked row-read / stop-branch
module with the missing-transition case at `p = 0`: the fixed code stores
`cur+1` in the transition slot, increments the write count and clears the
fuel register.

Register 31 is never written: it is reserved as the driver's scratch-base
register.  This is recorded explicitly below.
-/

set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMWalkLoop

open CleanRAMArithmetic CleanRAMMachine
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayWalk CleanSuffixRuntime
open AssemblyP1.CleanSuffixRAMWalk

variable {N : ℕ} [NeZero N] {w : ℕ}

/-- Instruction list underlying the root (missing transition, `p = 0`) case. -/
def zeroL : List Instr :=
  [.store rTmp2 rCur1, .bin .add rCnt rCnt rOne, .imm rFuel 0]

theorem zeroCase_eq : zeroCase = block zeroL := rfl

theorem readNext_r31 (s : CleanRAMMachine.State w) :
    regVal (execBlock readNext s) (31 : Reg) = regVal s (31 : Reg) := by
  simp only [readNext, execBlock, List.foldl, Instr.exec]
  repeat rw [at_put_other _ _ _ _ (by decide)]

theorem zeroL_r31 (s : CleanRAMMachine.State w) :
    regVal (execBlock zeroL s) (31 : Reg) = regVal s (31 : Reg) := by
  simp only [zeroL, execBlock, List.foldl, Instr.exec]
  rw [at_put_other _ _ _ _ (by decide), at_put_other _ _ _ _ (by decide)]
  rfl

/-- One loop-body step in the missing-transition, root (`p = 0`) case. -/
theorem body_zero (s : CleanRAMMachine.State w) (a : Arr N) (p : Fin N) (cur : Fin N)
    (c : Fin 4) (cnt : ℕ) (hN : rowStride * N ≤ 2 ^ w)
    (hnext : (a.get p).next c = none) (hp : p = 0)
    (hmem : s.mem = memOf a) (hP : regVal s rP = p.val) (hc : regVal s rC = c.val)
    (hcur1 : regVal s rCur1 = cur.val + 1)
    (hcnt : regVal s rCnt = cnt) (hcnt_lt : cnt + 1 < 2 ^ w)
    (hone : regVal s rOne = 1) (htwo : regVal s rTwo = 2)
    (hstride : regVal s rStride = rowStride) :
    ∃ t k, Runs body s t k ∧ t.mem = memOf (setTransA a p c cur) ∧
      regVal t rP = 0 ∧ regVal t rCnt = cnt + 1 ∧ regVal t rFuel = 0 ∧
      regVal t (31 : Reg) = regVal s (31 : Reg) ∧ t.bits = s.bits ∧ k = 19 := by
  subst hp
  have hcur_lt : cur.val + 1 < 2 ^ w := by
    have h1 := N_lt hN
    have h2 := cur.isLt
    omega
  let t1 := execBlock readNext s
  obtain ⟨haddr, htmp2, htmp, hmem1, hP1, hc1, hstride1, htwo1, hcur1_1, hcnt1, hfuel1⟩ :=
    readNext_spec (w := w) (N := N) s a 0 c hN hmem hP hc hstride htwo
  have htmp0 : (t1.get rTmp).val = 0 := by
    show regVal t1 rTmp = 0
    rw [htmp, hnext]
    rfl
  have hP10 : (t1.get rP).val = 0 := by
    show regVal t1 rP = 0
    rw [hP1]
    rfl
  have hmem1' : t1.mem = memOf a := hmem1.trans hmem
  have htmp2' : regVal t1 rTmp2 = rowStride * 0 + 2 + c.val := htmp2
  have htmp2_enc : t1.get rTmp2 = encode w (rowStride * 0 + 2 + c.val) :=
    get_of_regVal t1 rTmp2 _ htmp2' (next_addr_lt 0 c hN)
  have hcur1_1' : regVal t1 rCur1 = cur.val + 1 := hcur1_1.trans hcur1
  have hcur1_enc : t1.get rCur1 = encode w (cur.val + 1) :=
    get_of_regVal t1 rCur1 _ hcur1_1' hcur_lt
  have hcnt1' : regVal t1 rCnt = cnt := hcnt1.trans hcnt
  have hone1 : regVal t1 rOne = 1 := by
    rw [show regVal t1 rOne = regVal s rOne from by
      simp only [t1, readNext, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]]
    exact hone
  let t2 := execBlock zeroL t1
  have hzero : Runs zeroCase t1 t2 7 := by
    have h := block_runs zeroL t1
    simpa [zeroCase_eq, zeroL, t2] using h
  have hbr : Runs (.branch rTmp stopCase (.branch rP stepCase zeroCase)) t1 t2 9 :=
    Runs.no htmp0 (Runs.no hP10 hzero)
  have hread : Runs (block readNext) s t1 9 := block_runs readNext s
  have hbody : Runs body s t2 19 := by
    change Runs (.seq (block readNext)
      (.branch rTmp stopCase (.branch rP stepCase zeroCase))) s t2 (1 + 9 + 9)
    exact Runs.seq hread hbr
  have hmem2 : t2.mem = Function.update t1.mem (t1.get rTmp2) (t1.get rCur1) := rfl
  have hadd : (CleanRAMArithmetic.add (t1.get rCnt) (t1.get rOne)).val = cnt + 1 := by
    rw [add_exact _ _ (by
      rw [show (t1.get rCnt).val = cnt from hcnt1',
        show (t1.get rOne).val = 1 from hone1]
      exact hcnt_lt)]
    rw [show (t1.get rCnt).val = cnt from hcnt1',
      show (t1.get rOne).val = 1 from hone1]
  have hcnt2 : regVal t2 rCnt = cnt + 1 := by
    have h : regVal t2 rCnt =
        (CleanRAMArithmetic.add (t1.get rCnt) (t1.get rOne)).val := by
      simp only [t2, zeroL, execBlock, List.foldl, Instr.exec]
      rw [at_put_other _ _ _ _ (by decide), at_put_same]
      rfl
    rw [h, hadd]
  have hfuel2 : regVal t2 rFuel = 0 := by
    have h : regVal t2 rFuel = (encode w 0).val := by
      simp only [t2, zeroL, execBlock, List.foldl, Instr.exec]
      rw [at_put_same]
    rw [h]
    simp [encode]
  have hP2 : regVal t2 rP = 0 := by
    have h : regVal t2 rP = regVal t1 rP := by
      simp only [t2, zeroL, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]
      rfl
    rw [h, hP1]
    rfl
  have h31 : regVal t2 (31 : Reg) = regVal s (31 : Reg) := by
    rw [show regVal t2 (31 : Reg) = regVal t1 (31 : Reg) from zeroL_r31 t1,
      readNext_r31 s]
  have hmem_final : t2.mem = memOf (setTransA a 0 c cur) := by
    rw [hmem2, hmem1', htmp2_enc, hcur1_enc,
      show rowStride * 0 + 2 + c.val = rowStride * (0 : Fin N).val + (2 + c.val) by simp]
    exact memOf_write_next a 0 c cur hN
  exact ⟨t2, 19, hbody, hmem_final, hP2, hcnt2, hfuel2, h31, rfl, rfl⟩

#print axioms body_zero
#print axioms readNext_r31
#print axioms zeroL_r31

end AssemblyP1.CleanSuffixRAMWalkLoop
