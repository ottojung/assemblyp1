import AssemblyP1.CleanSuffixRAMWalkRoot

/-!
# Non-root missing-transition branch of the suffix-link walk

Issue #506, clean model only.  At `p ≠ 0` with no stored transition the fixed
body stores `cur+1`, loads the suffix link into `p`, increments the write count
and decrements the fuel.  Register 31 (driver scratch base) is untouched.
-/

set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMWalkLoop

open CleanRAMArithmetic CleanRAMMachine
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayWalk CleanSuffixRuntime
open AssemblyP1.CleanSuffixRAMWalk

variable {N : ℕ} [NeZero N] {w : ℕ}

attribute [local simp] rP rC rCur rFuel rCnt rAddr rTmp rTmp2 rZero rOne rStride rTwo rCur1

/-- Instruction list underlying the missing-transition, non-root case. -/
def stepL : List Instr :=
  [.bin .add rTmp rAddr rOne, .load rTmp rTmp, .store rTmp2 rCur1,
   .mov rP rTmp, .bin .add rCnt rCnt rOne, .bin .sub rFuel rFuel rOne]

theorem stepCase_eq : stepCase = block stepL := rfl

theorem stepL_r31 (s : CleanRAMMachine.State w) :
    regVal (execBlock stepL s) (31 : Reg) = regVal s (31 : Reg) := by
  simp [stepL, execBlock, List.foldl, Instr.exec, regVal, State.get, State.put, State.write]

/-- One loop-body step in the missing-transition, non-root case. -/
theorem body_step (s : CleanRAMMachine.State w) (a : Arr N) (p cur : Fin N)
    (c : Fin 4) (cnt f : ℕ) (hN : rowStride * N ≤ 2 ^ w)
    (hnext : (a.get p).next c = none) (hp : p ≠ 0)
    (hmem : s.mem = memOf a) (hP : regVal s rP = p.val) (hc : regVal s rC = c.val)
    (hcur : regVal s rCur = cur.val) (hcur1 : regVal s rCur1 = cur.val + 1)
    (hcnt : regVal s rCnt = cnt) (hcnt_lt : cnt + 1 < 2 ^ w)
    (hfuel : regVal s rFuel = f + 1)
    (hone : regVal s rOne = 1) (htwo : regVal s rTwo = 2)
    (hstride : regVal s rStride = rowStride) :
    ∃ t k, Runs body s t k ∧ t.mem = memOf (setTransA a p c cur) ∧
      regVal t rP = (a.get p).link.val ∧ regVal t rCnt = cnt + 1 ∧
      regVal t rFuel = f ∧ regVal t rCur = cur.val ∧
      regVal t rCur1 = cur.val + 1 ∧
      regVal t (31 : Reg) = regVal s (31 : Reg) ∧ k = 25 := by
  have hNlt := N_lt hN
  have hpv : p.val ≠ 0 := fun h => hp (Fin.ext (by rw [h]; rfl))
  have hcur_lt : cur.val + 1 < 2 ^ w := by
    have := cur.isLt
    omega
  let t1 := execBlock readNext s
  obtain ⟨haddr, htmp2, htmp, hmem1, hP1, hc1, hstride1, htwo1, hcur1_1, hcnt1, hfuel1⟩ :=
    readNext_spec (w := w) (N := N) s a p c hN hmem hP hc hstride htwo
  have htmp0 : (t1.get rTmp).val = 0 := by
    show regVal t1 rTmp = 0
    rw [htmp, hnext]
    rfl
  have hP1nz : (t1.get rP).val ≠ 0 := by
    show regVal t1 rP ≠ 0
    rw [hP1]
    exact hpv
  have hmem1' : t1.mem = memOf a := hmem1.trans hmem
  have htmp2_enc : t1.get rTmp2 = encode w (rowStride * p.val + 2 + c.val) :=
    get_of_regVal t1 rTmp2 _ htmp2 (next_addr_lt p c hN)
  have hcur1_1' : regVal t1 rCur1 = cur.val + 1 := hcur1_1.trans hcur1
  have hcur1_enc : t1.get rCur1 = encode w (cur.val + 1) :=
    get_of_regVal t1 rCur1 _ hcur1_1' hcur_lt
  have hcnt1' : regVal t1 rCnt = cnt := hcnt1.trans hcnt
  have hfuel1' : regVal t1 rFuel = f + 1 := hfuel1.trans hfuel
  have hone1 : regVal t1 rOne = 1 := by
    rw [show regVal t1 rOne = regVal s rOne from by
      simp only [t1, readNext, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]]
    exact hone
  let t2 := execBlock stepL t1
  have hstep : Runs stepCase t1 t2 13 := by
    have h := block_runs stepL t1
    simpa [stepCase_eq, stepL, t2] using h
  have hbr : Runs (.branch rTmp stopCase (.branch rP stepCase zeroCase)) t1 t2 15 :=
    Runs.no htmp0 (Runs.yes hP1nz hstep)
  have hread : Runs (block readNext) s t1 9 := block_runs readNext s
  have hbody : Runs body s t2 25 := by
    change Runs (.seq (block readNext)
      (.branch rTmp stopCase (.branch rP stepCase zeroCase))) s t2 (1 + 9 + 15)
    exact Runs.seq hread hbr
  have hmem2 : t2.mem = Function.update t1.mem (t1.get rTmp2) (t1.get rCur1) := rfl
  have haddr1 : (CleanRAMArithmetic.add (t1.get rAddr) (t1.get rOne)).val =
      rowStride * p.val + 1 := by
    rw [add_exact _ _ (by
      rw [show (t1.get rAddr).val = rowStride * p.val from haddr,
        show (t1.get rOne).val = 1 from hone1]
      exact link_addr_lt p hN)]
    rw [show (t1.get rAddr).val = rowStride * p.val from haddr,
      show (t1.get rOne).val = 1 from hone1]
  have hlink : (t1.mem (encode w (rowStride * p.val + 1))).val = (a.get p).link.val := by
    rw [hmem1', memOf_cell a p 1 hN (by decide)]
    show (encode w ((a.get p).link.val)).val = _
    rw [encode_exact _ _ (by have := (a.get p).link.isLt; omega)]
  have hP2 : regVal t2 rP = (a.get p).link.val := by
    have h : regVal t2 rP =
        (t1.mem (CleanRAMArithmetic.add (t1.get rAddr) (t1.get rOne))).val := by
      simp [t2, stepL, execBlock, List.foldl, Instr.exec, regVal, State.get, State.put, State.write]
      rfl
    rw [h,
      show CleanRAMArithmetic.add (t1.get rAddr) (t1.get rOne) =
        encode w (rowStride * p.val + 1) from
          Fin.ext (by rw [haddr1, encode_exact _ _ (link_addr_lt p hN)]),
      hlink]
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
      simp [t2, stepL, execBlock, List.foldl, Instr.exec, regVal, State.get, State.put, State.write]
      rfl
    rw [h, hadd]
  have hfuel2 : regVal t2 rFuel = f := by
    have h : regVal t2 rFuel =
        (CleanRAMArithmetic.sub (t1.get rFuel) (t1.get rOne)).val := by
      simp [t2, stepL, execBlock, List.foldl, Instr.exec, regVal, State.get, State.put, State.write]
      rfl
    rw [h, sub_exact, show (t1.get rFuel).val = f + 1 from hfuel1',
      show (t1.get rOne).val = 1 from hone1]
    omega
  have hcur1_0 : regVal t1 rCur = cur.val := by
    rw [show regVal t1 rCur = regVal s rCur from by
      simp only [t1, readNext, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]]
    exact hcur
  have hcur2 : regVal t2 rCur = cur.val := by
    have h : regVal t2 rCur = regVal t1 rCur := by
      simp only [t2, stepL, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]
      rfl
    rw [h, hcur1_0]
  have hcur1_2 : regVal t2 rCur1 = cur.val + 1 := by
    have h : regVal t2 rCur1 = regVal t1 rCur1 := by
      simp only [t2, stepL, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]
      rfl
    rw [h, hcur1_1']
  have h31 : regVal t2 (31 : Reg) = regVal s (31 : Reg) := by
    rw [show regVal t2 (31 : Reg) = regVal t1 (31 : Reg) from stepL_r31 t1,
      readNext_r31 s]
  have hmem_final : t2.mem = memOf (setTransA a p c cur) := by
    rw [hmem2, hmem1', htmp2_enc, hcur1_enc,
      show rowStride * p.val + 2 + c.val = rowStride * p.val + (2 + c.val) by omega]
    exact memOf_write_next a p c cur hN
  exact ⟨t2, 25, hbody, hmem_final, hP2, hcnt2, hfuel2, hcur2, hcur1_2, h31, rfl⟩

#print axioms body_step

end AssemblyP1.CleanSuffixRAMWalkLoop
