import AssemblyP1.CleanRAMGuardedSharedCap
import AssemblyP1.CleanRAMLargeBestVector
import AssemblyP1.CleanRAMLogTable

/-! Fixed register handoff from the guard to the table builder. The
descriptor is placed before the table, with the last five cells reserved
for the log routine's spill. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeTableSetup
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMLargeControlMem CleanRAMLargeControl CleanRAMLargeScanInit
open CleanRAMSpill CleanRAMCopy
variable {w : ℕ}

-- 24=d, 31=L, 21=K, 3=guard flag, 4=raw hmax, 13=shared cap.
def handoff : List Instr :=
  [.imm 5 1,.bin .eq 5 3 5,.mov 1 31,.mov 2 21,.mov 31 24,.imm 3 16,.bin .add 3 31 3]
def handoffCode : Code := block handoff

theorem handoff_runs (s : State w) (d n L K arc p C E hmax : ℕ)
    (h24 : regVal s 24=d) (h0 : regVal s 0=n) (h31 : regVal s 31=L)
    (h21 : regVal s 21=K) (h16 : regVal s 16=arc) (h14 : regVal s 14=p)
    (h27 : regVal s 27=C) (h28 : regVal s 28=E) (h17 : regVal s 17=n/3)
    (h4 : regVal s 4=hmax) (hf : d+16<2^w) :
    ∃ u,Runs handoffCode s u 15 ∧ Inputs u d n L K arc p C E hmax ∧
      regVal u 5=(if regVal s 3=1 then 1 else 0) ∧ regVal u 13=regVal s 13 ∧
      u.mem=s.mem ∧ u.bits=s.bits := by
  let a := (Instr.imm 5 1).exec s
  let b := (Instr.bin .eq 5 3 5).exec a
  let c := (Instr.mov 1 31).exec b
  let e := (Instr.mov 2 21).exec c
  let f := (Instr.mov 31 24).exec e
  let g := (Instr.imm 3 16).exec f
  let u := (Instr.bin .add 3 31 3).exec g
  have hr : Runs handoffCode s u 15 := block_runs handoff s
  have hframe (r : Reg) (hr' : r∈[(0:Reg),4,13,14,16,17,27,28]) : regVal u r=regVal s r := by
    apply congrArg Fin.val
    apply run_frame hr
    simp at hr'
    rcases hr' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [handoffCode,handoff,preserves,preservesInstr,block]
  have hu31 : regVal u 31=d := by
    simpa [u,g,f,e,c,b,a,Instr.exec,regVal,get_put_other] using h24
  have hu1 : regVal u 1=L := by
    simpa [u,g,f,e,c,b,a,Instr.exec,regVal,get_put_other] using h31
  have hu2 : regVal u 2=K := by
    simpa [u,g,f,e,c,b,a,Instr.exec,regVal,get_put_other] using h21
  have hg31 : regVal g 31=d := by
    simpa [g,f,e,c,b,a,Instr.exec,regVal,get_put_other] using h24
  have hg3 : regVal g 3=16 := by
    change (encode w 16).val=16
    exact encode_exact _ _ (by omega)
  have hu3 : regVal u 3=d+16 := by
    change (CleanRAMArithmetic.add (g.get 31) (g.get 3)).val=_
    rw [add_exact _ _ (by change regVal g 31+regVal g 3<2^w; omega)]
    change regVal g 31+regVal g 3=_
    omega
  have hb5 : regVal b 5=(if regVal s 3=1 then 1 else 0) := by
    change (Bin.eval .eq (a.get 3) (a.get 5)).val=_
    have ha3 : regVal a 3=regVal s 3 := by simp [a,Instr.exec,at_put_other]
    have ha5 : regVal a 5=1 := by change (encode w 1).val=1; exact encode_exact _ _ (by omega)
    rw [CleanRAMNumeric.natEval_exact .eq _ _ (by simp [natEval]; split_ifs <;> omega)]
    change (if regVal a 3=regVal a 5 then 1 else 0)=_
    rw [ha3,ha5]
  have hu5 : regVal u 5=(if regVal s 3=1 then 1 else 0) := by
    simpa [u,g,f,e,c,Instr.exec,at_put_other] using hb5
  exact ⟨u,hr,⟨hu31,(hframe 0 (by decide)).trans h0,hu1,hu2,hu3,
    (hframe 16 (by decide)).trans h16,(hframe 14 (by decide)).trans h14,
    (hframe 27 (by decide)).trans h27,(hframe 28 (by decide)).trans h28,
    (hframe 17 (by decide)).trans h17,(hframe 4 (by decide)).trans h4⟩,
    hu5,hframe 13 (by decide),rfl,rfl⟩

def logSetup : List Instr :=
  [.mov 25 0,.mov 26 1,.mov 17 13,.mov 18 3,.imm 30 11,.bin .add 31 31 30]
def logSetupCode : Code := block logSetup

theorem log_setup_runs (s : State w) (d n L cap : ℕ)
    (h0 : regVal s 0=n) (h1 : regVal s 1=L) (h13 : regVal s 13=cap)
    (h3 : regVal s 3=d+16) (h31 : regVal s 31=d) (hf : d+16<2^w) :
    ∃ u,Runs logSetupCode s u 13 ∧ regVal u 25=n ∧ regVal u 26=L ∧
      regVal u 17=cap ∧ regVal u 18=d+16 ∧ regVal u 31=d+11 ∧
      u.mem=s.mem ∧ u.bits=s.bits := by
  let a := execBlock [.mov 25 0,.mov 26 1,.mov 17 13,.mov 18 3,.imm 30 11] s
  let u := (Instr.bin .add 31 31 30).exec a
  have ha31 : regVal a 31=d := by
    simpa [a,execBlock,Instr.exec,at_put_other] using h31
  have ha30 : regVal a 30=11 := by
    change (encode w 11).val=11
    exact encode_exact _ _ (by omega)
  have hu31 : regVal u 31=d+11 := by
    change (CleanRAMArithmetic.add (a.get 31) (a.get 30)).val=_
    rw [add_exact _ _ (by change regVal a 31+regVal a 30<2^w; omega)]
    change regVal a 31+regVal a 30=_
    omega
  refine ⟨u,block_runs logSetup s,?_,?_,?_,?_,hu31,rfl,rfl⟩
  all_goals simp [u,a,execBlock,Instr.exec,regVal] at *
  all_goals assumption

theorem table_preserves31 : preserves 31 CleanRAMLogTable.buildCode := by
  refine ⟨by simp [preserves,preservesInstr,CleanLogIntRAM.rJ],?_,?_⟩
  · simp [CleanRAMLogTable.precisionCode,CleanRAMLogTable.precisionInit,
      CleanRAMLogTable.powerLoop,CleanRAMLogTable.powerBody,CleanRAMLogTable.powerStep,
      CleanLogIntRAM.normalizeCode,CleanLogIntRAM.entryInitCode,CleanLogIntRAM.entryInit,
      CleanLogIntRAM.scanLoop,CleanLogIntRAM.scanBody,CleanLogIntRAM.scan,
      block,preserves,preservesInstr,Arith.instr,CleanLogIntRAM.rK,CleanLogIntRAM.rP,
      CleanLogIntRAM.rJ,CleanLogIntRAM.rCond,CleanLogLoopRAM.rTmp,CleanLogLoopRAM.rOne]
  · refine ⟨by simp [CleanRAMLogTable.zeroInit,block,preserves,preservesInstr],?_⟩
    refine ⟨?_,CleanRAMLogTable.entry_preserves 31 (by decide) (by decide),?_⟩
    · simp [CleanRAMLogTable.setup,block,preserves,preservesInstr,CleanLogIntRAM.rJ,CleanLogLoopRAM.rD,CleanLogLoopRAM.rRem]
    · simp [CleanRAMLogTable.finish,block,preserves,preservesInstr]

#print axioms handoff_runs
#print axioms log_setup_runs
#print axioms table_preserves31
end AssemblyP1.CleanRAMLargeTableSetup
