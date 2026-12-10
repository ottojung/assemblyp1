import AssemblyP1.CleanSuffixRAMAppendFacts

/-! Register frames for the append controller. The high registers carry
the outer input/output cursors. The base and new prefix length are
preserved by the finish stage. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMAppendFrame
open CleanRAMMachine CleanRAMRegisterFrame CleanRAMNumeric
open CleanSuffixRAMWalk CleanSuffixRAMRedirect
open CleanSuffixRAMRows CleanSuffixRAMAllocate
open CleanSuffixRAMFinishDecision CleanSuffixRAMFinishPlan CleanSuffixRAMFinishClone

theorem walk_preserves (r : Reg)
    (h0 : r≠0) (h3 : r≠3) (h4 : r≠4) (h5 : r≠5) (h6 : r≠6) (h7 : r≠7) :
    preserves r (.loop rFuel bodyR) := by
  simp [bodyR,readEq,readRow,CleanSuffixRAMWalkLoop.stepCase_eq,
    CleanSuffixRAMWalkLoop.stepL,CleanSuffixRAMWalkLoop.zeroCase_eq,CleanSuffixRAMWalkLoop.zeroL,
    CleanSuffixRAMWalkLoop.stopCase,rP,rC,rFuel,rCnt,rAddr,rTmp,rTmp2,rOne,rStride,
    rTwo,rBase,rQ1,CleanSuffixRAMWalkLoop.rCur1,block,preserves,preservesInstr,h0,h3,h4,h5,h6,h7]

theorem push_preserves (r : Reg) (hr : 6<r.val) : preserves r pushCode := by
  have h1 : r≠1 := by intro e; subst r; simp at hr
  have h2 : r≠2 := by intro e; subst r; simp at hr
  have h3 : r≠3 := by intro e; subst r; simp at hr
  have h4 : r≠4 := by intro e; subst r; simp at hr
  have h5 : r≠5 := by intro e; subst r; simp at hr
  simp [pushCode,pushSetup,CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,
    CleanRAMOutput.fillLoop,CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,
    block,preserves,preservesInstr,Arith.instr,h1,h2,h3,h4,h5]

theorem finish_preserves (r : Reg) (hr : r=13 ∨ r=19 ∨ 23≤r.val) :
    preserves r CleanSuffixRAMFinish.code := by
  have hne (q : Reg) (hq : q.val<13 ∨ (13<q.val ∧ q.val<19) ∨ (19<q.val ∧ q.val<23)) :
      r≠q := by
    intro e
    subst q
    rcases hr with rfl|rfl|hh
    · simp at hq
    · simp at hq
    · omega
  have h0 := hne 0 (by decide)
  have h1 := hne 1 (by decide)
  have h2 := hne 2 (by decide)
  have h3 := hne 3 (by decide)
  have h4 := hne 4 (by decide)
  have h5 := hne 5 (by decide)
  have h6 := hne 6 (by decide)
  have h7 := hne 7 (by decide)
  have h8 := hne 8 (by decide)
  have h9 := hne 9 (by decide)
  have h10 := hne 10 (by decide)
  have h11 := hne 11 (by decide)
  have h12 := hne 12 (by decide)
  have h14 := hne 14 (by decide)
  have h15 := hne 15 (by decide)
  have h16 := hne 16 (by decide)
  have h17 := hne 17 (by decide)
  have h18 := hne 18 (by decide)
  have h20 := hne 20 (by decide)
  have h21 := hne 21 (by decide)
  have h22 := hne 22 (by decide)
  have hr6 : 6<r.val := by rcases hr with rfl|rfl|h <;> omega
  have hp := decision_preserves r ⟨h5,h6,h7,h8,h9,h11,h16,h17,h18⟩
  have hc := clone_preserves r hr6
  have hl := link_preserves r h5 h6
  have hw := walk_preserves r h0 h3 h4 h5 h6 h7
  refine ⟨hp,?_⟩
  simp only [CleanSuffixRAMFinish.applyCode,preserves]
  refine ⟨⟨?_,⟨⟨hl,?_⟩,?_⟩⟩,?_⟩
  · simp [CleanSuffixRAMFinish.test,block,preserves,preservesInstr,Arith.instr,h6]
  · simp [CleanSuffixRAMFinish.simpleCode,CleanSuffixRAMFinish.simple,block,preserves,preservesInstr,
      Arith.instr,h6,h22,h4,h9,h15]
  · simp only [CleanSuffixRAMFinishClone.code,preserves]
    refine ⟨?_,hc,?_,hw,?_,hl,h15,hl,?_⟩
    · simp [prepare,block,preserves,preservesInstr,Arith.instr,h6,h22,h20,h21,h9,h15]
    · simp [redirectSetup,block,preserves,preservesInstr,Arith.instr,h6,h0,h1,h2,h3,h4,h9,h10,h11,h12,h14]
    · simp [swap,block,preserves,preservesInstr,h6,h15,h16]
    · simp [finish,block,preserves,preservesInstr,Arith.instr,h9,h15]
  · simp [CleanSuffixRAMFinish.simpleCode,CleanSuffixRAMFinish.simple,block,preserves,preservesInstr,
      Arith.instr,h6,h22,h4,h9,h15]

#print axioms finish_preserves
end AssemblyP1.CleanSuffixRAMAppendFrame

