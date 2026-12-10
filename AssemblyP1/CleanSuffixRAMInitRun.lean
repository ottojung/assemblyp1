import AssemblyP1.CleanSuffixRAMInit

/-! Execute zero fill, mark non-root rows, store the root prefix ID,
and initialize the construction loop. The scratch words are arbitrary. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMInitRun
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanSuffixArrayBuild CleanSuffixRAMWalk CleanSuffixRAMRedirect
open CleanSuffixRAMBuildStep CleanSuffixRAMBuildLoop CleanSuffixRAMInit
open CleanRAMCopy (Outside)
variable {w : ℕ}

theorem ready_preserves (r : Reg) (h0 : r≠0) (h15 : r≠15) (h19 : r≠19) (h26 : r≠26) :
    preserves r (block (readySetup.map Arith.instr)) := by
  simp [readySetup,block,preserves,preservesInstr,Arith.instr,h0,h15,h19,h26]

theorem marks_preserves (r : Reg) (h5 : r≠5) (h26 : r≠26) :
    preserves r CleanSuffixRAMInitMarks.code := by
  simp [CleanSuffixRAMInitMarks.code,CleanSuffixRAMInitMarks.body,CleanSuffixRAMInitMarks.advance,
    block,preserves,preservesInstr,Arith.instr,h5,h26]

theorem mark_setup_preserves (r : Reg) (h5 : r≠5) (h6 : r≠6) (h16 : r≠16) (h26 : r≠26) :
    preserves r (block (markSetup.map Arith.instr)) := by
  simp [markSetup,block,preserves,preservesInstr,Arith.instr,h5,h6,h16,h26]

theorem ready_setup_runs (s : State w) (base inp out M : ℕ)
    (hw : 1<2^w) (h27 : regVal s 27=M)
    (h13 : regVal s 13=base) (h24 : regVal s 24=inp) (h25 : regVal s 25=out) :
    ∃ t,Runs (block (readySetup.map Arith.instr)) s t 9 ∧
      regVal t 0=0 ∧ regVal t 15=1 ∧ regVal t 19=1 ∧ regVal t 26=M ∧
      regVal t 13=base ∧ regVal t 24=inp ∧ regVal t 25=out ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have h0 : 0<2^w := by omega
  have hm : M<2^w := h27 ▸ (s.get 27).isLt
  have hs : Safe w readySetup (regVal s) := by
    simp [readySetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h0,hw,hm,h27]
  obtain ⟨t,ht,hv,hm',hb⟩ := block_refines readySetup s hs
  refine ⟨t,ht,?_,?_,?_,?_,?_,?_,?_,hm',hb⟩ <;> rw [hv] <;>
    simp [readySetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h27,h13,h24,h25]

theorem root_runs (s : State w) (base inp out M : ℕ) [NeZero (2*M+1)]
    (hw : 1<2^w) (ho : out+1<2^w) (h27 : regVal s 27=M)
    (h13 : regVal s 13=base) (h24 : regVal s 24=inp) (h25 : regVal s 25=out) :
    ∃ t,Runs (.seq (block (readySetup.map Arith.instr))
      (.seq (.prim (.store 25 0)) (block (advanceOut.map Arith.instr)))) s t 15 ∧
      Ready t base inp (out+1) M (start : Build (2*M+1)) ∧
      t.mem (encode w out)=encode w 0 ∧
      (∀ x,x≠encode w out → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu0,hu15,hu19,hu26,hu13,hu24,hu25,hum,hub⟩ :=
    ready_setup_runs s base inp out M hw h27 h13 h24 h25
  let v := (Instr.store 25 0).exec u
  have hv : Runs (.prim (.store 25 0)) u v 1 := Runs.prim _ _
  have haddr := get_of_regVal u 25 out hu25 (by omega)
  have hzero := get_of_regVal u 0 0 hu0 (by omega)
  have hvm : v.mem=Function.update u.mem (encode w out) (encode w 0) := by
    change Function.update u.mem (u.get 25) (u.get 0)=_
    rw [haddr,hzero]
  have hvr (r : Reg) : regVal v r=regVal u r := rfl
  have hs : Safe w advanceOut (regVal v) := by
    simp [advanceOut,Safe,Arith.result,natEval,hvr,hu25,hu15,ho]
  obtain ⟨t,ht,htv,htm,htb⟩ := block_refines advanceOut v hs
  have hready : Ready t base inp (out+1) M (start : Build (2*M+1)) := by
    constructor <;> rw [htv] <;>
      simp [advanceOut,calculate,Arith.result,Arith.update,Arith.dst,natEval,hvr,
        hu0,hu15,hu19,hu26,hu13,hu24,hu25,start]
  refine ⟨t,Runs.seq hu (Runs.seq hv ht),hready,?_,?_,htb.trans hub⟩
  · rw [htm,hvm,Function.update_self]
  · intro x hx
    rw [htm,hvm,Function.update_of_ne hx,hum]

set_option maxHeartbeats 1500000 in
theorem init_runs (s : State w) (base inp out M : ℕ) [NeZero (2*M+1)]
    (hr : Input s base inp out M)
    (hf : base+8*(2*M+1)<2^w) (ho : out+1<2^w)
    (hsep : ¬ Region (2*M+1) base (encode w out)) :
    ∃ t k,Runs CleanSuffixRAMInit.code s t k ∧ k≤144*M+125 ∧
      Ready t base inp (out+1) M (start : Build (2*M+1)) ∧
      MemFrame base (start : Build (2*M+1)).store t.mem ∧
      t.mem (encode w out)=encode w 0 ∧
      (∀ x,¬Region (2*M+1) base x → x≠encode w out → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu1,hu2,hu13,hu24,hu25,hu27,hum,hub⟩ := zero_setup_runs s base inp out M hr hf
  let v := execBlock CleanRAMOutput.fillInit u
  obtain ⟨z,hz,hzero,hzf,hzb⟩ := CleanRAMOutput.fill_loop_runs v base (8*(2*M+1))
    (CleanRAMOutput.fill_init u base _ (by omega) hu1 hu2) hf
  have hzrun : Runs CleanRAMOutput.fillCode u z (8*(8*(2*M+1))+7) := by
    have h := Runs.seq (block_runs CleanRAMOutput.fillInit u) hz
    simpa [CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,show ∀ c : ℕ,1+5+(8*c+1)=8*c+7 by omega] using h
  have hzreg (r : Reg) (h1 : r≠1) (h2 : r≠2) (h3 : r≠3) (h4 : r≠4) :
      regVal z r=regVal u r := congrArg Fin.val (run_frame hzrun (fill_preserves r h1 h2 h3 h4))
  obtain ⟨b,hb,hbr,hbm,hbb⟩ := mark_setup_runs z base M
    ((hzreg 13 (by decide) (by decide) (by decide) (by decide)).trans hu13)
    ((hzreg 27 (by decide) (by decide) (by decide) (by decide)).trans hu27) hf
  obtain ⟨j,hj,_,hjmarks,hjf,hjb⟩ :=
    CleanSuffixRAMInitMarks.loop_runs b (base+8) (2*M) hbr (by omega)
  have hjmem : MemFrame base (start : Build (2*M+1)).store j.mem := by
    apply marks_mem b j base hf
    · intro i hi
      rw [hbm]
      exact hzero i hi
    · intro i hi
      exact hjmarks i (by omega)
    · intro x hx
      apply hjf x
      intro i hi
      exact hx i (by omega)
  have hjreg (r : Reg) (h5 : r≠5) (h6 : r≠6) (h16 : r≠16) (h26 : r≠26)
      (h1 : r≠1) (h2 : r≠2) (h3 : r≠3) (h4 : r≠4) : regVal j r=regVal u r :=
    (congrArg Fin.val (run_frame hj (marks_preserves r h5 h26))).trans
      ((congrArg Fin.val (run_frame hb (mark_setup_preserves r h5 h6 h16 h26))).trans
        (hzreg r h1 h2 h3 h4))
  obtain ⟨t,ht,htr,htzero,htf,htb⟩ := root_runs j base inp out M (by omega) ho
    ((hjreg 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu27)
    ((hjreg 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu13)
    ((hjreg 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu24)
    ((hjreg 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu25)
  have hrun := Runs.seq hu (Runs.seq hzrun (Runs.seq hb (Runs.seq hj ht)))
  refine ⟨t,_,hrun,?_,htr,?_,htzero,?_,htb.trans (hjb.trans (hbb.trans (hzb.trans hub)))⟩
  · omega
  · intro p off hoff
    rw [htf]
    · exact hjmem p off hoff
    · intro he
      exact hsep (he ▸ region_row hf.le p off hoff)
  · intro x hx hne
    rw [htf _ hne,hjf,hbm,hzf,show v.mem=u.mem from rfl,hum]
    · unfold Outside
      unfold Region rowStride at hx
      omega
    · intro i hi he
      apply hx
      rw [he]
      unfold Region rowStride
      rw [encode_exact _ _ (by omega)]
      omega

#print axioms root_runs
#print axioms init_runs
end AssemblyP1.CleanSuffixRAMInitRun
