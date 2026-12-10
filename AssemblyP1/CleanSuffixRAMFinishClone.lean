import AssemblyP1.CleanSuffixRAMFinishPlan

/-! The actual clone branch: allocate the clone, execute the counted
redirect loop, write both suffix links, and advance the live count. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMFinishClone
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayWalk
open CleanSuffixRAMWalk CleanSuffixRAMRedirect CleanSuffixRAMRows CleanSuffixRAMAllocate
open CleanSuffixRAMFinishDecision
variable {N : ℕ} [NeZero N] {w : ℕ}

def prepare : List Arith :=
  [.imm 6 0,.bin .add 22 15 6,.bin .add 20 0 6,.bin .add 21 1 6,
   .imm 9 1,.bin .add 15 15 9]
def redirectSetup : List Arith :=
  [.imm 6 0,.bin .add 0 20 6,.bin .add 1 21 6,.bin .add 2 15 6,
   .bin .add 3 19 6,.imm 4 0,.imm 9 1,.imm 10 8,.imm 11 2,
   .bin .add 12 15 9,.bin .add 14 16 9]
def swap : List Instr := [.mov 6 15,.mov 15 16,.mov 16 6]
def finish : List Arith := [.imm 9 1,.bin .add 15 16 9]
def code : Code :=
  .seq (block (prepare.map Arith.instr))
    (.seq cloneCode (.seq (block (redirectSetup.map Arith.instr))
      (.seq (.loop rFuel bodyR)
        (.seq (block swap) (.seq linkCode
          (.seq (.prim (.mov 15 22)) (.seq linkCode (block (finish.map Arith.instr)))))))))

structure CloneReady (s : CleanRAMMachine.State w) (base : ℕ)
    (p cur clone q : Fin N) (c : Fin 4) (f len : ℕ) : Prop where
  baseReg : regVal s 13=base
  target : regVal s 15=clone.val
  source : regVal s 16=q.val
  lengthReg : regVal s 17=len
  fuel : regVal s 19=f
  stop : regVal s 20=p.val
  symbol : regVal s 21=c.val
  last : regVal s 22=cur.val

structure Exit (s : CleanRAMMachine.State w) (cur : Fin N) (live writes : ℕ) : Prop where
  last : regVal s 22=cur.val
  count : regVal s 15=live
  writesReg : regVal s 4=writes

omit [NeZero N] in
theorem prepare_runs (s : CleanRAMMachine.State w) (base : ℕ) (p cur clone q : Fin N)
    (c : Fin 4) (f len : ℕ) (hfit : base+8*N<2^w)
    (hcl : clone.val=cur.val+1)
    (h0 : regVal s 0=p.val) (h1 : regVal s 1=c.val) (h13 : regVal s 13=base)
    (h15 : regVal s 15=cur.val) (h16 : regVal s 16=q.val)
    (h17 : regVal s 17=len) (h19 : regVal s 19=f) :
    ∃ t,Runs (block (prepare.map Arith.instr)) s t 13 ∧
      CloneReady t base p cur clone q c f len ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hp := p.isLt
  have hc := cur.isLt
  have hclone := clone.isLt
  have ha := c.isLt
  have h0W : 0<2^w := by omega
  have h1W : 1<2^w := by omega
  have hpW : p.val<2^w := by omega
  have hcW : cur.val<2^w := by omega
  have hclW : cur.val+1<2^w := by omega
  have haW : c.val<2^w := by omega
  have hs : Safe w prepare (regVal s) := by
    simp [prepare,Safe,Arith.result,Arith.update,Arith.dst,natEval,h0,h1,h15,
      h0W,h1W,hpW,hcW,hclW,haW]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines prepare s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [prepare,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      h0,h1,h13,h15,h16,h17,h19,hcl]

theorem clone_preserves (r : Reg) (hr : 6<r.val) : preserves r cloneCode := by
  have h0 : r≠0 := by intro e; subst r; simp at hr
  have h1 : r≠1 := by intro e; subst r; simp at hr
  have h2 : r≠2 := by intro e; subst r; simp at hr
  have h3 : r≠3 := by intro e; subst r; simp at hr
  have h4 : r≠4 := by intro e; subst r; simp at hr
  have h5 : r≠5 := by intro e; subst r; simp at hr
  have h6 : r≠6 := by intro e; subst r; simp at hr
  simp [cloneCode,cloneSetup,CleanRAMCopy.code,CleanRAMCopy.body,CleanRAMCopy.bodyInstrs,
    block,preserves,preservesInstr,Arith.instr,h0,h1,h2,h3,h4,h5,h6]

theorem link_preserves (r : Reg) (h5 : r≠5) (h6 : r≠6) :
    preserves r linkCode := by
  simp [linkCode,linkSetup,block,preserves,preservesInstr,Arith.instr,h5,h6]

theorem loop_preserves (r : Reg) (hr : 14<r.val) :
    preserves r (.loop rFuel bodyR) := by
  have h0 : r≠0 := by intro e; subst r; simp at hr
  have h3 : r≠3 := by intro e; subst r; simp at hr
  have h4 : r≠4 := by intro e; subst r; simp at hr
  have h5 : r≠5 := by intro e; subst r; simp at hr
  have h6 : r≠6 := by intro e; subst r; simp at hr
  have h7 : r≠7 := by intro e; subst r; simp at hr
  simp [bodyR,readEq,readRow,CleanSuffixRAMWalkLoop.stepCase_eq,
    CleanSuffixRAMWalkLoop.stepL,CleanSuffixRAMWalkLoop.zeroCase_eq,CleanSuffixRAMWalkLoop.zeroL,
    CleanSuffixRAMWalkLoop.stopCase,rP,rC,rFuel,rCnt,rAddr,rTmp,rTmp2,rOne,rStride,
    rTwo,rBase,rQ1,CleanSuffixRAMWalkLoop.rCur1,block,preserves,preservesInstr,h0,h3,h4,h5,h6,h7]

omit [NeZero N] in
theorem redirect_setup_runs (s : CleanRAMMachine.State w) (base : ℕ)
    (p cur clone q : Fin N) (c : Fin 4) (f len : ℕ) (hfit : base+8*N<2^w)
    (hr : CloneReady s base p cur clone q c f len) :
    ∃ t,Runs (block (redirectSetup.map Arith.instr)) s t 23 ∧
      regVal t 0=p.val ∧ regVal t 1=c.val ∧ regVal t 2=clone.val ∧
      regVal t 3=f ∧ regVal t 4=0 ∧ regVal t 9=1 ∧ regVal t 10=8 ∧
      regVal t 11=2 ∧ regVal t 12=clone.val+1 ∧ regVal t 13=base ∧
      regVal t 14=q.val+1 ∧ regVal t 15=clone.val ∧ regVal t 16=q.val ∧
      regVal t 22=cur.val ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hp := p.isLt
  have hcl := clone.isLt
  have hq := q.isLt
  have ha := c.isLt
  have hf : f<2^w := hr.fuel ▸ (s.get 19).isLt
  have hpW : p.val<2^w := by omega
  have hclW : clone.val<2^w := by omega
  have hcl1W : clone.val+1<2^w := by omega
  have hq1W : q.val+1<2^w := by omega
  have haW : c.val<2^w := by omega
  have h0W : 0<2^w := by omega
  have h1W : 1<2^w := by omega
  have h2W : 2<2^w := by omega
  have h8W : 8<2^w := by omega
  have hs : Safe w redirectSetup (regVal s) := by
    simp [redirectSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.stop,hr.symbol,hr.target,hr.source,hr.fuel,
      hf,hpW,hclW,hcl1W,hq1W,haW,h0W,h1W,h2W,h8W]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines redirectSetup s hs
  refine ⟨t,ht,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hm,hb⟩ <;> rw [hv] <;>
    simp [redirectSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.stop,hr.symbol,hr.target,hr.source,hr.fuel,hr.baseReg,hr.last]

omit [NeZero N] in
theorem finish_runs (s : CleanRAMMachine.State w) (cur clone : Fin N) (K : ℕ)
    (hfit : clone.val+1<2^w)
    (h16 : regVal s 16=clone.val) (h22 : regVal s 22=cur.val)
    (h4 : regVal s 4=K) :
    ∃ t,Runs (block (finish.map Arith.instr)) s t 5 ∧
      Exit t cur (clone.val+1) K ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h1 : 1<2^w := by omega
  have hs : Safe w finish (regVal s) := by
    simp [finish,Safe,Arith.result,Arith.update,Arith.dst,natEval,h16,hfit,h1]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines finish s hs
  refine ⟨t,ht,⟨?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [finish,calculate,Arith.result,Arith.update,Arith.dst,natEval,h16,h22,h4]

set_option maxHeartbeats 1500000 in
theorem clone_branch_runs (s : CleanRAMMachine.State w) (base : ℕ) (a : Arr N)
    (p cur clone q : Fin N) (c : Fin 4) (f len : ℕ)
    (hfit : base+8*N<2^w) (hcl : clone.val=cur.val+1) (hne : clone≠q)
    (hlen : len<2^w) (hm : MemFrame base a s.mem)
    (h0 : regVal s 0=p.val) (h1 : regVal s 1=c.val) (h13 : regVal s 13=base)
    (h15 : regVal s 15=cur.val) (h16 : regVal s 16=q.val)
    (h17 : regVal s 17=len) (h19 : regVal s 19=f) :
    let r := redirectA (cloneA a clone q len) clone q c f p
    ∃ t k,Runs code s t k ∧ k≤30*r.2.2+233 ∧
      MemFrame base (setLinkA (setLinkA r.1 q clone) cur clone) t.mem ∧
      Exit t cur (cur.val+2) r.2.2 ∧
      (∀ x,¬Region N base x → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  let r := redirectA (cloneA a clone q len) clone q c f p
  have hcllt := clone.isLt
  have hq := q.isLt
  have hf : f<2^w := h19 ▸ (s.get 19).isLt
  have hK : r.2.2<2^w := (redirectA_count_le _ _ _ _ _ _).trans_lt hf
  obtain ⟨u,hu,hur,hum,hub⟩ :=
    prepare_runs s base p cur clone q c f len hfit hcl h0 h1 h13 h15 h16 h17 h19
  obtain ⟨v,hv,hvm,hvf,hvb⟩ :=
    clone_runs u base a clone q len hne hfit hlen (hum.symm ▸ hm) hur.baseReg hur.target hur.source hur.lengthReg
  have hreg (r : Reg) (hr : 6<r.val) : regVal v r=regVal u r :=
    congrArg Fin.val (run_frame hv (clone_preserves r hr))
  have hvr : CloneReady v base p cur clone q c f len :=
    ⟨(hreg 13 (by decide)).trans hur.baseReg,(hreg 15 (by decide)).trans hur.target,
      (hreg 16 (by decide)).trans hur.source,(hreg 17 (by decide)).trans hur.lengthReg,
      (hreg 19 (by decide)).trans hur.fuel,(hreg 20 (by decide)).trans hur.stop,
      (hreg 21 (by decide)).trans hur.symbol,(hreg 22 (by decide)).trans hur.last⟩
  obtain ⟨z,hz,hz0,hz1,hz2,hz3,hz4,hz9,hz10,hz11,hz12,hz13,hz14,hz15,hz16,hz22,hzm,hzb⟩ :=
    redirect_setup_runs v base p cur clone q c f len hfit hvr
  obtain ⟨b,k,hb,hbm,_,hb4,_,hb13,_,_,hbb,hbf,hk⟩ :=
    redirect_loop_runs base (cloneA a clone q len) clone q p c f r.2.2 0 z r.1 r.2.1
      hfit.le (hzm.symm ▸ hvm) hz0 hz13 hz14 hz1 hz2 hz12 hz3 hz4 hz9 hz11 hz10 hK (by omega)
      (by simp [r])
  have hb15 : regVal b 15=clone.val :=
    (congrArg Fin.val (run_frame hb (loop_preserves 15 (by decide)))).trans hz15
  have hb16 : regVal b 16=q.val :=
    (congrArg Fin.val (run_frame hb (loop_preserves 16 (by decide)))).trans hz16
  have hb22 : regVal b 22=cur.val :=
    (congrArg Fin.val (run_frame hb (loop_preserves 22 (by decide)))).trans hz22
  let d := execBlock swap b
  have hd : Runs (block swap) b d 7 := block_runs _ _
  have hd15 : regVal d 15=q.val := by
    simpa [d,swap,execBlock,Instr.exec,regVal,State.get,State.put,Function.update] using hb16
  have hd16 : regVal d 16=clone.val := by
    simpa [d,swap,execBlock,Instr.exec,regVal,State.get,State.put,Function.update] using hb15
  have hd13 : regVal d 13=base := by
    exact (congrArg Fin.val (run_frame hd (by simp [swap,block,preserves,preservesInstr]))).trans hb13
  obtain ⟨e,he,hem,hef,heb⟩ := link_runs d base r.1 q clone hfit hbm hd13 hd15 hd16
  have he16 : regVal e 16=clone.val :=
    (congrArg Fin.val (run_frame he (link_preserves 16 (by decide) (by decide)))).trans hd16
  have he22 : regVal e 22=cur.val :=
    (congrArg Fin.val (run_frame he (link_preserves 22 (by decide) (by decide)))).trans
      ((congrArg Fin.val (run_frame hd (by simp [swap,block,preserves,preservesInstr]))).trans hb22)
  have he13 : regVal e 13=base :=
    (congrArg Fin.val (run_frame he (link_preserves 13 (by decide) (by decide)))).trans hd13
  let g := (Instr.mov 15 22).exec e
  have hg : Runs (.prim (.mov 15 22)) e g 1 := Runs.prim _ _
  have hg15 : regVal g 15=cur.val := he22
  have hg16 : regVal g 16=clone.val := by simpa [g,Instr.exec,at_put_other] using he16
  have hg13 : regVal g 13=base := by simpa [g,Instr.exec,at_put_other] using he13
  obtain ⟨j,hj,hjm,hjf,hjb⟩ :=
    link_runs g base (setLinkA r.1 q clone) cur clone hfit hem hg13 hg15 hg16
  have hj16 : regVal j 16=clone.val :=
    (congrArg Fin.val (run_frame hj (link_preserves 16 (by decide) (by decide)))).trans hg16
  have hj22 : regVal j 22=cur.val :=
    (congrArg Fin.val (run_frame hj (link_preserves 22 (by decide) (by decide)))).trans
      (by change regVal (e.put 15 (e.get 22)) 22=_; rw [at_put_other _ _ _ _ (by decide)]; exact he22)
  have hj4 : regVal j 4=r.2.2 := by
    have he4 : regVal e 4=r.2.2 :=
      (congrArg Fin.val (run_frame he (link_preserves 4 (by decide) (by decide)))).trans
        ((congrArg Fin.val (run_frame hd (by simp [swap,block,preserves,preservesInstr]))).trans hb4)
    exact (congrArg Fin.val (run_frame hj (link_preserves 4 (by decide) (by decide)))).trans
      (by change regVal (e.put 15 (e.get 22)) 4=_; rw [at_put_other _ _ _ _ (by decide)]; exact he4)
  obtain ⟨t,ht,htr,htm,htb⟩ :=
    finish_runs j cur clone r.2.2 (by omega) hj16 hj22 hj4
  have hrun : Runs code s t (1+13+(1+119+(1+23+(1+k+(1+7+(1+13+(1+1+(1+13+5)))))))) :=
    Runs.seq hu (Runs.seq hv (Runs.seq hz (Runs.seq hb
      (Runs.seq hd (Runs.seq he (Runs.seq hg (Runs.seq hj ht)))))))
  refine ⟨t,_,hrun,?_,htm.symm ▸ hjm,?_,?_,htb.trans (hjb.trans (heb.trans (hbb.trans (hzb.trans (hvb.trans hub)))))⟩
  · change _ ≤ 30*r.2.2+233
    omega
  · have heq : clone.val+1=cur.val+2 := by omega
    rwa [heq] at htr
  · intro x hx
    rw [htm,hjf _ (outside_row cur x hx),show g.mem=e.mem from rfl,
      hef _ (outside_row q x hx),show d.mem=b.mem from rfl,hbf _ hx,hzm,
      hvf _ (outside_row clone x hx),hum]

#print axioms clone_branch_runs
end AssemblyP1.CleanSuffixRAMFinishClone

