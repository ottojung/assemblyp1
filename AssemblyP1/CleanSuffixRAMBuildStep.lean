import AssemblyP1.CleanSuffixRAMAppend

/-! The actual outer-loop body: load a symbol, append, store its prefix
state ID, and advance both cursors. The input and output regions are
separate from the suffix rows. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMBuildStep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayWalk CleanSuffixArrayStep CleanSuffixArrayBuild
open CleanSuffixRAMWalk CleanSuffixRAMRedirect CleanSuffixRAMRows CleanSuffixRAMAllocate
open CleanSuffixRAMAppendFrame
variable {N : ℕ} [NeZero N] {w : ℕ}

theorem append_preserves (r : Reg) (hr : r=13 ∨ r=19 ∨ 24≤r.val) :
    preserves r CleanSuffixRAMAppend.code := by
  have hne (q : Reg) (hq : q.val<13 ∨ (13<q.val ∧ q.val<19) ∨ (19<q.val ∧ q.val<24)) : r≠q := by
    intro he
    subst q
    rcases hr with rfl|rfl|hh
    · simp at hq
    · simp at hq
    · omega
  have hp : 6<r.val := by rcases hr with rfl|rfl|hh <;> omega
  have hf : r=13 ∨ r=19 ∨ 23≤r.val := by rcases hr with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega))
  simp only [CleanSuffixRAMAppend.code,preserves]
  refine ⟨?_,push_preserves r hp,?_,walk_preserves r (hne 0 (by decide)) (hne 3 (by decide)) (hne 4 (by decide)) (hne 5 (by decide)) (hne 6 (by decide)) (hne 7 (by decide)),hne 23 (by decide),finish_preserves r hf⟩
  · simp [CleanSuffixRAMAppend.save,block,preserves,preservesInstr,hne 20 (by decide),hne 21 (by decide),hne 17 (by decide)]
  · simp [CleanSuffixRAMAppend.setup,block,preserves,preservesInstr,Arith.instr,hne 6 (by decide),hne 0 (by decide),hne 1 (by decide),hne 2 (by decide),hne 3 (by decide),hne 4 (by decide),hne 9 (by decide),hne 10 (by decide),hne 11 (by decide),hne 12 (by decide),hne 14 (by decide)]

def advance : List Arith := [.imm 6 1,.bin .add 24 24 6,.bin .add 25 25 6,.bin .sub 26 26 6,.bin .add 19 19 6,.imm 6 0,.bin .add 0 22 6]
def body : Code := .seq (.prim (.load 1 24)) (.seq CleanSuffixRAMAppend.code (.seq (.prim (.store 25 22)) (block (advance.map Arith.instr))))

structure Ready (s : CleanRAMMachine.State w) (base inp out left : ℕ) (b : Build N) : Prop where
  baseReg : regVal s 13=base
  inputReg : regVal s 24=inp
  outputReg : regVal s 25=out
  leftReg : regVal s 26=left
  lastReg : regVal s 0=b.last.val
  liveReg : regVal s 15=b.live
  lengthReg : regVal s 19=b.len+1

omit [NeZero N] in
theorem advance_runs (s : CleanRAMMachine.State w) (base inp out left : ℕ) (b : Build N)
    (hfit : inp+1<2^w) (hofit : out+1<2^w) (hmfit : b.len+1<2^w)
    (hbase : regVal s 13=base) (hin : regVal s 24=inp) (hout : regVal s 25=out)
    (hl : regVal s 26=left+1) (h19 : regVal s 19=b.len) (h22 : regVal s 22=b.last.val) (h15 : regVal s 15=b.live) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 15 ∧ Ready t base (inp+1) (out+1) left b ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h0 : 0<2^w := by omega
  have h1 : 1<2^w := by omega
  have hl' : left<2^w := by have h := (s.get 26).isLt; change regVal s 26<2^w at h; omega
  have hlast : b.last.val<2^w := h22 ▸ (s.get 22).isLt
  have hs : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,h0,h1,hin,hout,hl,h19,h22,hfit,hofit,hmfit,hl',hlast]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines advance s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;> simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hbase,hin,hout,hl,h19,h22,h15]

set_option maxHeartbeats 1500000 in
theorem body_runs (s : CleanRAMMachine.State w) (base inp out left : ℕ) (b : Build N) (c : Fin 4)
    (hr : Ready s base inp out (left+1) b) (hv : Valid b)
    (hlens : ∀ v : Fin N,(b.store.get v).len ≤ max 1 b.len)
    (hcap : b.live+2≤N) (hfit : base+8*N<2^w) (hmfit : b.len+2<2^w)
    (hifit : inp+1<2^w) (hofit : out+1<2^w)
    (hm : MemFrame base b.store s.mem) (hin : s.mem (encode w inp)=encode w c.val)
    (hosep : ¬ Region N base (encode w out)) :
    ∃ t k,Runs body s t k ∧ k≤30*((step b c).writes-b.writes)+520 ∧
      Ready t base (inp+1) (out+1) left (step b c) ∧
      MemFrame base (step b c).store t.mem ∧
      (∀ v : Fin N,((step b c).store.get v).len ≤ max 1 (step b c).len) ∧
      t.mem (encode w out)=encode w (step b c).last.val ∧
      (∀ x,¬ Region N base x → x≠encode w out → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  let cur : Fin N := ⟨b.live,by omega⟩
  let clone : Fin N := ⟨b.live+1,by omega⟩
  let r := extendA b.store b.last b.live b.len cur clone c (b.len+1) (b.len+1)
  have hb : step b c = ⟨r.1,r.2.1,r.2.2.1,b.len+1,b.ends.push r.2.1,b.writes+r.2.2.2.1+r.2.2.2.2,b.walks+r.2.2.2.1⟩ := by simp [step,hcap,r,cur,clone]
  let u := (Instr.load 1 24).exec s
  have hu : Runs (.prim (.load 1 24)) s u 1 := Runs.prim _ _
  have haddr := CleanRAMPlacement.get_of_regVal s 24 inp hr.inputReg (by omega)
  have hu1 : regVal u 1=c.val := by
    change (s.mem (s.get 24)).val=_
    rw [haddr,hin,encode_exact _ _ (by have := c.isLt; omega)]
  have ur (q : Reg) (hq : q≠1) : regVal u q=regVal s q := congrArg Fin.val (run_frame hu hq)
  obtain ⟨v,k,hvRun,hk,hvm,hex,_,hlen,hvf,hvb⟩ := CleanSuffixRAMAppend.append_runs u base b.store b.last cur clone b.len c hfit hmfit rfl hv.1 hlens hm
    ((ur 0 (by decide)).trans hr.lastReg) hu1 ((ur 13 (by decide)).trans hr.baseReg)
    ((ur 15 (by decide)).trans hr.liveReg) ((ur 19 (by decide)).trans hr.lengthReg)
  have vr (q : Reg) (hq : q=13 ∨ q=19 ∨ 24≤q.val) : regVal v q=regVal u q := congrArg Fin.val (run_frame hvRun (append_preserves q hq))
  have vv (q : Reg) (hq : q=13 ∨ q=19 ∨ 24≤q.val) (hne : q≠1) : regVal v q=regVal s q := (vr q hq).trans (ur q hne)
  have hv25 : regVal v 25=out := (vv 25 (by decide) (by decide)).trans hr.outputReg
  have ha := CleanRAMPlacement.get_of_regVal v 25 out hv25 (by omega)
  have hcurfit : cur.val<2^w := by have := cur.isLt; omega
  have hval := CleanRAMPlacement.get_of_regVal v 22 cur.val hex.last hcurfit
  let z := (Instr.store 25 22).exec v
  have hz : Runs (.prim (.store 25 22)) v z 1 := Runs.prim _ _
  have hzm : z.mem=Function.update v.mem (encode w out) (encode w cur.val) := by change Function.update v.mem (v.get 25) (v.get 22)=_; rw [ha,hval]
  have hzFrame : MemFrame base r.1 z.mem := by
    intro p off hoff
    rw [hzm,Function.update_of_ne]
    · exact hvm p off hoff
    · intro he
      exact hosep (he ▸ region_row hfit.le p off hoff)
  have hzr (q : Reg) : regVal z q=regVal v q := rfl
  have hlen' : (step b c).len=b.len+1 := step_len b c hcap
  have hzlast : regVal z 22=(step b c).last.val := by rw [hb]; exact hex.last
  have hzlive : regVal z 15=(step b c).live := by rw [hb]; exact hex.count
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs z base inp out left (step b c) hifit hofit (by omega)
    ((hzr 13).trans ((vv 13 (by decide) (by decide)).trans hr.baseReg))
    ((hzr 24).trans ((vv 24 (by decide) (by decide)).trans hr.inputReg))
    ((hzr 25).trans hv25) ((hzr 26).trans ((vv 26 (by decide) (by decide)).trans hr.leftReg))
    (by rw [hlen']; exact (hzr 19).trans ((vv 19 (by decide) (by decide)).trans hr.lengthReg)) hzlast hzlive
  refine ⟨t,1+1+(1+k+(1+1+15)),Runs.seq hu (Runs.seq hvRun (Runs.seq hz ht)),?_,htr,?_,?_,?_,?_,htb.trans hvb⟩
  · rw [hb]
    change k≤30*(r.2.2.2.1+r.2.2.2.2)+500 at hk
    dsimp only
    omega
  · rw [htm,hb]; exact hzFrame
  · intro p
    rw [hb]
    exact (hlen p).trans (by simp)
  · rw [htm,hzm,Function.update_self,hb]
    rfl
  · intro x hx hne
    rw [htm,hzm,Function.update_of_ne hne,hvf _ hx]
    rfl

#print axioms body_runs
#print axioms append_preserves
#print axioms advance_runs
end AssemblyP1.CleanSuffixRAMBuildStep
