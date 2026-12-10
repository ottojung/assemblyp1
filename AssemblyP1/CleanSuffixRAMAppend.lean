import AssemblyP1.CleanSuffixRAMAppendFrame

/-! One complete append of a DNA symbol to the suffix automaton.
The machine allocates the current row, performs the missing-transition
walk, and executes finishA. Counts are actual writes, not loop fuel. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMAppend
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayWalk CleanSuffixArrayStep
open CleanSuffixRAMWalk CleanSuffixRAMRedirect CleanSuffixRAMRows CleanSuffixRAMAllocate
open CleanSuffixRAMFinishClone (Exit)
open CleanSuffixRAMAppendFacts CleanSuffixRAMAppendFrame
variable {N : ℕ} [NeZero N] {w : ℕ}

def save : List Instr := [.mov 20 0,.mov 21 1,.mov 17 19]
def setup : List Arith :=
  [.imm 6 0,.bin .add 0 20 6,.bin .add 1 21 6,.bin .add 2 15 6,
   .bin .add 3 19 6,.imm 4 0,.imm 9 1,.imm 10 8,.imm 11 2,
   .bin .add 12 15 9,.imm 14 0]
def code : Code :=
  .seq (block save) (.seq pushCode (.seq (block (setup.map Arith.instr))
    (.seq (.loop rFuel bodyR) (.seq (.prim (.mov 23 4)) CleanSuffixRAMFinish.code))))

structure WalkInput (s : CleanRAMMachine.State w) (base : ℕ) (last cur : Fin N)
    (c : Fin 4) (f : ℕ) : Prop where
  baseReg : regVal s 13=base
  current : regVal s 15=cur.val
  fuel : regVal s 19=f
  start : regVal s 20=last.val
  symbol : regVal s 21=c.val

omit [NeZero N] in
theorem setup_runs (s : CleanRAMMachine.State w) (base : ℕ)
    (last cur : Fin N) (c : Fin 4) (f : ℕ) (hfit : base+8*N< 2^w)
    (hr : WalkInput s base last cur c f) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 23 ∧
      regVal t 0=last.val ∧ regVal t 1=c.val ∧ regVal t 2=cur.val ∧
      regVal t 3=f ∧ regVal t 4=0 ∧ regVal t 9=1 ∧ regVal t 10=8 ∧
      regVal t 11=2 ∧ regVal t 12=cur.val+1 ∧ regVal t 13=base ∧
      regVal t 14=0 ∧ regVal t 15=cur.val ∧ regVal t 19=f ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hl := last.isLt
  have hcur := cur.isLt
  have hc := c.isLt
  have hf : f< 2^w := hr.fuel ▸ (s.get 19).isLt
  have hlW : last.val< 2^w := by omega
  have hcW : c.val< 2^w := by omega
  have hcurW : cur.val< 2^w := by omega
  have hcur1W : cur.val+1< 2^w := by omega
  have h0W : 0< 2^w := by omega
  have h1W : 1< 2^w := by omega
  have h2W : 2< 2^w := by omega
  have h8W : 8< 2^w := by omega
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.start,hr.symbol,hr.current,hr.fuel,hlW,hcW,hcurW,hcur1W,hf,h0W,h1W,h2W,h8W]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines setup s hs
  refine ⟨t,ht,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hm,hb⟩ <;> rw [hv] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.start,hr.symbol,hr.current,hr.fuel,hr.baseReg]

set_option maxHeartbeats 1500000 in
theorem append_runs (s : CleanRAMMachine.State w) (base : ℕ) (a : Arr N)
    (last cur clone : Fin N) (m : ℕ) (c : Fin 4)
    (hfit : base+8*N< 2^w) (hmW : m+2< 2^w)
    (hcl : clone.val=cur.val+1)
    (hi : Inv a.toFun cur.val m last) (hlens : ∀ v : Fin N,(a.get v).len≤ max 1 m)
    (hm : MemFrame base a s.mem)
    (h0 : regVal s 0=last.val) (h1 : regVal s 1=c.val)
    (h13 : regVal s 13=base) (h15 : regVal s 15=cur.val) (h19 : regVal s 19=m+1) :
    let r := extendA a last cur.val m cur clone c (m+1) (m+1)
    ∃ t k,Runs code s t k ∧ k≤30*(r.2.2.2.1+r.2.2.2.2)+500 ∧
      MemFrame base r.1 t.mem ∧ Exit t cur r.2.2.1 r.2.2.2.2 ∧
      regVal t 23=r.2.2.2.1 ∧
      (∀ v : Fin N,(r.1.get v).len≤ m+1) ∧
      (∀ x,¬ Region N base x → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only [extendA]
  let b := pushA a cur m
  let r := walkA b cur c (m+1) last
  let fin := finishA r.1 r.2.1 cur.val m cur clone c (m+1)
  obtain ⟨hrInv,hstop,hrlen,hrq⟩ := push_walk_facts a last cur clone m c hi hcl hlens
  have hrlen' : ∀ v : Fin N,(r.1.get v).len+1< 2^w := by
    intro v
    have hh : (r.1.get v).len ≤ m+1 := hrlen v
    omega
  have hkfit : r.2.2< 2^w := (walkA_count_le _ _ _ _ _).trans_lt (by omega)
  let u := execBlock save s
  have hu : Runs (block save) s u 7 := block_runs _ _
  have hu17 : regVal u 17=m+1 := by
    simpa [u,save,execBlock,Instr.exec,regVal,State.get,State.put,Function.update] using h19
  have huR : WalkInput u base last cur c (m+1) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa [u,save,execBlock,Instr.exec,at_put_other] using h13
    · simpa [u,save,execBlock,Instr.exec,at_put_other] using h15
    · simpa [u,save,execBlock,Instr.exec,at_put_other] using h19
    · simpa [u,save,execBlock,Instr.exec,regVal,State.get,State.put,Function.update] using h0
    · simpa [u,save,execBlock,Instr.exec,regVal,State.get,State.put,Function.update] using h1
  obtain ⟨v,hv,hvm,hvf,hvb⟩ :=
    push_runs u base a cur m hfit (by omega) hm huR.baseReg huR.current hu17
  have hreg (q : Reg) (hq : 6<q.val) : regVal v q=regVal u q :=
    congrArg Fin.val (run_frame hv (push_preserves q hq))
  have hvR : WalkInput v base last cur c (m+1) :=
    ⟨(hreg 13 (by decide)).trans huR.baseReg,(hreg 15 (by decide)).trans huR.current,
      (hreg 19 (by decide)).trans huR.fuel,(hreg 20 (by decide)).trans huR.start,
      (hreg 21 (by decide)).trans huR.symbol⟩
  obtain ⟨z,hz,hz0,hz1,hz2,hz3,hz4,hz9,hz10,hz11,hz12,hz13,hz14,hz15,hz19,hzm,hzb⟩ :=
    setup_runs v base last cur c (m+1) hfit hvR
  obtain ⟨j,k,hj,hjm,hj0,hj4,_,hj13,_,_,hjb,hjf,hk⟩ :=
    walk_region_runs base b cur last c (m+1) r.2.2 0 z r.1 r.2.1
      hfit.le (hzm.symm ▸ hvm) hz0 hz13 hz14 hz1 hz2 hz12 hz3 hz4 hz9 hz11 hz10 hkfit (by omega)
      (by simp [r])
  have hjReg (q : Reg) (h0 : q≠0) (h3 : q≠3) (h4 : q≠4) (h5 : q≠5) (h6 : q≠6) (h7 : q≠7) :
      regVal j q=regVal z q := congrArg Fin.val (run_frame hj (walk_preserves q h0 h3 h4 h5 h6 h7))
  let d := (Instr.mov 23 4).exec j
  have hd : Runs (.prim (.mov 23 4)) j d 1 := Runs.prim _ _
  have hd23 : regVal d 23=r.2.2 := hj4
  have hdReg (q : Reg) (hq : q≠23) : regVal d q=regVal j q :=
    congrArg Fin.val (run_frame hd hq)
  obtain ⟨t,l,ht,hl,htm,htr,htf,htb⟩ :=
    CleanSuffixRAMFinish.finish_runs d base r.1 r.2.1 cur clone m c hfit hcl hjm hrlen' hrq
      ((hdReg 0 (by decide)).trans hj0)
      ((hdReg 1 (by decide)).trans ((hjReg 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hz1))
      ((hdReg 13 (by decide)).trans hj13)
      ((hdReg 15 (by decide)).trans ((hjReg 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hz15))
      ((hdReg 19 (by decide)).trans ((hjReg 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hz19))
      ((hdReg 10 (by decide)).trans ((hjReg 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hz10))
      ((hdReg 11 (by decide)).trans ((hjReg 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hz11))
  have h23 : regVal t 23=r.2.2 :=
    (congrArg Fin.val (run_frame ht (finish_preserves 23 (by decide)))).trans hd23
  have hrun : Runs code s t (1+7+(1+79+(1+23+(1+k+(1+1+l))))) :=
    Runs.seq hu (Runs.seq hv (Runs.seq hz (Runs.seq hj (Runs.seq hd ht))))
  refine ⟨t,_,hrun,?_,htm,htr,h23,?_,?_,htb.trans (hjb.trans (hzb.trans hvb))⟩
  · change _ ≤30*(r.2.2+fin.2.2)+500
    change l≤30*fin.2.2+336 at hl
    omega
  · exact finish_len_bound r.1 r.2.1 cur clone m c hrlen
  · intro x hx
    rw [htf _ hx,show d.mem=j.mem from rfl,hjf _ hx,hzm,hvf _ (outside_row cur x hx)]
    rfl

#print axioms append_runs
end AssemblyP1.CleanSuffixRAMAppend

