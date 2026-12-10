import AssemblyP1.CleanSuffixRAMLabelRead

/-! One bucket-chain node: choose its exact threshold, write the label,
and follow its stored next pointer. The only modified word is its label. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMLabelStep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMPlacement CleanRAMRegisterFrame
open CleanSuffixLinkThreshold CleanSuffixRAMForest CleanSuffixRAMBucketMem
open CleanSuffixRAMLabelChoice CleanSuffixRAMLabelRead
open CleanRAMCopy (Outside)
variable {w K : ℕ}

def addresses : List Arith := [.bin .add 5 29 0,.bin .add 8 25 0]
def finish : List Instr := [.store 5 9,.load 18 8]
def finishCode : Code := .seq (block (addresses.map Arith.instr)) (block finish)
def body : Code := .seq CleanSuffixRAMLabelRead.code (.seq CleanSuffixRAMLabelChoice.code finishCode)

theorem choice_preserves (r : Reg) (h5 : r≠5) (h9 : r≠9) (h10 : r≠10) (h11 : r≠11) :
    preserves r CleanSuffixRAMLabelChoice.code := by
  simp [CleanSuffixRAMLabelChoice.code,flags,choose,rootCode,selfCode,parentCode,
    block,preserves,preservesInstr,Arith.instr,h5,h9,h10,h11]

theorem finish_preserves (r : Reg) (h5 : r≠5) (h8 : r≠8) (h18 : r≠18) :
    preserves r finishCode := by
  simp [finishCode,addresses,finish,block,preserves,preservesInstr,Arith.instr,h5,h8,h18]

theorem body_preserves (r : Reg)
    (h0 : r≠0) (h5 : r≠5) (h6 : r≠6) (h7 : r≠7) (h8 : r≠8)
    (h9 : r≠9) (h10 : r≠10) (h11 : r≠11) (h18 : r≠18) :
    preserves r body := by
  exact ⟨read_preserves r h0 h5 h6 h7 h8,
    choice_preserves r h5 h9 h10 h11,finish_preserves r h5 h8 h18⟩

theorem finish_runs (s : State w) (next labels : ℕ) (v : Fin K) (value ptr : ℕ)
    (hn : next+K<2^w) (hl : labels+K<2^w)
    (hsep : next+K≤ labels ∨ labels+K≤ next) (hp : ptr<2^w)
    (h0 : regVal s 0=v.val) (h25 : regVal s 25=next) (h29 : regVal s 29=labels)
    (h9 : regVal s 9=value) (hm : s.mem (encode w (next+v.val))=encode w ptr) :
    ∃ t,Runs finishCode s t 11 ∧ regVal t 18=ptr ∧
      t.mem (encode w (labels+v.val))=encode w value ∧
      (∀ x,x≠encode w (labels+v.val) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hv := v.isLt
  have haddr : labels+v.val<2^w := by omega
  have hnaddr : next+v.val<2^w := by omega
  have hs : Safe w addresses (regVal s) := by
    simp [addresses,Safe,Arith.result,Arith.update,Arith.dst,natEval,h0,h25,h29,haddr,hnaddr]
  obtain ⟨u,hu,hreg,hum,hub⟩ := block_refines addresses s hs
  have hu5 : regVal u 5=labels+v.val := by
    rw [hreg]; simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h0,h29]
  have hu8 : regVal u 8=next+v.val := by
    rw [hreg]; simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h0,h25]
  have hu9 : regVal u 9=value := by rw [hreg]; simp [addresses,calculate,Arith.update,Arith.dst,h9]
  have hval : value<2^w := h9 ▸ (s.get 9).isLt
  let z := (Instr.store 5 9).exec u
  let t := (Instr.load 18 8).exec z
  have hzm : z.mem=Function.update u.mem (encode w (labels+v.val)) (encode w value) := by
    change Function.update u.mem (u.get 5) (u.get 9)=_
    rw [get_of_regVal u 5 _ hu5 haddr,get_of_regVal u 9 _ hu9 hval]
  have hptr : regVal t 18=ptr := by
    change regVal (z.put 18 (z.mem (z.get 8))) 18=_
    rw [at_put_same]
    have hz8 : z.get 8=u.get 8 := rfl
    rw [hz8,get_of_regVal u 8 _ hu8 hnaddr,hzm,Function.update_of_ne,hum,hm,encode_exact _ _ hp]
    exact addr_ne _ _ hnaddr haddr (by omega)
  refine ⟨t,Runs.seq hu (block_runs finish u),hptr,?_,?_,hub⟩
  · change z.mem (encode w (labels+v.val))=_
    rw [hzm,Function.update_self]
  · intro x hx
    change z.mem x=_
    rw [hzm,Function.update_of_ne hx,hum]

theorem body_runs (s : State w) (base next labels ell M : ℕ) (F : LinkForest K)
    (v : Fin K) (vs : List (Fin K))
    (hr : Input s base next labels ell (F.len v) (v.val+1))
    (hroot : F.root.val=0) (hf : base+8*K<2^w) (hn : next+K<2^w) (hl : labels+K<2^w)
    (hsep : next+K≤ labels ∨ labels+K≤ next)
    (hm : ForestAt s base F) (hlen : ∀ q,F.len q≤M) (hM : M<2^w)
    (hb : BelowAt s labels F ell (F.len v)) (hc : ChainAt s.mem next (v::vs)) :
    ∃ t k,Runs body s t k ∧ k≤58 ∧
      Input t base next labels ell (F.len v) (headVal vs) ∧ LabelAt t labels F ell v ∧
      (∀ x,x≠encode w (labels+v.val) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hum,hub⟩ :=
    read_runs s base next labels ell F v hr hf hm (by have := hlen v; omega)
      (by have := hlen (F.link v); omega)
  have hbu : BelowAt u labels F ell (F.len v) := by
    intro q hq
    unfold LabelAt
    rw [hum]
    exact hb q hq
  obtain ⟨z,k,hz,hk,hz9,hzm,hzb⟩ :=
    choice_runs u labels ell F v hur hroot hl (by have := v.isLt; omega) hbu
  have hzr (r : Reg) (h5 : r≠5) (h9 : r≠9) (h10 : r≠10) (h11 : r≠11) :
      regVal z r=regVal u r := congrArg Fin.val (run_frame hz (choice_preserves r h5 h9 h10 h11))
  have hu25 : regVal u 25=next :=
    (congrArg Fin.val (run_frame hu (read_preserves 25 (by decide) (by decide) (by decide) (by decide) (by decide)))).trans hr.nextReg
  have hnext : z.mem (encode w (next+v.val))=encode w (headVal vs) := by
    rw [hzm,hum]
    exact hc.1
  obtain ⟨t,ht,ht18,htl,htf,htb⟩ :=
    finish_runs z next labels v (F.threshold v ell).val (headVal vs) hn hl hsep
      (by have := head_le vs; omega)
      ((hzr 0 (by decide) (by decide) (by decide) (by decide)).trans hur.current)
      ((hzr 25 (by decide) (by decide) (by decide) (by decide)).trans hu25)
      ((hzr 29 (by decide) (by decide) (by decide) (by decide)).trans hur.table)
      hz9 hnext
  have hrun : Runs body s t (1+33+(1+k+11)) := Runs.seq hu (Runs.seq hz ht)
  have hreg (r : Reg) (h0 : r≠0) (h5 : r≠5) (h6 : r≠6) (h7 : r≠7) (h8 : r≠8)
      (h9 : r≠9) (h10 : r≠10) (h11 : r≠11) (h18 : r≠18) :
      regVal t r=regVal s r :=
    congrArg Fin.val (run_frame hrun (body_preserves r h0 h5 h6 h7 h8 h9 h10 h11 h18))
  refine ⟨t,_,hrun,by omega,⟨?_,?_,?_,?_,?_,ht18⟩,htl,?_,htb.trans (hzb.trans hub)⟩
  · exact (hreg 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.baseReg
  · exact (hreg 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.nextReg
  · exact (hreg 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.table
  · exact (hreg 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.threshold
  · exact (hreg 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.lengthReg
  · intro x hx
    rw [htf _ hx,hzm,hum]

#print axioms body_runs
end AssemblyP1.CleanSuffixRAMLabelStep
