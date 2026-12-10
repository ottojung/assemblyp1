import AssemblyP1.CleanSuffixRAMLabelChain

/-! One outer iteration: load the current length's bucket head, traverse
the chain, and advance the length index. No label array initialization
is required; each node is visited at its length. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMLabelBucket
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMPlacement CleanRAMRegisterFrame
open CleanSuffixLinkThreshold CleanSuffixBatch CleanSuffixRAMForest CleanSuffixRAMBucketMem
open CleanSuffixRAMLabelChoice CleanSuffixRAMLabelRead
open CleanRAMCopy (Outside)
variable {w K : ℕ}

def readHead : List Instr := [.bin .add 5 24 27,.load 18 5]
def advance : List Arith := [.imm 6 1,.bin .add 27 27 6,.bin .sub 26 26 6]
def body : Code := .seq (block readHead)
  (.seq CleanSuffixRAMLabelChain.code (block (advance.map Arith.instr)))

structure Ready (s : State w) (base heads next labels ell len left : ℕ) : Prop where
  baseReg : regVal s 13=base
  headsReg : regVal s 24=heads
  nextReg : regVal s 25=next
  table : regVal s 29=labels
  threshold : regVal s 30=ell
  lengthReg : regVal s 27=len
  count : regVal s 26=left

theorem head_runs (s : State w) (base heads next labels ell len left ptr : ℕ)
    (hr : Ready s base heads next labels ell len left)
    (hf : heads+len<2^w) (hp : ptr<2^w)
    (hm : s.mem (encode w (heads+len))=encode w ptr) :
    ∃ t,Runs (block readHead) s t 5 ∧ Ready t base heads next labels ell len left ∧
      regVal t 18=ptr ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let u := (Instr.bin .add 5 24 27).exec s
  let t := (Instr.load 18 5).exec u
  have hu5 : regVal u 5=heads+len := by
    change (CleanRAMArithmetic.add (s.get 24) (s.get 27)).val=_
    rw [add_exact _ _ (by change regVal s 24+regVal s 27<2^w; rw [hr.headsReg,hr.lengthReg]; exact hf)]
    change regVal s 24+regVal s 27=_
    rw [hr.headsReg,hr.lengthReg]
  have ht18 : regVal t 18=ptr := by
    change regVal (u.put 18 (u.mem (u.get 5))) 18=_
    rw [at_put_same,get_of_regVal u 5 _ hu5 hf]
    change (s.mem (encode w (heads+len))).val=_
    rw [hm,encode_exact _ _ hp]
  have hrun : Runs (block readHead) s t 5 := block_runs _ _
  have hreg (r : Reg) (h5 : r≠5) (h18 : r≠18) : regVal t r=regVal s r :=
    congrArg Fin.val (run_frame hrun (by simp [readHead,block,preserves,preservesInstr,h5,h18]))
  exact ⟨t,hrun,⟨(hreg 13 (by decide) (by decide)).trans hr.baseReg,
    (hreg 24 (by decide) (by decide)).trans hr.headsReg,
    (hreg 25 (by decide) (by decide)).trans hr.nextReg,
    (hreg 29 (by decide) (by decide)).trans hr.table,
    (hreg 30 (by decide) (by decide)).trans hr.threshold,
    (hreg 27 (by decide) (by decide)).trans hr.lengthReg,
    (hreg 26 (by decide) (by decide)).trans hr.count⟩,ht18,rfl,rfl⟩

theorem advance_runs (s : State w) (base heads next labels ell len left : ℕ)
    (hr : Ready s base heads next labels ell len (left+1))
    (hf : len+1<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 7 ∧
      Ready t base heads next labels ell (len+1) left ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h1 : 1<2^w := by omega
  have hleft : left<2^w := by
    have h := (s.get 26).isLt
    change regVal s 26<2^w at h
    rw [hr.count] at h
    omega
  have hs : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,h1,hf,hleft,hr.lengthReg,hr.count]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines advance s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.baseReg,hr.headsReg,hr.nextReg,hr.table,hr.threshold,hr.lengthReg,hr.count]

theorem chain_ready (s : State w) (base heads next labels ell len left ptr : ℕ)
    (hr : Ready s base heads next labels ell len left) (hp : regVal s 18=ptr) :
    Input s base next labels ell len ptr :=
  ⟨hr.baseReg,hr.nextReg,hr.table,hr.threshold,hr.lengthReg,hp⟩

theorem bucket_frame (s t : State w) (heads next labels M : ℕ)
    (a : Array (List (Fin K))) (ha : a.size=M+1) (hm : BucketsAt s heads next a)
    (hf : ∀ x,Outside x labels K → t.mem x=s.mem x)
    (hh : heads+M+1<2^w) (hn : next+K<2^w)
    (hhl : heads+M+1≤ labels ∨ labels+K≤ heads)
    (hnl : next+K≤ labels ∨ labels+K≤ next) :
    BucketsAt t heads next a := by
  intro i hi
  refine ⟨?_,?_⟩
  · rw [hf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
    exact (hm i hi).1
  · apply chain_frame s.mem t.mem next _ (hm i hi).2
    intro q _
    have hq := q.isLt
    apply hf
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    omega

set_option maxHeartbeats 1000000 in
theorem body_runs (s : State w) (base heads next labels ell len M left : ℕ)
    (F : LinkForest K) (hr : Ready s base heads next labels ell len (left+1))
    (hroot : F.root.val=0) (hcur : len≤M) (hlen : ∀ v,F.len v≤M)
    (hf : base+8*K<2^w) (hh : heads+M+1<2^w) (hn : next+K<2^w) (hl : labels+K<2^w)
    (hfl : base+8*K≤ labels ∨ labels+K≤ base)
    (hhl : heads+M+1≤ labels ∨ labels+K≤ heads)
    (hnl : next+K≤ labels ∨ labels+K≤ next)
    (hm : ForestAt s base F) (hb : BucketsAt s heads next (buckets F.len M))
    (hbelow : BelowAt s labels F ell len) :
    ∃ t k,Runs body s t k ∧ k≤59*((buckets F.len M)[len]!).length+15 ∧
      Ready t base heads next labels ell (len+1) left ∧ ForestAt t base F ∧
      BucketsAt t heads next (buckets F.len M) ∧ BelowAt t labels F ell (len+1) ∧
      (∀ x,Outside x labels K → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  let xs := (buckets F.len M)[len]!
  have hlen' : len<(buckets F.len M).size := by simp; omega
  have hptr := (hb len hlen').1
  have hchain := (hb len hlen').2
  obtain ⟨u,hu,hur,hu18,hum,hub⟩ :=
    head_runs s base heads next labels ell len (left+1) (headVal xs) hr
      (by omega) (by have := head_le xs; omega) hptr
  have hxs : ∀ v∈xs,F.len v=len := fun v hv=>(mem_bucket F.len M len hcur v).mp hv
  have hubelow : BelowAt u labels F ell len := by
    intro q hq
    unfold LabelAt
    rw [hum]
    exact hbelow q hq
  obtain ⟨z,j,hz,hj,hzr,hzm,hzbelow,hzlabels,hzf,hzb⟩ :=
    CleanSuffixRAMLabelChain.loop_runs u base next labels ell len M F xs
      (chain_ready u base heads next labels ell len _ _ hur hu18)
      hroot hf hn hl hnl hfl (frame s u base F hm (fun i _=>congrFun hum _))
      hlen (by omega) hxs hubelow (by rw [hum]; exact hchain)
  have hzreg (r : Reg) (h0 : r≠0) (h5 : r≠5) (h6 : r≠6) (h7 : r≠7) (h8 : r≠8)
      (h9 : r≠9) (h10 : r≠10) (h11 : r≠11) (h18 : r≠18) :
      regVal z r=regVal u r :=
    congrArg Fin.val (run_frame hz (CleanSuffixRAMLabelChain.preserves_outer r h0 h5 h6 h7 h8 h9 h10 h11 h18))
  have hzReady : Ready z base heads next labels ell len (left+1) :=
    ⟨hzr.baseReg,(hzreg 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hur.headsReg,
      hzr.nextReg,hzr.table,hzr.threshold,hzr.lengthReg,
      (hzreg 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hur.count⟩
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs z base heads next labels ell len left hzReady (by omega)
  have hframe (x : Word w) (hx : Outside x labels K) : t.mem x=s.mem x := by
    rw [htm,hzf,hum]
    intro v _ he
    have he' := congrArg Fin.val he
    have hv := v.isLt
    rw [encode_exact _ _ (by omega)] at he'
    unfold Outside at hx
    omega
  have hmore : BelowAt t labels F ell (len+1) := by
    intro v hv
    unfold LabelAt
    rw [htm]
    by_cases he : F.len v=len
    · exact hzlabels v ((mem_bucket F.len M len hcur v).mpr he)
    · exact hzbelow v (by omega)
  have hrun : Runs body s t (1+5+(1+j+7)) := Runs.seq hu (Runs.seq hz ht)
  exact ⟨t,_,hrun,by change j≤59*xs.length+1 at hj; change _≤59*xs.length+15; omega,
    htr,frame z t base F hzm (fun i _=>congrFun htm _),
    bucket_frame s t heads next labels M _ (by simp) hb hframe hh hn hhl hnl,
    hmore,hframe,htb.trans (hzb.trans hub)⟩

#print axioms body_runs
end AssemblyP1.CleanSuffixRAMLabelBucket
