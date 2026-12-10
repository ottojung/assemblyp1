import AssemblyP1.CleanSuffixRAMBucketMem

/-! Fixed insertion into counting buckets: read the suffix row length,
load the previous head, write next[v] and the new head, advance v. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMBucketStep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMPlacement CleanRAMRegisterFrame
open CleanSuffixLinkThreshold CleanSuffixRAMForest CleanSuffixRAMFinishRead
open CleanSuffixRAMBucketMem CleanSuffixBatch
variable {w K : ℕ}

def setup : List Arith :=
  [.bin .add 8 24 7,.bin .add 9 25 27,.imm 6 1,.bin .add 10 27 6]
def writes : List Instr := [.load 11 8,.store 9 11,.store 8 10]
def advance : List Arith := [.bin .add 27 27 6,.bin .sub 26 26 6]
def body : Code := .seq (fieldCode 27 7 0)
  (.seq (block (setup.map Arith.instr))
    (.seq (block writes) (block (advance.map Arith.instr))))

structure Ready (s : State w) (base heads next v left : ℕ) : Prop where
  baseReg : regVal s 13=base
  headsReg : regVal s 24=heads
  nextReg : regVal s 25=next
  current : regVal s 27=v
  count : regVal s 26=left

theorem setup_runs (s : State w) (heads next v len : ℕ)
    (h24 : regVal s 24=heads) (h25 : regVal s 25=next)
    (h27 : regVal s 27=v) (h7 : regVal s 7=len)
    (hh : heads+len<2^w) (hn : next+v<2^w) (hv : v+1<2^w) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 9 ∧
      regVal t 8=heads+len ∧ regVal t 9=next+v ∧ regVal t 10=v+1 ∧
      regVal t 6=1 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h1 : 1<2^w := by omega
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h24,h25,h27,h7,hh,hn,hv,h1]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines setup s hs
  refine ⟨t,ht,?_,?_,?_,?_,hm,hb⟩ <;> rw [hreg] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h24,h25,h27,h7]

theorem writes_runs (s : State w) (headAddr nextAddr value old : ℕ)
    (hh : headAddr<2^w) (hn : nextAddr<2^w) (hv : value<2^w)
    (hne : headAddr≠nextAddr) (h8 : regVal s 8=headAddr)
    (h9 : regVal s 9=nextAddr) (h10 : regVal s 10=value)
    (hold : s.mem (encode w headAddr)=encode w old) :
    ∃ t,Runs (block writes) s t 7 ∧
      t.mem (encode w headAddr)=encode w value ∧
      t.mem (encode w nextAddr)=encode w old ∧
      (∀ x,x≠encode w headAddr → x≠encode w nextAddr → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  let u := (Instr.load 11 8).exec s
  let v := (Instr.store 9 11).exec u
  let t := (Instr.store 8 10).exec v
  have ha := get_of_regVal s 8 headAddr h8 hh
  have hn' := get_of_regVal s 9 nextAddr h9 hn
  have hv' := get_of_regVal s 10 value h10 hv
  have hu11 : u.get 11=encode w old := by
    change (s.put 11 (s.mem (s.get 8))).get 11=_
    rw [get_put_same,ha,hold]
  have hune (r : Reg) (hr : r≠11) : u.get r=s.get r :=
    get_put_other _ _ _ _ hr
  have hvm : v.mem=Function.update s.mem (encode w nextAddr) (encode w old) := by
    change Function.update s.mem (u.get 9) (u.get 11)=_
    rw [hune _ (by decide),hn',hu11]
  have htm : t.mem=Function.update v.mem (encode w headAddr) (encode w value) := by
    change Function.update v.mem (u.get 8) (u.get 10)=_
    rw [hune _ (by decide),hune _ (by decide),ha,hv']
  refine ⟨t,block_runs writes s,?_,?_,?_,rfl⟩
  · rw [htm,Function.update_self]
  · rw [htm,Function.update_of_ne (addr_ne _ _ hn hh (Ne.symm hne)),hvm,Function.update_self]
  · intro x hxh hxn
    rw [htm,Function.update_of_ne hxh,hvm,Function.update_of_ne hxn]

theorem advance_runs (s : State w) (base heads next v left : ℕ)
    (hr : Ready s base heads next v (left+1)) (h6 : regVal s 6=1)
    (hv : v+1<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 5 ∧
      Ready t base heads next (v+1) left ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left<2^w := by
    have h := (s.get 26).isLt
    change regVal s 26<2^w at h
    rw [hr.count] at h
    omega
  have hs : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.current,hr.count,h6,hv,hl]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines advance s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hreg] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.baseReg,hr.headsReg,hr.nextReg,hr.current,hr.count,h6]

theorem setup_preserves (r : Reg) (h6 : r≠6) (h8 : r≠8) (h9 : r≠9) (h10 : r≠10) :
    preserves r (block (setup.map Arith.instr)) := by
  simp [setup,block,preserves,preservesInstr,Arith.instr,h6,h8,h9,h10]

theorem writes_preserves (r : Reg) (h11 : r≠11) : preserves r (block writes) := by
  simp [writes,block,preserves,preservesInstr,h11]

set_option maxHeartbeats 1000000 in
theorem body_runs (s : State w) (base heads next M left : ℕ)
    (F : LinkForest K) (v : Fin K) (a : Array (List (Fin K)))
    (hr : Ready s base heads next v.val (left+1)) (hm : ForestAt s base F)
    (ha : a.size=M+1) (hlen : F.len v≤M) (hb : BucketsAt s heads next a)
    (hnew : ∀ i<a.size,v∉a[i]!)
    (hf : base+8*K<2^w) (hh : heads+M+1<2^w) (hn : next+K<2^w)
    (hsep : heads+M+1≤ next ∨ next+K≤ heads)
    (hsh : base+8*K≤ heads ∨ heads+M+1≤ base)
    (hsn : base+8*K≤ next ∨ next+K≤ base) :
    ∃ t,Runs body s t 37 ∧ Ready t base heads next (v.val+1) left ∧
      ForestAt t base F ∧ BucketsAt t heads next (insertBucket F.len a v) ∧
      (∀ x,x≠encode w (heads+F.len v) → x≠encode w (next+v.val) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hv := v.isLt
  obtain ⟨u,hu,hu7,hum,hub,hur⟩ :=
    read_runs s base F v 27 7 0 (Or.inl rfl) (by decide) hf hr.current hr.baseReg hm (by omega)
  have hu7' : regVal u 7=F.len v := hu7
  have huReady : Ready u base heads next v.val (left+1) :=
    ⟨(hur 13 (by decide) (by decide) (by decide)).trans hr.baseReg,
     (hur 24 (by decide) (by decide) (by decide)).trans hr.headsReg,
     (hur 25 (by decide) (by decide) (by decide)).trans hr.nextReg,
     (hur 27 (by decide) (by decide) (by decide)).trans hr.current,
     (hur 26 (by decide) (by decide) (by decide)).trans hr.count⟩
  obtain ⟨z,hz,hz8,hz9,hz10,hz6,hzm,hzb⟩ :=
    setup_runs u heads next v.val (F.len v) huReady.headsReg huReady.nextReg huReady.current hu7'
      (by omega) (by omega) (by omega)
  have hhead : z.mem (encode w (heads+F.len v))=encode w (headVal a[F.len v]!) := by
    rw [hzm,hum]
    exact (hb _ (by omega)).1
  obtain ⟨j,hj,hjh,hjn,hjf,hjb⟩ :=
    writes_runs z _ _ _ _ (by omega) (by omega) (by omega) (by omega) hz8 hz9 hz10 hhead
  have hjreg (r : Reg) (h6 : r≠6) (h8 : r≠8) (h9 : r≠9) (h10 : r≠10) (h11 : r≠11) :
      regVal j r=regVal u r :=
    (congrArg Fin.val (run_frame hj (writes_preserves r h11))).trans
      (congrArg Fin.val (run_frame hz (setup_preserves r h6 h8 h9 h10)))
  have hjReady : Ready j base heads next v.val (left+1) :=
    ⟨(hjreg 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans huReady.baseReg,
      (hjreg 24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans huReady.headsReg,
      (hjreg 25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans huReady.nextReg,
      (hjreg 27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans huReady.current,
      (hjreg 26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans huReady.count⟩
  have hj6 : regVal j 6=1 := (congrArg Fin.val (run_frame hj (writes_preserves 6 (by decide)))).trans hz6
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs j base heads next v.val left hjReady hj6 (by omega)
  have hframe (x : Word w) (h1 : x≠encode w (heads+F.len v)) (h2 : x≠encode w (next+v.val)) :
      t.mem x=s.mem x := by rw [htm,hjf _ h1 h2,hzm,hum]
  have hmem : ForestAt t base F := by
    apply frame s t base F hm
    intro i hi
    apply hframe
    · exact addr_ne _ _ (by omega) (by omega) (by omega)
    · exact addr_ne _ _ (by omega) (by omega) (by omega)
  exact ⟨t,Runs.seq hu (Runs.seq hz (Runs.seq hj ht)),htr,hmem,
    insert_at s t heads next M a F.len v ha hlen hb hnew hh hn hsep
      (htm ▸ hjh) (htm ▸ hjn) hframe,hframe,htb.trans (hjb.trans (hzb.trans hub))⟩

#print axioms body_runs
end AssemblyP1.CleanSuffixRAMBucketStep
