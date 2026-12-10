import AssemblyP1.CleanRAMJunctionMem
import AssemblyP1.CleanRAMNumeric

/-! One real RAM update of the incident-edge summary. Both the sentinel
check and the mismatch flag are word operations, not list traversals. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMJunctionCell
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanRAMJunctionSummary CleanRAMJunctionMem
open CleanSuffixRAMBucketMem (addr_ne)
variable {w : ℕ}

def addrSetup : List Arith :=
  [.imm 6 2,.bin .mul 5 0 6,.bin .add 5 22 5,.imm 6 1,
   .bin .add 8 5 6,.bin .add 7 7 6]
def reads : List Instr := [.load 9 5,.load 10 8]
def updateCalc : List Arith :=
  [.imm 11 0,.bin .eq 12 9 7,.bin .sub 12 6 12,.bin .lt 9 11 9,
   .bin .mul 12 12 9,.bin .add 10 10 12,.bin .lt 10 11 10]
def writes : List Instr := [.store 5 7,.store 8 10]
def code : Code := .seq (block (addrSetup.map Arith.instr))
  (.seq (block reads) (.seq (block (updateCalc.map Arith.instr)) (block writes)))

structure Ready (s : State w) (base v e : ℕ) : Prop where
  node : regVal s 0=v
  edge : regVal s 7=e
  table : regVal s 22=base

theorem addr_runs (s : State w) (base v e : ℕ) (hr : Ready s base v e)
    (ha : base+2*v+2<2^w) (he : e+1<2^w) :
    ∃ t,Runs (block (addrSetup.map Arith.instr)) s t 13 ∧
      regVal t 5=base+2*v ∧ regVal t 8=base+2*v+1 ∧
      regVal t 6=1 ∧ regVal t 7=e+1 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h1 : 1<2^w := by omega
  have h2 : 2<2^w := by omega
  have hv : v*2<2^w := by omega
  have haddr : base+v*2<2^w := by omega
  have hf : base+v*2+1<2^w := by omega
  have hs : Safe w addrSetup (regVal s) := by
    simp [addrSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.node,hr.edge,hr.table,h1,h2,hv,haddr,hf,he]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines addrSetup s hs
  refine ⟨t,ht,?_,?_,?_,?_,hm,hb⟩ <;> rw [hreg] <;>
    simp [addrSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.node,hr.edge,hr.table] <;> omega

theorem reads_runs (s : State w) (a e : ℕ) (c : Summary)
    (ha : a+1<2^w) (hc : c.last<2^w) (hw : 1<2^w)
    (h5 : regVal s 5=a) (h8 : regVal s 8=a+1)
    (h6 : regVal s 6=1) (h7 : regVal s 7=e+1) (hm : CellAt s a c) :
    ∃ t,Runs (block reads) s t 5 ∧
      regVal t 9=c.last ∧ regVal t 10=flagWord c.varied ∧
      regVal t 5=a ∧ regVal t 8=a+1 ∧ regVal t 6=1 ∧ regVal t 7=e+1 ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let u := (Instr.load 9 5).exec s
  let t := (Instr.load 10 8).exec u
  have hu9 : regVal u 9=c.last := by
    change regVal (s.put 9 (s.mem (s.get 5))) 9=_
    rw [at_put_same,get_of_regVal s 5 _ h5 (by omega),hm.1,encode_exact _ _ hc]
  have hu8 : regVal u 8=a+1 := by
    change regVal (s.put 9 (s.mem (s.get 5))) 8=_
    rw [at_put_other _ _ _ _ (by decide)]
    exact h8
  have ht10 : regVal t 10=flagWord c.varied := by
    change regVal (u.put 10 (u.mem (u.get 8))) 10=_
    rw [at_put_same,get_of_regVal u 8 _ hu8 ha]
    change (s.mem (encode w (a+1))).val=_
    rw [hm.2,encode_exact _ _ (by cases c.varied <;> simp [flagWord,hw])]
  have ht9 : regVal t 9=c.last := by
    change regVal (u.put 10 (u.mem (u.get 8))) 9=_
    rw [at_put_other _ _ _ _ (by decide)]
    exact hu9
  have hrun : Runs (block reads) s t 5 := block_runs _ _
  have hp (r : Reg) (h9 : r≠9) (h10 : r≠10) : regVal t r=regVal s r :=
    congrArg Fin.val (run_frame hrun (by simp [reads,block,preserves,preservesInstr,h9,h10]))
  exact ⟨t,hrun,ht9,ht10,(hp 5 (by decide) (by decide)).trans h5,
    (hp 8 (by decide) (by decide)).trans h8,(hp 6 (by decide) (by decide)).trans h6,
    (hp 7 (by decide) (by decide)).trans h7,rfl,rfl⟩

theorem calc_runs (s : State w) (a e : ℕ) (c : Summary)
    (hw : 2<2^w)
    (h5 : regVal s 5=a) (h8 : regVal s 8=a+1)
    (h6 : regVal s 6=1) (h7 : regVal s 7=e+1)
    (h9 : regVal s 9=c.last) (h10 : regVal s 10=flagWord c.varied) :
    ∃ t,Runs (block (updateCalc.map Arith.instr)) s t 15 ∧
      regVal t 5=a ∧ regVal t 8=a+1 ∧ regVal t 7=e+1 ∧
      regVal t 10=flagWord (push c e).varied ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hs : Safe w updateCalc (regVal s) := by
    simp [updateCalc,Safe,Arith.result,Arith.update,Arith.dst,natEval,h6,h7,h9,h10,flagWord]
    split_ifs <;> omega
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines updateCalc s hs
  refine ⟨t,ht,?_,?_,?_,?_,hm,hb⟩ <;> rw [hreg] <;>
    simp [updateCalc,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      h5,h8,h6,h7,h9,h10,push,flagWord]
  by_cases hz : c.last=0 <;> by_cases he : c.last=e+1 <;> cases hc : c.varied <;>
    simp [hz,he]

theorem writes_runs (s : State w) (a e : ℕ) (c : Summary)
    (ha : a+1<2^w) (he : e+1<2^w) (hw : 1<2^w)
    (h5 : regVal s 5=a) (h8 : regVal s 8=a+1)
    (h7 : regVal s 7=e+1) (h10 : regVal s 10=flagWord (push c e).varied) :
    ∃ t,Runs (block writes) s t 5 ∧ CellAt t a (push c e) ∧
      (∀ x,x≠encode w a → x≠encode w (a+1) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  let u := (Instr.store 5 7).exec s
  let t := (Instr.store 8 10).exec u
  have hum : u.mem=Function.update s.mem (encode w a) (encode w (e+1)) := by
    change Function.update s.mem (s.get 5) (s.get 7)=_
    rw [get_of_regVal s 5 _ h5 (by omega),get_of_regVal s 7 _ h7 he]
  have hflag : flagWord (push c e).varied<2^w := by
    cases (push c e).varied <;> simp [flagWord,hw]
  have htm : t.mem=Function.update u.mem (encode w (a+1)) (encode w (flagWord (push c e).varied)) := by
    change Function.update u.mem (s.get 8) (s.get 10)=_
    rw [get_of_regVal s 8 _ h8 ha,get_of_regVal s 10 _ h10 hflag]
  refine ⟨t,block_runs writes s,⟨?_,?_⟩,?_,rfl⟩
  · rw [htm,Function.update_of_ne (addr_ne _ _ (by omega) ha (by omega)),hum,Function.update_self]
    rfl
  · rw [htm,Function.update_self]
  · intro x hxa hxb
    rw [htm,Function.update_of_ne hxb,hum,Function.update_of_ne hxa]

theorem cell_runs (s : State w) (base v e : ℕ) (c : Summary) (hr : Ready s base v e)
    (ha : base+2*v+2<2^w) (he : e+1<2^w) (hc : c.last<2^w)
    (hm : CellAt s (base+2*v) c) :
    ∃ t,Runs code s t 41 ∧ CellAt t (base+2*v) (push c e) ∧
      (∀ x,x≠encode w (base+2*v) → x≠encode w (base+2*v+1) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu5,hu8,hu6,hu7,hum,hub⟩ := addr_runs s base v e hr ha he
  have hmu : CellAt u (base+2*v) c := by unfold CellAt; rw [hum]; exact hm
  obtain ⟨z,hz,hz9,hz10,hz5,hz8,hz6,hz7,hzm,hzb⟩ :=
    reads_runs u (base+2*v) e c (by omega) hc (by omega) hu5 hu8 hu6 hu7 hmu
  obtain ⟨j,hj,hj5,hj8,hj7,hj10,hjm,hjb⟩ :=
    calc_runs z (base+2*v) e c (by omega) hz5 hz8 hz6 hz7 hz9 hz10
  obtain ⟨t,ht,htm,htf,htb⟩ :=
    writes_runs j (base+2*v) e c (by omega) he (by omega) hj5 hj8 hj7 hj10
  exact ⟨t,Runs.seq hu (Runs.seq hz (Runs.seq hj ht)),htm,
    fun x hx hy=>(htf x hx hy).trans (congrFun (hjm.trans (hzm.trans hum)) x),
    htb.trans (hjb.trans (hzb.trans hub))⟩

theorem preserves_control (r : Reg) (hr : 20≤r.val) : preserves r code := by
  have hn (k : Reg) (hk : k.val<20) : r≠k := by
    intro he; rw [he] at hr; omega
  simp [code,addrSetup,reads,updateCalc,writes,block,preserves,preservesInstr,Arith.instr,
    hn 5 (by decide),hn 6 (by decide),hn 7 (by decide),hn 8 (by decide),
    hn 9 (by decide),hn 10 (by decide),hn 11 (by decide),hn 12 (by decide)]

#print axioms cell_runs
end AssemblyP1.CleanRAMJunctionCell
