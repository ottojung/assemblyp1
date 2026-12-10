import AssemblyP1.CleanSuffixRAMTwoTables

/-! One position lookup: read its prefix-state ID, index the threshold
table, and store the resulting substring class ID. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMPositionStep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMPlacement CleanRAMRegisterFrame
open CleanSuffixLinkThreshold CleanSuffixRAMLabelChoice CleanSuffixRAMBucketMem
open CleanRAMCopy (Outside)
variable {w K : ℕ}

def readCode : List Instr := [.load 0 24,.bin .add 5 29 0,.load 9 5]
def advance : List Arith := [.imm 6 1,.bin .add 24 24 6,.bin .add 25 25 6,.bin .sub 26 26 6]
def body : Code := .seq (block readCode)
  (.seq (.prim (.store 25 9)) (block (advance.map Arith.instr)))

structure Ready (s : State w) (src labels dst left : ℕ) : Prop where
  source : regVal s 24=src
  table : regVal s 29=labels
  destination : regVal s 25=dst
  count : regVal s 26=left

theorem read_runs (s : State w) (src labels dst left ell : ℕ) (F : LinkForest K)
    (v : Fin K) (hr : Ready s src labels dst left)
    (hs : src<2^w) (ht : labels+K<2^w)
    (hm : s.mem (encode w src)=encode w v.val)
    (hl : LabelAt s labels F ell v) :
    ∃ t,Runs (block readCode) s t 7 ∧ Ready t src labels dst left ∧
      t.get 9=encode w (F.threshold v ell).val ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hv := v.isLt
  let u := (Instr.load 0 24).exec s
  let z := (Instr.bin .add 5 29 0).exec u
  let t := (Instr.load 9 5).exec z
  have hu0 : regVal u 0=v.val := by
    change regVal (s.put 0 (s.mem (s.get 24))) 0=_
    rw [at_put_same,get_of_regVal s 24 _ hr.source hs,hm,encode_exact _ _ (by omega)]
  have hu29 : regVal u 29=labels := by
    change regVal (s.put 0 (s.mem (s.get 24))) 29=_
    rw [at_put_other _ _ _ _ (by decide)]
    exact hr.table
  have hz5 : regVal z 5=labels+v.val := by
    change (CleanRAMArithmetic.add (u.get 29) (u.get 0)).val=_
    rw [add_exact _ _ (by change regVal u 29+regVal u 0<2^w; rw [hu29,hu0]; omega)]
    change regVal u 29+regVal u 0=_
    rw [hu29,hu0]
  have ht9 : t.get 9=encode w (F.threshold v ell).val := by
    change (z.put 9 (z.mem (z.get 5))).get 9=_
    rw [get_put_same,get_of_regVal z 5 _ hz5 (by omega)]
    exact hl
  have hrun : Runs (block readCode) s t 7 := block_runs _ _
  have hp (r : Reg) (h0 : r≠0) (h5 : r≠5) (h9 : r≠9) :
      regVal t r=regVal s r :=
    congrArg Fin.val (run_frame hrun (by simp [readCode,block,preserves,preservesInstr,h0,h5,h9]))
  exact ⟨t,hrun,⟨(hp 24 (by decide) (by decide) (by decide)).trans hr.source,
    (hp 29 (by decide) (by decide) (by decide)).trans hr.table,
    (hp 25 (by decide) (by decide) (by decide)).trans hr.destination,
    (hp 26 (by decide) (by decide) (by decide)).trans hr.count⟩,ht9,rfl,rfl⟩

theorem advance_runs (s : State w) (src labels dst left : ℕ)
    (hr : Ready s src labels dst (left+1)) (hs : src+1<2^w) (hd : dst+1<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 9 ∧
      Ready t (src+1) labels (dst+1) left ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h1 : 1<2^w := by omega
  have hleft : left<2^w := by
    have h := (s.get 26).isLt
    change regVal s 26<2^w at h
    rw [hr.count] at h
    omega
  have ha : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.source,hr.destination,hr.count,hs,hd,h1,hleft]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines advance s ha
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.source,hr.table,hr.destination,hr.count]

theorem body_runs (s : State w) (src labels dst left ell : ℕ) (F : LinkForest K)
    (v : Fin K) (hr : Ready s src labels dst (left+1))
    (hs : src+1<2^w) (ht : labels+K<2^w) (hd : dst+1<2^w)
    (hm : s.mem (encode w src)=encode w v.val)
    (hl : LabelAt s labels F ell v) :
    ∃ t,Runs body s t 19 ∧ Ready t (src+1) labels (dst+1) left ∧
      t.mem (encode w dst)=encode w (F.threshold v ell).val ∧
      (∀ x,x≠encode w dst → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hu9,hum,hub⟩ := read_runs s src labels dst (left+1) ell F v hr (by omega) ht hm hl
  let z := (Instr.store 25 9).exec u
  have hz : Runs (.prim (.store 25 9)) u z 1 := Runs.prim _ _
  have hzm : z.mem=Function.update u.mem (encode w dst) (encode w (F.threshold v ell).val) := by
    change Function.update u.mem (u.get 25) (u.get 9)=_
    rw [get_of_regVal u 25 _ hur.destination (by omega),hu9]
  have hzr : Ready z src labels dst (left+1) := ⟨hur.source,hur.table,hur.destination,hur.count⟩
  obtain ⟨t,ht',htr,htm,htb⟩ := advance_runs z src labels dst left hzr hs hd
  refine ⟨t,Runs.seq hu (Runs.seq hz ht'),htr,?_,?_,htb.trans hub⟩
  · rw [htm,hzm,Function.update_self]
  · intro x hx
    rw [htm,hzm,Function.update_of_ne hx,hum]

#print axioms body_runs
end AssemblyP1.CleanSuffixRAMPositionStep
