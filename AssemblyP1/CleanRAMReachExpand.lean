import AssemblyP1.CleanRAMReachLayout

/-! A fresh vertex expands its incoming row first, then its outgoing
row. This yields exactly the source list of outgoing then incoming
neighbors prepended to the stack, not just a permutation. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMReachExpand
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMReachStack CleanRAMReachMarks CleanRAMReachLayout CleanRAMReachRow
open CleanDenseAdjacency CleanDenseConnectivity CleanRAMAdjacencyDegree
open CleanRAMCopy (Outside)
variable {w K E : ℕ}

def code : Code := .seq (CleanRAMReachRow.code true) (CleanRAMReachRow.code false)

theorem neighbors_bound (tail head : Fin E → Fin K) (hd : DegreeBound tail head) :
    ∀ v : Fin K,(neighbors tail head v).length ≤ 8 :=
  neighbors_length tail head hd.outBound hd.incBound

theorem expand_preserves (r : Reg) (h : r≠2 ∧ r≠5 ∧ r≠6 ∧ r≠19 ∧ r≠25 ∧ r≠26) :
    preserves r code := ⟨row_preserves true r h,row_preserves false r h⟩

theorem row_regs (s t : State w) (l : Layout K E) (incoming : Bool) (k : ℕ)
    (hr : Runs (CleanRAMReachRow.code incoming) s t k) (h : Regs s l) : Regs t l := by
  apply regs_frame s t l h
  intro r hr'
  apply congrArg Fin.val
  apply run_frame hr
  apply row_preserves
  simp at hr'
  rcases hr' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

set_option maxHeartbeats 1000000 in
theorem expand_runs (s : State w) (l : Layout K E) (tail head : Fin E → Fin K)
    (v : Fin K) (todo : List (Fin K))
    (hr : Regs s l) (h19 : regVal s 19=todo.length) (h23 : regVal s 23=v.val)
    (hs : StackAt s l.stack todo) (hg : FixedAt s l tail head) (hd : DegreeBound tail head)
    (hf : l.stack+todo.length+(neighbors tail head v).length+1<2^w) :
    ∃ t k,Runs code s t k ∧ k≤339 ∧ Regs t l ∧
      regVal t 19=(neighbors tail head v++todo).length ∧
      StackAt t l.stack (neighbors tail head v++todo) ∧
      (∀ p,Outside p (l.stack+todo.length) (neighbors tail head v).length → t.mem p=s.mem p) ∧
      t.bits=s.bits := by
  let ins := row (rows head) v
  let outs := row (rows tail) v
  have hns : neighbors tail head v=outs.map head++ins.map tail := rfl
  have hlen : (neighbors tail head v).length=outs.length+ins.length := by rw [hns]; simp
  have hI : ins.length ≤ 4 := hd.incBound v
  have hO : outs.length ≤ 4 := hd.outBound v
  have hla := l.arcSep
  have hlo := l.outSep
  have hli := l.incSep
  have hls := l.stackEq
  have hv := v.isLt
  have hK : K< 2^w := by omega
  obtain ⟨u,j,hu,hj,hu19,hus,huf,hub⟩ :=
    row_runs s l.arc l.stack l.inc v ins todo tail true hr.arcReg hr.stackReg h19 h23 hr.incReg
      hs (row_at s l.inc head v hg.incAt) hg.tailAt hI (by omega) (by omega) hK (by omega)
  have hur := row_regs s u l true j hu hr
  have hu23 : regVal u 23=v.val :=
    (congrArg Fin.val (run_frame hu (row_preserves true 23 (by decide)))).trans h23
  have huf' (p : Word w) (hp : p.val< l.marks) : u.mem p=s.mem p := huf p (Or.inl (by omega))
  have hug := fixed_frame s u l tail head hg hd (by omega) huf'
  obtain ⟨t,k,ht,hk,ht19,hts,htf,htb⟩ :=
    row_runs u l.arc l.stack l.out v outs (ins.map tail++todo) head false hur.arcReg hur.stackReg
      hu19 hu23 hur.outReg hus (row_at u l.out tail v hug.outAt) hug.headAt hO
      (by omega) (by omega) hK (by simp only [List.length_append,List.length_map]; omega)
  have hEq : outs.map head++(ins.map tail++todo)=neighbors tail head v++todo := by
    rw [hns,List.append_assoc]
  rw [hEq] at ht19 hts
  refine ⟨t,1+j+k,Runs.seq hu ht,by omega,row_regs u t l false k ht hur,
    ht19,hts,?_,htb.trans hub⟩
  intro p hp
  rw [htf _ (by unfold Outside at *; simp only [List.length_append,List.length_map]; omega),
    huf _ (by unfold Outside at *; omega)]

#print axioms expand_runs
end AssemblyP1.CleanRAMReachExpand
