import AssemblyP1.CleanRAMReachExpand
import AssemblyP1.CleanStrongConnectivity

/-! A fresh vertex expands exactly one directed adjacency
row, yielding the corresponding source list of directed
neighbors prepended to the stack, not just a permutation. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMDirectedReachExpand
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMReachStack CleanRAMReachMarks CleanRAMReachLayout CleanRAMReachRow
open CleanDenseAdjacency CleanDenseConnectivity CleanRAMAdjacencyDegree
open CleanRAMCopy (Outside)
variable {w K E : ℕ}

def ns (incoming : Bool) (tail head : Fin E → Fin K) (v : Fin K) : List (Fin K) :=
  if incoming then CleanStrongConnectivity.dirNeighbors head tail v else CleanStrongConnectivity.dirNeighbors tail head v

def code (incoming : Bool) : Code := CleanRAMReachRow.code incoming

theorem ns_bound (incoming : Bool) (tail head : Fin E → Fin K) (hd : DegreeBound tail head) :
    ∀ v : Fin K,(ns incoming tail head v).length ≤ 4 := by
  intro v
  cases incoming
  · exact CleanStrongConnectivity.dir_degree tail head 4 hd.outBound v
  · exact CleanStrongConnectivity.dir_degree head tail 4 hd.incBound v

theorem expand_preserves (incoming : Bool) (r : Reg) (h : r≠2 ∧ r≠5 ∧ r≠6 ∧ r≠19 ∧ r≠25 ∧ r≠26) :
    preserves r (code incoming) := row_preserves incoming r h

set_option maxHeartbeats 1000000 in
theorem expand_runs (incoming : Bool) (s : State w) (l : Layout K E) (tail head : Fin E → Fin K)
    (v : Fin K) (todo : List (Fin K))
    (hr : Regs s l) (h19 : regVal s 19=todo.length) (h23 : regVal s 23=v.val)
    (hs : StackAt s l.stack todo) (hg : FixedAt s l tail head) (hd : DegreeBound tail head)
    (hf : l.stack+todo.length+(ns incoming tail head v).length+1<2^w) :
    ∃ t k,Runs (code incoming) s t k ∧ k≤169 ∧ Regs t l ∧
      regVal t 19=(ns incoming tail head v++todo).length ∧
      StackAt t l.stack (ns incoming tail head v++todo) ∧
      (∀ p,Outside p (l.stack+todo.length) (ns incoming tail head v).length → t.mem p=s.mem p) ∧
      t.bits=s.bits := by
  have hla := l.arcSep
  have hlo := l.outSep
  have hli := l.incSep
  have hls := l.stackEq
  have hv := v.isLt
  have hK : K< 2^w := by omega
  cases incoming
  · let outs := row (rows tail) v
    have hns : ns false tail head v=outs.map head := rfl
    have hO : outs.length ≤ 4 := hd.outBound v
    rw [hns,List.length_map] at hf
    obtain ⟨t,k,ht,hk,ht19,hts,htf,htb⟩ :=
      row_runs s l.arc l.stack l.out v outs todo head false hr.arcReg hr.stackReg h19 h23 hr.outReg
        hs (row_at s l.out tail v hg.outAt) hg.headAt hO (by omega) (by omega) hK hf
    rw [hns,List.length_map]
    exact ⟨t,k,ht,by omega,CleanRAMReachExpand.row_regs s t l false k ht hr,ht19,hts,htf,htb⟩
  · let ins := row (rows head) v
    have hns : ns true tail head v=ins.map tail := rfl
    have hI : ins.length ≤ 4 := hd.incBound v
    rw [hns,List.length_map] at hf
    obtain ⟨t,k,ht,hk,ht19,hts,htf,htb⟩ :=
      row_runs s l.arc l.stack l.inc v ins todo tail true hr.arcReg hr.stackReg h19 h23 hr.incReg
        hs (row_at s l.inc head v hg.incAt) hg.tailAt hI (by omega) (by omega) hK hf
    rw [hns,List.length_map]
    exact ⟨t,k,ht,by omega,CleanRAMReachExpand.row_regs s t l true k ht hr,ht19,hts,htf,htb⟩

#print axioms expand_runs
end AssemblyP1.CleanRAMDirectedReachExpand
