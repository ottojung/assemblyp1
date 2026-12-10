import AssemblyP1.CleanRAMGraphJunction
import AssemblyP1.CleanRAMReachCheckEnd

/-! Read a junction flag through an actual arc endpoint, then read
the unique outgoing edge only when the head is not a junction. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphSuccessor
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMReachMarks (boolWord readCode read_preserves)
open CleanRAMReachCheckEnd (readEnd read_end_runs)
open CleanRAMGraphJunction CleanRAMAdjacencyDegree CleanRAMAdjacencyRows
open CleanObservedGraph CleanArrayPropagation CleanGraphAssignment CleanDenseAdjacency
open CleanRAMPlacement (get_of_regVal)
variable {w L K : ℕ}

def flagCode (off : ℕ) : Code := .seq (block (readEnd off)) readCode
def firstSetup : List Arith :=
  [.imm 6 5,.bin .mul 5 23 6,.bin .add 5 24 5,.imm 6 1,.bin .add 5 5 6]
def firstCode : Code := .seq (block (firstSetup.map Arith.instr)) (.prim (.load 2 5))
def succCode : Code := .branch 22 (.prim (.imm 2 0)) firstCode

def succWord {E : ℕ} (x : Option (Fin E)) : ℕ := x.elim 0 (fun e=>e.val+1)

theorem flag_runs (s : State w) (ptr base off : ℕ) (a : Array (Arc L K)) (v : Fin K)
    (hp : regVal s 27=ptr) (hb : regVal s 17=base)
    (hm : s.mem (encode w (ptr+off))=encode w v.val) (hj : JunctionAt s base a)
    (hoff : off<7) (hf : ptr+7<2^w) (hbase : base+K+1<2^w) :
    ∃ t,Runs (flagCode off) s t 13 ∧ regVal t 23=v.val ∧
      regVal t 22=boolWord ((sharedJunction a).getD v.val false) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu23,hum,hub⟩ := read_end_runs s ptr off v hp hm hoff hf (by omega)
  have hu17 : regVal u 17=base :=
    (congrArg Fin.val (run_frame hu (by simp [readEnd,block,preserves,preservesInstr]))).trans hb
  let q := (Instr.bin .add 7 17 23).exec u
  have hq7 : regVal q 7=base+v.val := by
    change (CleanRAMArithmetic.add (u.get 17) (u.get 23)).val=_
    rw [add_exact _ _ (by change regVal u 17+regVal u 23<2^w; rw [hu17,hu23]; have := v.isLt; omega)]
    change regVal u 17+regVal u 23=_
    rw [hu17,hu23]
  let t := (Instr.load 22 7).exec q
  have ht22 : regVal t 22=boolWord ((sharedJunction a).getD v.val false) := by
    change (u.mem (q.get 7)).val=_
    have hfit : boolWord ((sharedJunction a).getD v.val false)< 2^w := by
      have h1 : 1<2^w := by omega
      cases (sharedJunction a).getD v.val false <;> simp [boolWord,h1]
    rw [get_of_regVal q 7 (base+v.val) hq7 (by have := v.isLt; omega),hum,hj v,encode_exact _ _ hfit]
  exact ⟨t,Runs.seq hu (block_runs _ _),hu23,ht22,hum,hub⟩

theorem nonjunction_first (a : Array (Arc L K)) (v : Fin K)
    (h : (sharedJunction a).getD v.val false=false) :
    ∃ e,(firstOutArr a).getD v.val none=some e := by
  rw [shared_at] at h
  have h1 : (outDegArr a).getD v.val 0=1 := by
    by_contra hn
    simp [CleanRAMGraphJunctionStep.junction] at h
    exact hn (by rw [getD_eq_getElem]; exact h.1)
  rw [firstOutArr_spec,outDegArr_exact] at *
  cases he : (List.finRange a.size).filter (fun i=>decide (tailAt a i=v)) with
  | nil => rw [he] at h1; simp at h1
  | cons e es => exact ⟨e,rfl⟩

theorem first_runs (s : State w) (base : ℕ) (a : Array (Arc L K)) (v : Fin K)
    (e : Fin a.size) (h24 : regVal s 24=base) (h23 : regVal s 23=v.val)
    (ho : RowsAt s base (rows (tailAt a))) (he : (firstOutArr a).getD v.val none=some e)
    (hf : base+5*(K+1)<2^w) (hE : a.size+1<2^w) :
    ∃ t,Runs firstCode s t 13 ∧ regVal t 2=e.val+1 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hv := v.isLt
  have hs : Safe w firstSetup (regVal s) := by
    simp [firstSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h24,h23,
      show 5<2^w by omega,show v.val*5<2^w by omega,show base+v.val*5<2^w by omega,
      show 1<2^w by omega,show base+v.val*5+1<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines firstSetup s hs
  have hu5 : regVal u 5=base+5*v.val+1 := by
    rw [hur]; simp [firstSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h24,h23,Nat.mul_comm]
  let t := (Instr.load 2 5).exec u
  have ht2 : regVal t 2=e.val+1 := by
    change (u.mem (u.get 5)).val=_
    rw [get_of_regVal u 5 (base+5*v.val+1) hu5 (by omega),hum,first_out s base a v ho e he,
      encode_exact _ _ (by have := e.isLt; omega)]
  exact ⟨t,Runs.seq hu (Runs.prim _ _),ht2,hum,hub⟩

theorem succ_runs (s : State w) (base : ℕ) (a : Array (Arc L K)) (v : Fin K)
    (h24 : regVal s 24=base) (h23 : regVal s 23=v.val)
    (h22 : regVal s 22=boolWord ((sharedJunction a).getD v.val false))
    (ho : RowsAt s base (rows (tailAt a))) (hf : base+5*(K+1)<2^w) (hE : a.size+1<2^w) :
    ∃ t k,Runs succCode s t k ∧ k≤14 ∧
      regVal t 2=succWord (if (sharedJunction a).getD v.val false=false then (firstOutArr a).getD v.val none else none) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  by_cases hj : (sharedJunction a).getD v.val false=false
  · obtain ⟨e,he⟩ := nonjunction_first a v hj
    obtain ⟨t,ht,ht2,htm,htb⟩ := first_runs s base a v e h24 h23 ho he hf hE
    have hzero : (s.get 22).val=0 := by change regVal s 22=0; rw [h22,hj]; rfl
    refine ⟨t,14,Runs.no hzero ht,le_rfl,?_,htm,htb⟩
    rw [ite_eq_left hj,he]
    exact ht2
  · have hj' : (sharedJunction a).getD v.val false=true := Bool.eq_true_of_not_eq_false hj
    let t := (Instr.imm 2 0).exec s
    have hn : (s.get 22).val≠0 := by change regVal s 22≠0; rw [h22,hj']; simp [boolWord]
    refine ⟨t,2,Runs.yes hn (Runs.prim _ _),by decide,?_,rfl,rfl⟩
    rw [ite_eq_right hj]
    exact encode_exact _ _ (by omega)

theorem flag_preserves (off : ℕ) (r : Reg) (h : r≠7 ∧ r≠23 ∧ r≠22) :
    preserves r (flagCode off) := by
  exact ⟨by simp [readEnd,block,preserves,preservesInstr,h.1,h.2.1],
    read_preserves r ⟨h.1,h.2.2⟩⟩

theorem succ_preserves (r : Reg) (h : r≠2 ∧ r≠5 ∧ r≠6) :
    preserves r succCode := by
  simp [succCode,firstCode,firstSetup,block,preserves,preservesInstr,Arith.instr,h.1,h.2.1,h.2.2]

#print axioms flag_runs
#print axioms succ_runs
end AssemblyP1.CleanRAMGraphSuccessor
