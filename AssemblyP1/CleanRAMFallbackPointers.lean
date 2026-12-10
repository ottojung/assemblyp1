import AssemblyP1.CleanRAMLexLoop

/-! Retrieve the two actual read pointers from the candidate and
best arc records, and initialize the lexicographic comparison. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMFallbackPointers
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMChainMemory (Idx)
open CleanRAMArcLoop CleanRAMArcStore CleanRAMAdjacencySource
open CleanRAMPlacement (get_of_regVal ReadAt)
open CleanObservedGraph CleanArrayPropagation CleanCircularMatcher ResearchQuestions
variable {w L K : ℕ}

def addresses : List Arith :=
  [.imm 6 7,.bin .mul 5 25 6,.bin .add 5 16 5,.bin .mul 8 23 6,.bin .add 8 16 8]
def reads : List Instr := [.load 0 5,.load 1 8]
def decodePtrs : List Arith :=
  [.imm 6 1,.bin .sub 0 0 6,.bin .sub 1 1 6,.imm 6 0,.bin .add 2 31 6,.imm 12 0]
def code : Code := .seq (block (addresses.map Arith.instr))
  (.seq (block reads) (block (decodePtrs.map Arith.instr)))

theorem pointer_of_arc (s : State w) (lo hi arc : ℕ) (a : Array (Arc L K))
    (ha : ArcListAt s lo hi arc a.toList) (i : Idx a) :
    ∃ p,lo≤ p ∧ p+L≤ hi ∧ s.mem (encode w (arc+7*i.val))=encode w (p+1) ∧
      ReadAt s p (wordAt a i) := by
  have h := arc_get s lo hi arc a.toList ha i.val (by simp)
  rw [Array.getElem_toList] at h
  obtain ⟨p,hlo,hhi,hp,h1,h2,h3,hr⟩ := h.1.1
  exact ⟨p,hlo,hhi,hp,hr⟩

theorem setup_runs (s : State w) (arc p q : ℕ) (a : Array (Arc L K)) (i j : Idx a)
    (h16 : regVal s 16=arc) (h25 : regVal s 25=i.val) (h23 : regVal s 23=j.val)
    (h31 : regVal s 31=L)
    (hp : s.mem (encode w (arc+7*i.val))=encode w (p+1))
    (hq : s.mem (encode w (arc+7*j.val))=encode w (q+1))
    (hf : arc+7*a.size+1<2^w) (hpfit : p+1<2^w) (hqfit : q+1<2^w) :
    ∃ t,Runs code s t 31 ∧ CleanRAMLexLoop.Ready t p q L ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hi := i.isLt
  have hj := j.isLt
  have hsafe : Safe w addresses (regVal s) := by
    simp [addresses,Safe,Arith.result,Arith.update,Arith.dst,natEval,h16,h25,h23,
      show 7<2^w by omega,show i.val*7<2^w by omega,show j.val*7<2^w by omega,
      show arc+i.val*7<2^w by omega,show arc+j.val*7<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines addresses s hsafe
  have hu5 : regVal u 5=arc+7*i.val := by
    rw [hur]; simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h16,h25,Nat.mul_comm]
  have hu8 : regVal u 8=arc+7*j.val := by
    rw [hur]; simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h16,h23,Nat.mul_comm]
  let v := execBlock reads u
  have hv : Runs (block reads) u v 5 := block_runs _ _
  have hv0 : regVal v 0=p+1 := by
    change (u.mem (u.get 5)).val=_
    rw [get_of_regVal u 5 (arc+7*i.val) hu5 (by omega),hum,hp,encode_exact _ _ hpfit]
  have hv1 : regVal v 1=q+1 := by
    change (u.mem (u.get 8)).val=_
    rw [get_of_regVal u 8 (arc+7*j.val) hu8 (by omega),hum,hq,encode_exact _ _ hqfit]
  have hv31 : regVal v 31=L := by
    change regVal u 31=L
    rw [hur]; simp [addresses,calculate,Arith.update,Arith.dst,h31]
  have hL : L< 2^w := hv31 ▸ (v.get 31).isLt
  have hsafe' : Safe w decodePtrs (regVal v) := by
    simp [decodePtrs,Safe,Arith.result,Arith.update,Arith.dst,natEval,hv0,hv1,hv31,hL,
      show 1<2^w by omega,show 0<2^w by omega,show p< 2^w by omega,show q< 2^w by omega]
  obtain ⟨t,ht,htr,htm,htb⟩ := block_refines decodePtrs v hsafe'
  refine ⟨t,Runs.seq hu (Runs.seq hv ht),⟨?_,?_,?_,?_⟩,htm.trans hum,htb.trans hub⟩ <;> rw [htr] <;>
    simp [decodePtrs,calculate,Arith.result,Arith.update,Arith.dst,natEval,hv0,hv1,hv31]

theorem preserves_setup (r : Reg) (h : r≠0 ∧ r≠1 ∧ r≠2 ∧ r≠5 ∧ r≠6 ∧ r≠8 ∧ r≠12) :
    preserves r code := by
  simp [code,addresses,reads,decodePtrs,block,preserves,preservesInstr,Arith.instr,
    h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2]

#print axioms setup_runs
end AssemblyP1.CleanRAMFallbackPointers
