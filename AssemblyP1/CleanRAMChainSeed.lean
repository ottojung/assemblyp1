import AssemblyP1.CleanRAMChainLoop

/-! Read the next seed flag and execute the source fold's optional
chain assignment. A false seed performs no chain work. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMChainSeed
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMChainMemory
open CleanRAMReachMarks (boolWord)
open CleanRAMPlacement (get_of_regVal)
open CleanRAMCopy (Outside)
open CleanObservedGraph CleanArrayPropagation
variable {w L K : ℕ}

structure Ready (s : State w) (base dst i left : ℕ) (a : Array (Arc L K)) : Prop where
  baseReg : regVal s 18=base
  destReg : regVal s 19=dst
  ptrReg : regVal s 14=base+2*i
  idReg : regVal s 25=i+1
  countReg : regVal s 27=left
  edgeReg : regVal s 28=a.size

def setup : List Instr := [.mov 22 25,.mov 23 25,.mov 26 28]
def active : Code := .seq (block setup) CleanRAMChainLoop.code
def code : Code := .seq (.prim (.load 13 14)) (.branch 13 active .skip)

theorem code_preserves (r : Reg) (h : r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠8 ∧ r≠13 ∧ r≠22 ∧ r≠23 ∧ r≠26) :
    preserves r code := by
  have hc : preserves r CleanRAMChainLoop.code :=
    CleanRAMChainLoop.code_preserves r ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩
  refine ⟨h.2.2.2.2.1,⟨?_,hc⟩,trivial⟩
  simp [setup,block,preserves,preservesInstr,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2]

theorem ready_frame (s t : State w) (base dst i left : ℕ) (a : Array (Arc L K)) (k : ℕ)
    (hr : Ready s base dst i left a) (h : Runs code s t k) : Ready t base dst i left a := by
  have hreg (r : Reg) (hh : r∈[(18 : Reg),19,14,25,27,28]) : regVal t r=regVal s r := by
    apply congrArg Fin.val
    apply run_frame h
    apply code_preserves
    simp at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ⟨(hreg 18 (by decide)).trans hr.baseReg,(hreg 19 (by decide)).trans hr.destReg,
    (hreg 14 (by decide)).trans hr.ptrReg,(hreg 25 (by decide)).trans hr.idReg,
    (hreg 27 (by decide)).trans hr.countReg,(hreg 28 (by decide)).trans hr.edgeReg⟩

set_option maxHeartbeats 1000000 in
theorem seed_runs (s : State w) (base dst left : ℕ) (a : Array (Arc L K))
    (succ r : Table a) (seed : Array Bool) (i : Idx a) (cnt : ℕ)
    (hr : Ready s base dst i.val left a)
    (hm : RepAt s dst a r) (hs : SuccAt s base a succ) (hb : SeedAt s base a seed)
    (hsize : r.size=a.size) (hsep : base+2*a.size≤ dst) (hf : dst+a.size+1<2^w) :
    let res := CleanGraphAssignmentCost.assignStep a succ seed (r,cnt) i
    ∃ t k,Runs code s t k ∧ k≤30*(res.2-cnt)+26 ∧
      Ready t base dst i.val left a ∧ RepAt t dst a res.1 ∧
      cnt≤ res.2 ∧ res.1.size=a.size ∧
      (∀ p,Outside p dst a.size → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  have hi := i.isLt
  let u := (Instr.load 13 14).exec s
  have hu13 : regVal u 13=boolWord (seed.getD i.val false) := by
    change (s.mem (s.get 14)).val=_
    have hfit : boolWord (seed.getD i.val false)<2^w := by
      have h1 : 1<2^w := by omega
      cases seed.getD i.val false <;> simp [boolWord,h1]
    rw [get_of_regVal s 14 (base+2*i.val) hr.ptrReg (by omega),hb i,encode_exact _ _ hfit]
  by_cases he : seed.getD i.val false=true
  · let v := execBlock setup u
    have hv : Runs (block setup) u v 7 := block_runs _ _
    have hvr : CleanRAMChainLoop.Ready v base dst a.size a (some i) i :=
      ⟨hr.baseReg,hr.destReg,hr.idReg,hr.idReg,hr.edgeReg⟩
    obtain ⟨t,k,ht,hk,ht26,htm,htf,htb⟩ :=
      CleanRAMChainLoop.loop_runs v base dst a.size a succ r (some i) i hvr hm hs hsize hsep hf
    have hg : (u.get 13).val≠0 := by change regVal u 13≠0; rw [hu13,he]; simp [boolWord]
    have hrun : Runs code s t (11+k) := by
      simpa [code,active,show 1+1+(1+(1+7+k))=11+k by omega] using
        Runs.seq (Runs.prim (.load 13 14) s) (Runs.yes hg (Runs.seq hv ht))
    refine ⟨t,11+k,hrun,?_,ready_frame s t base dst i.val left a _ hr hrun,?_,?_,?_,htf,htb⟩
    · simp only [CleanGraphAssignmentCost.assignStep,he,ite_true,Nat.add_sub_cancel_left]
      omega
    · simpa [CleanGraphAssignmentCost.assignStep,he] using htm
    · simp [CleanGraphAssignmentCost.assignStep,he]
    · simp [CleanGraphAssignmentCost.assignStep,he,markChain_size,hsize]
  · have he' : seed.getD i.val false=false := Bool.eq_false_of_not_eq_true he
    have hz : (u.get 13).val=0 := by change regVal u 13=0; rw [hu13,he']; rfl
    have hrun : Runs code s u 4 :=
      Runs.seq (Runs.prim _ _) (Runs.no hz (Runs.skip u))
    refine ⟨u,4,hrun,by simp [CleanGraphAssignmentCost.assignStep,he],
      ready_frame s u base dst i.val left a _ hr hrun,?_,?_,?_,fun _ _=>rfl,rfl⟩
    · simpa [CleanGraphAssignmentCost.assignStep,he] using (show RepAt u dst a r from hm)
    · simp [CleanGraphAssignmentCost.assignStep,he]
    · simp [CleanGraphAssignmentCost.assignStep,he,hsize]

#print axioms seed_runs
end AssemblyP1.CleanRAMChainSeed
