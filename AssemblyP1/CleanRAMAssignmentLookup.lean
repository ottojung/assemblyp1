import AssemblyP1.CleanRAMGraphAssignment

/-! Constant-time access to the exact representative and flag.
The chain table's absent entries use the source self default.
The fallback branch uses its single retained ID. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMAssignmentLookup
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMGraphAssignment CleanRAMChainMemory
open CleanRAMGraphSuccessor (succWord)
open CleanRAMReachMarks (boolWord)
open CleanRAMPlacement (get_of_regVal)
open CleanObservedGraph CleanArrayPropagation CleanGraphAssignment
variable {w L K : ℕ}

def addresses : List Arith :=
  [.imm 7 2,.bin .mul 5 25 7,.bin .add 5 18 5,.bin .add 6 19 25]
def reads : List Instr := [.load 13 5,.load 6 6]
def decodeRep : List Arith := [.imm 7 1,.bin .sub 22 6 7]
def seeded : Code := .seq (block (addresses.map Arith.instr))
  (.seq (block reads) (.branch 6 (block (decodeRep.map Arith.instr)) (.prim (.mov 22 25))))
def fallback : List Arith :=
  [.imm 7 0,.bin .add 22 23 7,.bin .eq 13 25 23]
def code : Code := .branch 30 seeded (block (fallback.map Arith.instr))

theorem seeded_runs (s : State w) (base dst : ℕ) (a : Array (Arc L K)) (i : Idx a)
    (r : Table a) (seed : Array Bool)
    (h18 : regVal s 18=base) (h19 : regVal s 19=dst) (h25 : regVal s 25=i.val)
    (hr : RepAt s dst a r) (hb : SeedAt s base a seed)
    (hsep : base+2*a.size≤ dst) (hf : dst+a.size+1<2^w) :
    ∃ t k,Runs seeded s t k ∧ k≤22 ∧ regVal t 22=((r.getD i.val none).getD i).val ∧
      regVal t 13=boolWord (seed.getD i.val false) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hi := i.isLt
  have hsafe : Safe w addresses (regVal s) := by
    simp [addresses,Safe,Arith.result,Arith.update,Arith.dst,natEval,h18,h19,h25,
      show 2<2^w by omega,show i.val*2<2^w by omega,show base+i.val*2<2^w by omega,
      show dst+i.val<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines addresses s hsafe
  have hu5 : regVal u 5=base+2*i.val := by
    rw [hur]; simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h18,h25,Nat.mul_comm]
  have hu6 : regVal u 6=dst+i.val := by
    rw [hur]; simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h19,h25]
  have hu25 : regVal u 25=i.val := by
    rw [hur]; simp [addresses,calculate,Arith.update,Arith.dst,h25]
  let v := execBlock reads u
  have hv : Runs (block reads) u v 5 := block_runs _ _
  have hv6 : regVal v 6=succWord (r.getD i.val none) := by
    change (u.mem (u.get 6)).val=_
    have hfit := succ_fit a (r.getD i.val none)
    rw [get_of_regVal u 6 (dst+i.val) hu6 (by omega),hum,hr i,encode_exact _ _ (by omega)]
  have hv13 : regVal v 13=boolWord (seed.getD i.val false) := by
    change (u.mem (u.get 5)).val=_
    have hfit : boolWord (seed.getD i.val false)<2^w := by
      have h1 : 1<2^w := by omega
      cases seed.getD i.val false <;> simp [boolWord,h1]
    rw [get_of_regVal u 5 (base+2*i.val) hu5 (by omega),hum,hb i,encode_exact _ _ hfit]
  cases he : r.getD i.val none with
  | none =>
    have hz : (v.get 6).val=0 := by change regVal v 6=0; rw [hv6,he]; rfl
    let t := (Instr.mov 22 25).exec v
    refine ⟨t,18,Runs.seq hu (Runs.seq hv (Runs.no hz (Runs.prim _ _))),by decide,?_,hv13,hum,hub⟩
    change regVal u 25=_
    exact hu25
  | some j =>
    have hj := j.isLt
    have hv6' : regVal v 6=j.val+1 := by rw [hv6,he]; rfl
    have hsafe' : Safe w decodeRep (regVal v) := by
      simp [decodeRep,Safe,Arith.result,Arith.update,Arith.dst,natEval,hv6',
        show 1<2^w by omega,show j.val<2^w by omega]
    obtain ⟨t,ht,htr,htm,htb⟩ := block_refines decodeRep v hsafe'
    have hyes : (v.get 6).val≠0 := by change regVal v 6≠0; rw [hv6']; omega
    refine ⟨t,22,Runs.seq hu (Runs.seq hv (Runs.yes hyes ht)),by decide,?_,?_,htm.trans hum,htb.trans hub⟩
    · rw [htr]
      simp [decodeRep,calculate,Arith.result,Arith.update,Arith.dst,natEval,hv6']
    · rw [htr]
      simp [decodeRep,calculate,Arith.update,Arith.dst,hv13]

theorem fallback_runs (s : State w) (a : Array (Arc L K)) (i j : Idx a)
    (h25 : regVal s 25=i.val) (h23 : regVal s 23=j.val) (hw : 1<2^w) :
    ∃ t,Runs (block (fallback.map Arith.instr)) s t 7 ∧
      regVal t 22=j.val ∧ regVal t 13=boolWord (i==j) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hj : j.val<2^w := h23 ▸ (s.get 23).isLt
  have hsafe : Safe w fallback (regVal s) := by
    by_cases he : i.val=j.val <;>
      simp [fallback,Safe,Arith.result,Arith.update,Arith.dst,natEval,h25,h23,he,hj,
        show 0<2^w by omega,hw]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines fallback s hsafe
  refine ⟨t,ht,?_,?_,hm,hb⟩
  · rw [hreg]; simp [fallback,calculate,Arith.result,Arith.update,Arith.dst,natEval,h23]
  · rw [hreg]
    by_cases he : i=j
    · subst j
      simp [fallback,calculate,Arith.result,Arith.update,Arith.dst,natEval,h25,h23,boolWord]
    · have he' : i.val≠j.val := fun hh=>he (Fin.ext hh)
      simp [fallback,calculate,Arith.result,Arith.update,Arith.dst,natEval,h25,h23,boolWord,he,he']

theorem lookup_runs (s : State w) (base dst : ℕ) (a : Array (Arc L K)) (hne : 0< a.size) (i : Idx a)
    (hv : ViewAt s base dst a hne) (h25 : regVal s 25=i.val)
    (hsep : base+2*a.size≤ dst) (hf : dst+a.size+1<2^w) :
    let asn := assignment L K a
    ∃ t k,Runs code s t k ∧ k≤23 ∧ regVal t 22=(asn.rep i).val ∧
      regVal t 13=boolWord (asn.flag i) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  dsimp only
  by_cases hm : mode a=true
  · have hr := hv.view
    rw [hm] at hr
    obtain ⟨t,k,ht,hk,ht22,ht13,htm,htb⟩ :=
      seeded_runs s base dst a i (reps a) (sharedTables a).seed hv.tableReg hv.repReg h25
        hr hv.seeds hsep hf
    have hg : (s.get 30).val≠0 := by change regVal s 30≠0; rw [hv.modeReg,hm]; simp [boolWord]
    have hm' : hasSeed a (sharedTables a).seed=true := hm
    refine ⟨t,1+k,Runs.yes hg ht,by omega,?_,?_,htm,htb⟩
    · simpa [assignment,hne,hm',reps] using ht22
    · simpa [assignment,hne,hm'] using ht13
  · have hm' : mode a=false := Bool.eq_false_of_not_eq_true hm
    have hr := hv.view
    rw [hm'] at hr
    obtain ⟨t,ht,ht22,ht13,htm,htb⟩ :=
      fallback_runs s a i (fallbackIdx a hne) h25 hr (by omega)
    have hg : (s.get 30).val=0 := by change regVal s 30=0; rw [hv.modeReg,hm']; rfl
    have hm'' : hasSeed a (sharedTables a).seed=false := hm'
    refine ⟨t,8,Runs.no hg ht,by decide,?_,?_,htm,htb⟩
    · simpa [assignment,hne,hm''] using ht22
    · simpa [assignment,hne,hm''] using ht13

#print axioms lookup_runs
end AssemblyP1.CleanRAMAssignmentLookup
