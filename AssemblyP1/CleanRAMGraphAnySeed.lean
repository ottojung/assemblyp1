import AssemblyP1.CleanRAMGraphTables

/-! Decide whether any source seed exists, from the actual shared
edge table. The result in register 30 selects chain or fallback. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphAnySeed
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMGraphSeedSucc CleanGraphAssignment CleanObservedGraph
open CleanRAMReachMarks (boolWord)
open CleanRAMPlacement (get_of_regVal)
variable {w L K : ℕ}

structure Ready (s : State w) (ptr left : ℕ) (b : Bool) : Prop where
  ptrReg : regVal s 27=ptr
  countReg : regVal s 26=left
  flag : regVal s 30=boolWord b

def SeedsAt (s : State w) (ptr : ℕ) : List Bool → Prop
  | [] => True
  | b::bs => s.mem (encode w ptr)=encode w (boolWord b) ∧ SeedsAt s (ptr+2) bs

def advance : List Arith :=
  [.bin .add 30 30 5,.imm 6 0,.bin .lt 30 6 30,
   .imm 6 2,.bin .add 27 27 6,.imm 6 1,.bin .sub 26 26 6]
def body : Code := .seq (.prim (.load 5 27)) (block (advance.map Arith.instr))
def loopCode : Code := .loop 26 CleanRAMGraphAnySeed.body

theorem body_runs (s : State w) (ptr left : ℕ) (b c : Bool)
    (hr : Ready s ptr (left+1) b) (hm : s.mem (encode w ptr)=encode w (boolWord c))
    (hf : ptr+2<2^w) :
    ∃ t,Runs body s t 17 ∧ Ready t (ptr+2) left (b||c) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let u := (Instr.load 5 27).exec s
  have hfit : boolWord c<2^w := by
    have h1 : 1<2^w := by omega
    cases c <;> simp [boolWord,h1]
  have hu5 : regVal u 5=boolWord c := by
    change (s.mem (s.get 27)).val=_
    rw [get_of_regVal s 27 ptr hr.ptrReg (by omega),hm,encode_exact _ _ hfit]
  have hu : Ready u ptr (left+1) b := ⟨hr.ptrReg,hr.countReg,hr.flag⟩
  have hl : left<2^w := by
    have h := (s.get 26).isLt
    change regVal s 26<2^w at h
    rw [hr.countReg] at h
    omega
  have hsafe : Safe w advance (regVal u) := by
    cases b <;> cases c <;> simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hu5,hu.flag,hu.ptrReg,hu.countReg,boolWord,hf,hl,
      show 0<2^w by omega,show 1<2^w by omega,show 2<2^w by omega]
  obtain ⟨t,ht,hv,htm,htb⟩ := block_refines advance u hsafe
  refine ⟨t,Runs.seq (Runs.prim _ _) ht,⟨?_,?_,?_⟩,htm,htb⟩
  · rw [hv]; simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hu.ptrReg]
  · rw [hv]; simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hu.countReg]
  · rw [hv]
    cases b <;> cases c <;> simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hu.flag,hu5,boolWord]

theorem seeds_mem (s t : State w) (ptr : ℕ) (bs : List Bool)
    (h : SeedsAt s ptr bs) (hm : t.mem=s.mem) : SeedsAt t ptr bs := by
  induction bs generalizing ptr with
  | nil => trivial
  | cons b bs ih => exact ⟨hm.symm ▸ h.1,ih (ptr+2) h.2⟩

theorem loop_runs (s : State w) (ptr : ℕ) (bs : List Bool) (b : Bool)
    (hr : Ready s ptr bs.length b) (hm : SeedsAt s ptr bs) (hf : ptr+2*bs.length<2^w) :
    ∃ t k,Runs loopCode s t k ∧ k≤18*bs.length+1 ∧
      Ready t (ptr+2*bs.length) 0 (b||bs.any id) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  induction bs generalizing s ptr b with
  | nil => exact ⟨s,1,Runs.done hr.countReg,by simp,by simpa using hr,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨u,hu,hur,hum,hub⟩ := body_runs s ptr cs.length b c hr hm.1
      (by simp only [List.length_cons] at hf; omega)
    have hum' := seeds_mem s u (ptr+2) cs hm.2 hum
    obtain ⟨t,k,ht,hk,htr,htm,htb⟩ := ih u (ptr+2) (b||c) hur hum'
      (by simp only [List.length_cons] at hf; omega)
    have hg : (s.get 26).val≠0 := by change regVal s 26≠0; rw [hr.countReg]; simp
    refine ⟨t,1+17+k,Runs.more hg hu ht,?_,?_,htm.trans hum,htb.trans hub⟩
    · simp only [List.length_cons]; omega
    · constructor
      · rw [htr.ptrReg]; simp only [List.length_cons]; omega
      · exact htr.countReg
      · simpa only [List.any_cons,Bool.or_assoc,id_eq] using htr.flag

theorem seeds_of_get (s : State w) (ptr : ℕ) (bs : List Bool)
    (h : ∀ j (hj : j< bs.length),s.mem (encode w (ptr+2*j))=encode w (boolWord bs[j])) :
    SeedsAt s ptr bs := by
  induction bs generalizing ptr with
  | nil => trivial
  | cons b bs ih =>
    have hh := h 0 (by simp)
    change s.mem (encode w (ptr+2*0))=encode w (boolWord b) at hh
    refine ⟨by simpa using hh,?_⟩
    apply ih
    intro j hj
    have hh' := h (j+1) (by simpa using hj)
    change s.mem (encode w (ptr+2*(j+1)))=encode w (boolWord bs[j]) at hh'
    simpa only [Nat.mul_succ,Nat.add_assoc,Nat.add_comm 2] using hh'

def setup : List Arith :=
  [.bin .add 27 17 21,.imm 6 0,.bin .add 26 28 6,.imm 30 0]
def code : Code := .seq (block (setup.map Arith.instr)) loopCode

theorem any_runs (s : State w) (base : ℕ) (a : Array (Arc L K))
    (h17 : regVal s 17=base) (h21 : regVal s 21=K) (h28 : regVal s 28=a.size)
    (ht : TablesAt s (base+K) a) (hf : base+K+2*a.size+1<2^w) :
    ∃ t k,Runs code s t k ∧ k≤18*a.size+11 ∧
      regVal t 30=boolWord (hasSeed a (sharedTables a).seed) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h17,h21,h28,
      show base+K<2^w by omega,show 0<2^w by omega,show a.size<2^w by omega]
  obtain ⟨u,hu,hreg,hum,hub⟩ := block_refines setup s hs
  have hur : Ready u (base+K) a.size false := by
    constructor <;> rw [hreg] <;> simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h17,h21,h28,boolWord]
  let bs := (List.finRange a.size).map fun i=>(sharedTables a).seed.getD i.val false
  have hbs : SeedsAt u (base+K) bs := by
    apply seeds_of_get
    intro j hj
    have hj' : j< a.size := by simpa [bs] using hj
    rw [hum]
    simp only [bs,List.getElem_map,List.getElem_finRange]
    exact (ht ⟨j,hj'⟩).1
  obtain ⟨t,k,ht',hk,htr,htm,htb⟩ := loop_runs u (base+K) bs false
    (by simpa [bs] using hur) hbs (by simp [bs]; omega)
  refine ⟨t,1+9+k,Runs.seq hu ht',?_,?_,htm.trans hum,htb.trans hub⟩
  · simp [bs] at hk
    omega
  · simpa [bs,hasSeed,Function.comp_def] using htr.flag

#print axioms any_runs
end AssemblyP1.CleanRAMGraphAnySeed
