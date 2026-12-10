import AssemblyP1.CleanRAMReachStack

/-! Read/write the dense Boolean visited table. No bit tape access
is needed; booleans are represented by full machine words. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMReachMarks
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMPlacement (get_of_regVal)
open CleanRAMCopy (Outside)
open CleanDenseReachability (seen mark seen_mark init)
variable {w K : ℕ}

def boolWord (b : Bool) : ℕ := if b then 1 else 0

def MarksAt (s : State w) (base : ℕ) (st : CleanDenseReachability.State K) : Prop :=
  ∀ v : Fin K,s.mem (encode w (base+v.val))=encode w (boolWord (seen st v))

def readCode : Code := block [.bin .add 7 17 23,.load 22 7]
def writeCode : Code := block [.imm 6 1,.bin .add 7 17 23,.store 7 6]

theorem marks_frame (s t : State w) (base : ℕ) (st : CleanDenseReachability.State K)
    (h : MarksAt s base st) (hf : ∀ j< K,t.mem (encode w (base+j))=s.mem (encode w (base+j))) :
    MarksAt t base st := fun v => (hf v.val v.isLt).trans (h v)

theorem read_runs (s : State w) (base : ℕ) (st : CleanDenseReachability.State K) (v : Fin K)
    (hb : regVal s 17=base) (hv : regVal s 23=v.val)
    (hm : MarksAt s base st) (hf : base+K+1<2^w) :
    ∃ t,Runs readCode s t 5 ∧ regVal t 22=boolWord (seen st v) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let u := (Instr.bin .add 7 17 23).exec s
  have hu : regVal u 7=base+v.val := by
    change (CleanRAMArithmetic.add (s.get 17) (s.get 23)).val=_
    rw [add_exact _ _ (by change regVal s 17+regVal s 23<2^w; rw [hb,hv]; have := v.isLt; omega)]
    change regVal s 17+regVal s 23=_
    rw [hb,hv]
  let t := (Instr.load 22 7).exec u
  have ht : regVal t 22=boolWord (seen st v) := by
    change (s.mem (u.get 7)).val=_
    have hbfit : boolWord (seen st v)<2^w := by
      have hf' : 1<2^w := by omega
      cases seen st v <;> simp [boolWord,hf']
    rw [get_of_regVal u 7 (base+v.val) hu (by have := v.isLt; omega),hm,encode_exact _ _ hbfit]
  exact ⟨t,block_runs _ _,ht,rfl,rfl⟩

theorem write_runs (s : State w) (base : ℕ) (st : CleanDenseReachability.State K) (v : Fin K)
    (todo : List (Fin K)) (hb : regVal s 17=base) (hv : regVal s 23=v.val)
    (hm : MarksAt s base st) (hf : base+K+1<2^w) :
    ∃ t,Runs writeCode s t 7 ∧ MarksAt t base (mark st v todo) ∧
      (∀ a,Outside a (base+v.val) 1 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  let u := (Instr.imm 6 1).exec s
  let q := (Instr.bin .add 7 17 23).exec u
  have hu : regVal q 7=base+v.val := by
    change (CleanRAMArithmetic.add (s.get 17) (s.get 23)).val=_
    rw [add_exact _ _ (by change regVal s 17+regVal s 23<2^w; rw [hb,hv]; have := v.isLt; omega)]
    change regVal s 17+regVal s 23=_
    rw [hb,hv]
  let t := (Instr.store 7 6).exec q
  have hmem : t.mem=Function.update s.mem (encode w (base+v.val)) (encode w 1) := by
    change Function.update s.mem (q.get 7) (encode w 1)=_
    rw [get_of_regVal q 7 _ hu (by have := v.isLt; omega)]
  have hframe (p : Word w) (hp : Outside p (base+v.val) 1) : t.mem p=s.mem p := by
    rw [hmem,Function.update_of_ne]
    intro he
    have hh := congrArg Fin.val he
    rw [encode_exact _ _ (by have := v.isLt; omega)] at hh
    unfold Outside at hp; omega
  refine ⟨t,block_runs _ _,?_,hframe,rfl⟩
  intro x
  rw [seen_mark]
  by_cases he : v=x
  · subst x
    simp [hmem,boolWord]
  · rw [ite_eq_right he,hmem,Function.update_of_ne]
    · exact hm x
    · intro hh
      have hx := x.isLt
      have hv' := v.isLt
      have hval := congrArg Fin.val hh
      rw [encode_exact _ _ (by omega),encode_exact _ _ (by omega)] at hval
      exact he (Fin.ext (by omega))

theorem read_preserves (r : Reg) (h : r≠7 ∧ r≠22) : preserves r readCode := by
  simp [readCode,block,preserves,preservesInstr,h.1,h.2]

theorem write_preserves (r : Reg) (h : r≠6 ∧ r≠7) : preserves r writeCode := by
  simp [writeCode,block,preserves,preservesInstr,h.1,h.2]

#print axioms read_runs
#print axioms write_runs
end AssemblyP1.CleanRAMReachMarks
