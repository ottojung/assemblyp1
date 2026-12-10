import AssemblyP1.CleanRAMReachInit

/-! Read one endpoint of the current arc, consult the visited table,
and accumulate the conjunction as a machine Boolean. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMReachCheckEnd
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMReachMarks
open CleanRAMPlacement (get_of_regVal)
open CleanDenseReachability (seen)
variable {w K : ℕ}

def readEnd (off : ℕ) : List Instr := [.imm 7 off,.bin .add 7 27 7,.load 23 7]
def code (off : ℕ) : Code := .seq (block (readEnd off))
  (.seq readCode (.prim (.bin .mul 29 29 22)))

theorem read_end_runs (s : State w) (ptr off : ℕ) (v : Fin K)
    (hp : regVal s 27=ptr) (hm : s.mem (encode w (ptr+off))=encode w v.val)
    (hoff : off<7) (hf : ptr+7<2^w) (hK : K< 2^w) :
    ∃ t,Runs (block (readEnd off)) s t 7 ∧ regVal t 23=v.val ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let u := (Instr.imm 7 off).exec s
  have hu7 : regVal u 7=off := encode_exact _ _ (by omega)
  have hu27 : regVal u 27=ptr := hp
  let q := (Instr.bin .add 7 27 7).exec u
  have hq7 : regVal q 7=ptr+off := by
    change (CleanRAMArithmetic.add (u.get 27) (u.get 7)).val=_
    rw [add_exact _ _ (by change regVal u 27+regVal u 7<2^w; rw [hu27,hu7]; omega)]
    change regVal u 27+regVal u 7=_
    rw [hu27,hu7]
  let t := (Instr.load 23 7).exec q
  have ht23 : regVal t 23=v.val := by
    change (s.mem (q.get 7)).val=_
    rw [get_of_regVal q 7 (ptr+off) hq7 (by omega),hm,encode_exact _ _ (by have := v.isLt; omega)]
  exact ⟨t,block_runs _ _,ht23,rfl,rfl⟩

theorem check_runs (s : State w) (ptr base off : ℕ) (v : Fin K) (st : CleanDenseReachability.State K)
    (ok : Bool) (hp : regVal s 27=ptr) (hb : regVal s 17=base) (hok : regVal s 29=boolWord ok)
    (hm : s.mem (encode w (ptr+off))=encode w v.val) (hmarks : MarksAt s base st)
    (hoff : off<7) (hf : ptr+7<2^w) (hbase : base+K+1<2^w) :
    ∃ t,Runs (code off) s t 15 ∧ regVal t 29=boolWord (ok && seen st v) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu23,hum,hub⟩ := read_end_runs s ptr off v hp hm hoff hf (by omega)
  have hureg (r : Reg) (hr : r≠7 ∧ r≠23) : regVal u r=regVal s r := by
    apply congrArg Fin.val
    apply run_frame hu
    simp [readEnd,block,preserves,preservesInstr,hr.1,hr.2]
  have huM : MarksAt u base st := by
    intro x
    rw [hum]
    exact hmarks x
  obtain ⟨q,hq,hq22,hqm,hqb⟩ := CleanRAMReachMarks.read_runs u base st v
    ((hureg 17 (by decide)).trans hb) hu23 huM hbase
  have hq29 : regVal q 29=boolWord ok :=
    (congrArg Fin.val (run_frame hq (read_preserves 29 (by decide)))).trans ((hureg 29 (by decide)).trans hok)
  let t := (Instr.bin .mul 29 29 22).exec q
  have ht29 : regVal t 29=boolWord (ok && seen st v) := by
    change (CleanRAMArithmetic.mul (q.get 29) (q.get 22)).val=_
    have hfit : boolWord ok*boolWord (seen st v)<2^w := by
      have h1 : 1<2^w := by omega
      cases ok <;> cases seen st v <;> simp [boolWord,h1]
    rw [mul_exact _ _ (by change regVal q 29*regVal q 22<2^w; rw [hq29,hq22]; exact hfit)]
    change regVal q 29*regVal q 22=_
    rw [hq29,hq22]
    cases ok <;> cases seen st v <;> rfl
  exact ⟨t,Runs.seq hu (Runs.seq hq (Runs.prim _ _)),ht29,hqm.trans hum,hqb.trans hub⟩

theorem check_preserves (off : ℕ) (r : Reg) (hr : r≠7 ∧ r≠23 ∧ r≠22 ∧ r≠29) :
    preserves r (code off) := by
  refine ⟨?_,read_preserves r ⟨hr.1,hr.2.2.1⟩,hr.2.2.2⟩
  simp [readEnd,block,preserves,preservesInstr,hr.1,hr.2.1]

#print axioms check_runs
end AssemblyP1.CleanRAMReachCheckEnd
