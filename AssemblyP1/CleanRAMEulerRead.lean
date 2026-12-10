import AssemblyP1.CleanRAMReachRow
import AssemblyP1.CleanStackEuler

/-! One actual Euler adjacency-slot read, followed by an actual read of
the residual count in the three-word weighted record. Edge IDs in rows
are one-based; residual records are indexed by zero-based IDs. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerRead
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMPlacement (get_of_regVal)
open CleanRAMAdjacencyRows
variable {w E : ℕ}

def RemAt (s : State w) (base : ℕ) (rem : Fin E → ℕ) : Prop :=
  ∀ e,s.mem (encode w (base+3*e.val+2))=encode w (rem e)

def SlotStack (s : State w) (base : ℕ) (xs : List (Fin E)) : Prop :=
  ∀ j (hj : j<xs.reverse.length),s.mem (encode w (base+j))=encode w (xs.reverse[j].val+1)

theorem slot_tail (s : State w) (base : ℕ) (e : Fin E) (xs : List (Fin E))
    (hm : SlotStack s base (e::xs)) :
    SlotStack s base xs ∧ s.mem (encode w (base+xs.length))=encode w (e.val+1) := by
  constructor
  · intro j hj
    have hh := hm j (by simp at hj ⊢; omega)
    have he : (e::xs).reverse[j]'(by simp at hj ⊢; omega)=xs.reverse[j] := by
      simp only [List.reverse_cons,List.getElem_append_left hj]
    rwa [he] at hh
  · have hh := hm xs.length (by simp)
    simpa only [List.reverse_cons,List.getElem_append_right (by simp : xs.reverse.length≤xs.length),
      List.length_reverse,Nat.sub_self,List.getElem_cons_zero] using hh

def address : List Arith :=
  [.imm 6 1,.bin .sub 7 5 6,.imm 6 3,.bin .mul 9 7 6,
   .bin .add 9 16 9,.imm 6 2,.bin .add 9 9 6]
def code : Code := .seq (.prim (.load 5 25))
  (.seq (block (address.map Arith.instr)) (.prim (.load 10 9)))

theorem read_runs (s : State w) (base ptr : ℕ) (rem : Fin E → ℕ) (e : Fin E)
    (hb : regVal s 16=base) (hp : regVal s 25=ptr)
    (hslot : s.mem (encode w ptr)=encode w (e.val+1)) (hm : RemAt s base rem)
    (hf : base+3*E+1<2^w) (hval : rem e<2^w) :
    ∃ t,Runs code s t 19 ∧ regVal t 5=e.val+1 ∧ regVal t 7=e.val ∧
      regVal t 9=base+3*e.val+2 ∧ regVal t 10=rem e ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hE := e.isLt
  have hpfit : ptr<2^w := hp ▸ (s.get 25).isLt
  let a := (Instr.load 5 25).exec s
  have ha5 : regVal a 5=e.val+1 := by
    change (s.mem (s.get 25)).val=_
    rw [get_of_regVal s 25 ptr hp hpfit,hslot,encode_exact _ _ (by omega)]
  have ha16 : regVal a 16=base := hb
  have hs : Safe w address (regVal a) := by
    simp [address,Safe,Arith.result,Arith.update,Arith.dst,natEval,ha5,ha16,
      show 1<2^w by omega,show 2<2^w by omega,show 3<2^w by omega,
      show e.val<2^w by omega,show e.val*3<2^w by omega,
      show base+e.val*3<2^w by omega,show base+e.val*3+2<2^w by omega]
  obtain ⟨b,hbRun,hbr,hbm,hbb⟩ := block_refines address a hs
  have hb9 : regVal b 9=base+3*e.val+2 := by
    rw [hbr]; simp [address,calculate,Arith.result,Arith.update,Arith.dst,natEval,ha5,ha16,Nat.mul_comm]
  have hb5 : regVal b 5=e.val+1 := by
    rw [hbr]; simp [address,calculate,Arith.result,Arith.update,Arith.dst,natEval,ha5]
  have hb7 : regVal b 7=e.val := by
    rw [hbr]; simp [address,calculate,Arith.result,Arith.update,Arith.dst,natEval,ha5]
  let t := (Instr.load 10 9).exec b
  have ht10 : regVal t 10=rem e := by
    change (b.mem (b.get 9)).val=_
    rw [get_of_regVal b 9 _ hb9 (by omega),hbm]
    change (s.mem (encode w (base+3*e.val+2))).val=_
    rw [hm e,encode_exact _ _ hval]
  exact ⟨t,Runs.seq (Runs.prim _ _) (Runs.seq hbRun (Runs.prim _ _)),
    hb5,hb7,hb9,ht10,hbm,hbb⟩

theorem read_preserves (r : Reg) (hr : r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠9 ∧ r≠10) :
    preserves r code := by
  simp [code,address,block,preserves,preservesInstr,Arith.instr,
    hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2]

#print axioms read_runs
end AssemblyP1.CleanRAMEulerRead
