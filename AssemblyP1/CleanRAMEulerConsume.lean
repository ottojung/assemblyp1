import AssemblyP1.CleanRAMEulerStack

/-! Re-read the selected edge's actual residual and head fields, and
decrement the residual in place. The head and edge ID are returned for
the two stack pushes; no other memory cell is written. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerConsume
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMEulerRead CleanRAMEulerStack
open CleanRAMCopy (Outside)
variable {w K E : ℕ}

def addr : List Arith :=
  [.imm 6 1,.bin .sub 7 8 6,.imm 6 3,.bin .mul 9 7 6,.bin .add 9 16 9,
   .imm 6 2,.bin .add 9 9 6,.imm 6 1,.bin .sub 5 9 6]
def addrCode : Code := block (addr.map Arith.instr)
def consume : List Instr := [.load 2 5,.load 10 9,.bin .sub 10 10 6,.store 9 10]
def code : Code := .seq addrCode (block consume)

theorem addr_runs (s : State w) (base : ℕ) (e : Fin E)
    (h16 : regVal s 16=base) (h8 : regVal s 8=e.val+1)
    (hf : base+3*E+1<2^w) :
    ∃ t,Runs addrCode s t 19 ∧ regVal t 7=e.val ∧ regVal t 9=base+3*e.val+2 ∧
      regVal t 5=base+3*e.val+1 ∧ regVal t 6=1 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hE := e.isLt
  have hs : Safe w addr (regVal s) := by
    simp [addr,Safe,Arith.result,Arith.update,Arith.dst,natEval,h16,h8,
      show 1<2^w by omega,show 2<2^w by omega,show 3<2^w by omega,
      show e.val<2^w by omega,show e.val*3<2^w by omega,show base+e.val*3<2^w by omega,
      show base+e.val*3+2<2^w by omega]
    omega
  obtain ⟨t,ht,htr,htm,htb⟩ := block_refines addr s hs
  refine ⟨t,ht,?_,?_,?_,?_,htm,htb⟩ <;> rw [htr] <;>
    simp [addr,calculate,Arith.result,Arith.update,Arith.dst,natEval,h16,h8,Nat.mul_comm]

theorem consume_runs (s : State w) (base : ℕ) (e : Fin E) (head : Fin K)
    (rem : Fin E → ℕ) (h16 : regVal s 16=base) (h8 : regVal s 8=e.val+1)
    (hm : RemAt s base rem) (hh : s.mem (encode w (base+3*e.val+1))=encode w head.val)
    (hf : base+3*E+1<2^w) (hK : K<2^w) (hr : rem e<2^w) :
    ∃ t,Runs code s t 29 ∧ regVal t 7=e.val ∧ regVal t 2=head.val ∧
      RemAt t base (fun i=>if i=e then rem i-1 else rem i) ∧
      (∀ x : Word w,x≠encode w (base+3*e.val+2) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu7,hu9,hu5,hu6,hum,hub⟩ := addr_runs s base e h16 h8 hf
  let a := (Instr.load 2 5).exec u
  have ha2 : regVal a 2=head.val := load_cell u 2 5 _ _ hu5 (head.isLt.trans hK) (by rw [hum]; exact hh)
  let b := (Instr.load 10 9).exec a
  have hb10 : regVal b 10=rem e := load_cell a 10 9 _ _ hu9 hr (by change u.mem _=_; rw [hum]; exact hm e)
  let c := (Instr.bin .sub 10 10 6).exec b
  have hc10 : regVal c 10=rem e-1 := by
    change (CleanRAMArithmetic.sub (b.get 10) (b.get 6)).val=_
    rw [sub_exact]
    change regVal b 10-regVal b 6=_
    rw [hb10,show regVal b 6=1 from hu6]
  let t := (Instr.store 9 10).exec c
  obtain ⟨htval,htf,htb,htr⟩ := store_cell c 9 10 _ _ (show regVal c 9=_ from hu9) hc10
  have hframe (x : Word w) (hx : x≠encode w (base+3*e.val+2)) : t.mem x=s.mem x :=
    (htf x hx).trans (congrFun hum x)
  refine ⟨t,Runs.seq hu (block_runs consume u),hu7,ha2,?_,hframe,htb.trans hub⟩
  intro i
  by_cases he : i=e
  · subst i
    simpa using htval
  · simp only [ite_eq_right he]
    rw [hframe _ ?_]
    · exact hm i
    · intro heq
      have hval := congrArg Fin.val heq
      rw [encode_exact _ _ (by have := i.isLt; omega),encode_exact _ _ (by have := e.isLt; omega)] at hval
      exact he (Fin.ext (by omega))

local instance (r : Reg) (c : Code) : Decidable (preserves r c) :=
  CleanRAMGraphLengthFrame.codeDec r c

theorem consume_preserves (r : Reg) (hr : r∈[(11:Reg),12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]) :
    preserves r code := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

#print axioms consume_runs
end AssemblyP1.CleanRAMEulerConsume
