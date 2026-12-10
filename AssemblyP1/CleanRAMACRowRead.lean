import AssemblyP1.CleanRAMNumeric
import AssemblyP1.CleanRAMRegisterFrame
import AssemblyP1.CleanRAMPlacement
import AssemblyP1.CleanRAMStreamRows

/-! Addressed reads of an Aho–Corasick prefix table. The same fixed
lookup block reads both failure links and transitions, with exact
address arithmetic. The prefix need not occupy all N rows yet. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMACRowRead
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement CleanACBuild

-- Registers 1 base, 5 state, 7 field offset, 8 stride, 6 address,
-- 4 result. Neither the input state nor the field offset is changed.
def addressCode : List Arith :=
  [.bin .mul 6 5 8,.bin .add 6 1 6,.bin .add 6 6 7]
def code : Code := .seq (block (addressCode.map Arith.instr)) (.prim (.load 4 6))

def field (r : Row) (off : Fin 5) : ℕ :=
  if h : off.val=0 then r.fail else
    r.go.get ⟨off.val-1,by have := off.isLt; omega⟩

def PrefixAt {w : ℕ} (s : State w) (base : ℕ) (rows : Array Row) : Prop :=
  ∀ (i : Fin rows.size) (off : Fin 5),
    s.mem (encode w (base+5*i.val+off.val))=encode w (field rows[i] off)

theorem field_zero (r : Row) : field r 0=r.fail := by simp [field]
theorem field_go (r : Row) (a : Letter) :
    field r ⟨1+a.val,by have := a.isLt; omega⟩=r.go.get a := by
  simp [field]

theorem read_runs {w : ℕ} (s : State w) (base i off : ℕ)
    (hb : regVal s 1=base) (hi : regVal s 5=i)
    (ho : regVal s 7=off) (hs : regVal s 8=5)
    (hw : base+5*i+off<2^w) :
    ∃ t, Runs code s t 9 ∧
      t.get 4=s.mem (encode w (base+5*i+off)) ∧ t.mem=s.mem ∧ t.bits=s.bits ∧
      (∀ r : Reg, r≠4 → r≠6 → t.get r=s.get r) := by
  have hmul : i*5<2^w := by omega
  have hadd : base+i*5<2^w := by omega
  have hsum : base+i*5+off<2^w := by omega
  have hsafe : Safe w addressCode (regVal s) := by
    simp [addressCode,Safe,Arith.result,Arith.update,Arith.dst,natEval,hb,hi,ho,hs,hmul,hadd,hsum]
  obtain ⟨u,hu,hv,hm,hbits⟩ := block_refines addressCode s hsafe
  have huaddr : regVal u 6=base+5*i+off := by
    rw [hv]
    simp [addressCode,calculate,Arith.result,Arith.update,Arith.dst,natEval,hb,hi,ho,hs,Nat.mul_comm]
  let t := (Instr.load 4 6).exec u
  have hrun : Runs code s t 9 := Runs.seq hu (Runs.prim (.load 4 6) u)
  have hres : t.get 4=s.mem (encode w (base+5*i+off)) := by
    simp [t,Instr.exec,get_of_regVal u 6 _ huaddr hw,hm]
  refine ⟨t,hrun,hres,hm,hbits,?_⟩
  intro r h4 h6
  apply run_frame hrun
  simp [code,addressCode,block,preserves,preservesInstr,Arith.instr,h4,h6]

theorem prefix_read_runs {w : ℕ} (s : State w) (base : ℕ) (rows : Array Row)
    (i : Fin rows.size) (off : Fin 5)
    (hr : PrefixAt s base rows) (hspace : base+5*rows.size≤2^w)
    (hb : regVal s 1=base) (hi : regVal s 5=i.val)
    (ho : regVal s 7=off.val) (hs : regVal s 8=5) :
    ∃ t, Runs code s t 9 ∧ t.get 4=encode w (field rows[i] off) ∧
      PrefixAt t base rows ∧ t.mem=s.mem ∧ t.bits=s.bits ∧
      (∀ r : Reg, r≠4 → r≠6 → t.get r=s.get r) := by
  have hix := i.isLt
  have hox := off.isLt
  obtain ⟨t,ht,hv,hm,hbits,hregs⟩ :=
    read_runs s base i.val off.val hb hi ho hs (by omega)
  refine ⟨t,ht,hv.trans (hr i off),?_,hm,hbits,hregs⟩
  intro j q
  rw [hm]
  exact hr j q

theorem prior_fail_lt {N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label)
    (i : ℕ) (hi : i < N) (hip : 0 < i) :
    failFor nodes (buildRows nodes i) i < i := by
  obtain ⟨hf,_,h⟩ := failFor_correct hT (buildRows nodes i) i hi
    (buildRows_correct hT i (by omega))
  exact hT.depth_order _ _ hf hi (h hip).2.2.1

#print axioms read_runs
#print axioms prefix_read_runs
#print axioms prior_fail_lt
end AssemblyP1.CleanRAMACRowRead
