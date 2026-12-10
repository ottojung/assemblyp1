import AssemblyP1.CleanRAMLargeVectorBody

/-! Allocate the three per-height buffers by actual pointer arithmetic.
The capacity comes from the graph payload builder; no buffer size
or pointer is chosen using the unknown genome length. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeVectorInit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMLargeCursor
variable {w : ℕ}

def edgeBase (p cap : ℕ) := p+2*cap+1
def holdBase (p cap E : ℕ) := edgeBase p cap+3*E
def repBase (p cap E : ℕ) := holdBase p cap E+2*E
def endAddr (p cap E : ℕ) := repBase p cap E+2*E+1

def initial (p cap E : ℕ) : Cursor :=
  ⟨edgeBase p cap,holdBase p cap E,repBase p cap E,0,E,0,0,true⟩

def setup : List Arith :=
  [.imm 5 2,.bin .mul 15 27 5,.bin .add 15 14 15,.imm 5 1,.bin .add 15 15 5,
   .imm 5 3,.bin .mul 19 28 5,.bin .add 19 15 19,
   .imm 5 2,.bin .mul 20 28 5,.bin .add 20 19 20,
   .imm 21 0,.imm 22 1,.imm 23 0,.imm 25 0,.imm 5 0,.bin .add 26 28 5]
def code : Code := block (setup.map Arith.instr)

theorem init_runs (s : State w) (arc p cap E m h : ℕ)
    (h16 : regVal s 16=arc) (h14 : regVal s 14=p) (h27 : regVal s 27=cap)
    (h28 : regVal s 28=E) (h17 : regVal s 17=m) (h18 : regVal s 18=h)
    (hw : 3<2^w) (hf : endAddr p cap E<2^w) :
    ∃ t,Runs code s t 35 ∧ Ready t arc p m h (initial p cap E) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hfit : p+2*cap+1+7*E+1<2^w := by
    unfold endAddr repBase holdBase edgeBase at hf
    omega
  have hsafe : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h14,h27,h28,
      hw,show 2<2^w by omega,show 1<2^w by omega,show 0<2^w by omega,
      show cap*2<2^w by omega,show p+cap*2<2^w by omega,
      show p+cap*2+1<2^w by omega,show E*3<2^w by omega,
      show p+cap*2+1+E*3<2^w by omega,show E*2<2^w by omega,
      show p+cap*2+1+E*3+E*2<2^w by omega,show E<2^w by omega]
  obtain ⟨t,ht,htr,htm,htb⟩ := block_refines setup s hsafe
  refine ⟨t,ht,?_,htm,htb⟩
  constructor <;> rw [htr] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h16,h14,h27,h28,h17,h18,
      initial,edgeBase,holdBase,repBase,Nat.mul_comm,CleanRAMReachMarks.boolWord]

local instance (r : Reg) (c : Code) : Decidable (preserves r c) :=
  CleanRAMGraphLengthFrame.codeDec r c

theorem init_preserves (r : Reg) (h : r∈[(14 : Reg),16,17,18,24,27,28,29]) :
    preserves r code := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

#print axioms init_runs
end AssemblyP1.CleanRAMLargeVectorInit
