import AssemblyP1.CleanRAMEulerWinner
import AssemblyP1.CleanRAMLargeControl

/-! Recover the graph addresses from the persistent winning descriptor
and compute the reconstruction workspace using charged arithmetic. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerHandoff
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMLargeControl CleanRAMLargeControlMem CleanRAMSpill
variable {w : ℕ}

def regs : List Reg := [20,14,28,23,17]
def setup : List Arith :=
  [.imm 6 7,.bin .mul 18 23 6,.bin .add 18 20 18,
   .imm 6 2,.bin .mul 16 28 6,.bin .add 16 14 16,
   .imm 6 1,.bin .add 16 16 6,
   .imm 6 3,.bin .mul 11 23 6,.bin .add 11 16 11,
   .bin .mul 21 27 6,.bin .add 21 11 21,.imm 6 1,.bin .add 21 21 6]
def code : Code := .seq (restoreCode 4 regs) (block (setup.map Arith.instr))

def rowBase (arc E : ℕ) := arc+7*E
def weightBase (p C : ℕ) := p+2*C+1
def vertexBase (p C E : ℕ) := weightBase p C+3*E
def outputBase (p C E h : ℕ) := vertexBase p C E+3*h+1

theorem handoff_runs (s : State w) (d n L K logs arc p C E h : ℕ)
    (hs : StaticAt s d n L K logs arc p C E)
    (h31 : regVal s 31=d) (h27 : regVal s 27=h)
    (hf : d+9<2^w) (hvals : ∀ v∈[arc,p,C,E,n/3],v<2^w)
    (hrow : rowBase arc E<2^w) (hout : outputBase p C E h+h<2^w)
    (hw : 7<2^w) :
    ∃ t,Runs code s t 73 ∧
      regVal t 18=rowBase arc E ∧ regVal t 16=weightBase p C ∧
      regVal t 11=vertexBase p C E ∧ regVal t 20=arc ∧
      regVal t 21=outputBase p C E h ∧ regVal t 27=h ∧ regVal t 31=d ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hum,hub,huf⟩ :=
    load_runs s d 4 regs [arc,p,C,E,n/3] h31 (by simpa [regs] using hf)
      (by decide) (by decide) rfl hvals hs.graph
  change [regVal u 20,regVal u 14,regVal u 28,regVal u 23,regVal u 17]=_ at hur
  simp only [List.cons.injEq,and_true] at hur
  obtain ⟨ha,hp,hC,hE,_⟩ := hur
  have hh := (huf 27 (by decide) (by decide)).trans h27
  have hd := (huf 31 (by decide) (by decide)).trans h31
  unfold rowBase at hrow
  unfold outputBase vertexBase weightBase at hout
  have hsafe : Safe w setup (regVal u) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,ha,hp,hC,hE,hh,hw,
      show 2<2^w by omega,show 1<2^w by omega,show 3<2^w by omega,
      show E*7<2^w by omega,show arc+E*7<2^w by omega,
      show C*2<2^w by omega,show p+C*2<2^w by omega,show p+C*2+1<2^w by omega,
      show E*3<2^w by omega,show p+C*2+1+E*3<2^w by omega,
      show h*3<2^w by omega,show p+C*2+1+E*3+h*3<2^w by omega,
      show p+C*2+1+E*3+h*3+1<2^w by omega]
  obtain ⟨t,ht,htr,htm,htb⟩ := block_refines setup u hsafe
  refine ⟨t,Runs.seq hu ht,?_,?_,?_,?_,?_,?_,?_,htm.trans hum,htb.trans hub⟩ <;>
    rw [htr] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,ha,hp,hC,hE,hh,hd,
      rowBase,weightBase,vertexBase,outputBase,Nat.mul_comm]

#print axioms handoff_runs
end AssemblyP1.CleanRAMEulerHandoff
