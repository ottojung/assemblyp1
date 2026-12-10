import AssemblyP1.CleanRAMJunctionInit

/-! Set up the shifted incoming scan, followed by its final wrapping
pair. The last edge cursor is reused directly from the first scan. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMJunctionScanSetup
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame
open CleanRAMJunctionStep CleanRAMJunctionInit
variable {w : ℕ}

def shiftSetup : List Arith :=
  [.imm 6 1,.bin .add 20 24 6,.bin .sub 23 28 6,
   .imm 6 0,.bin .add 21 25 6,.imm 6 2,.bin .mul 22 27 6,.bin .add 22 26 22]
def wrapSetup : List Arith :=
  [.imm 6 0,.bin .add 20 24 6,.imm 23 1]

theorem shift_runs (s : State w) (np ep base K G : ℕ)
    (hr : Input s np ep base K G) (hg : 0<G)
    (hn : np+G<2^w) (hf : base+4*K<2^w) (hw : 2<2^w) :
    ∃ t,Runs (block (shiftSetup.map Arith.instr)) s t 17 ∧
      Ready t (np+1) ep (base+2*K) (G-1) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h0 : 0<2^w := by omega
  have h1 : 1<2^w := by omega
  have hnp : np+1<2^w := by omega
  have hep : ep<2^w := hr.edges ▸ (s.get 25).isLt
  have hG : G-1<2^w := by
    have := (s.get 28).isLt
    change regVal s 28<2^w at this
    rw [hr.height] at this
    omega
  have hK : K*2<2^w := by omega
  have hb : base+K*2<2^w := by omega
  have hs : Safe w shiftSetup (regVal s) := by
    simp [shiftSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.nodes,hr.edges,hr.table,hr.capacity,hr.height,h0,h1,hw,hnp,hep,hG,hK,hb]
  obtain ⟨t,ht,hreg,hm,hbits⟩ := block_refines shiftSetup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,hm,hbits⟩ <;> rw [hreg] <;>
    simp [shiftSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.nodes,hr.edges,hr.table,hr.capacity,hr.height]; omega

theorem wrap_runs (s : State w) (np ep base K G : ℕ)
    (hr : Input s np ep base K G)
    (hReady : Ready s (np+1+(G-1)) (ep+(G-1)) (base+2*K) 0)
    (hw : 1<2^w) :
    ∃ t,Runs (block (wrapSetup.map Arith.instr)) s t 7 ∧
      Ready t np (ep+(G-1)) (base+2*K) 1 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h0 : 0<2^w := by omega
  have hn : np<2^w := hr.nodes ▸ (s.get 24).isLt
  have hs : Safe w wrapSetup (regVal s) := by
    simp [wrapSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.nodes,hw,h0,hn]
  obtain ⟨t,ht,hreg,hm,hbits⟩ := block_refines wrapSetup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,hm,hbits⟩ <;> rw [hreg] <;>
    simp [wrapSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.nodes,hReady.edgesReg,hReady.baseReg]

theorem shift_preserves (r : Reg) (hr : 24≤r.val) :
    preserves r (block (shiftSetup.map Arith.instr)) := by
  have hn (k : Reg) (hk : k.val<24) : r≠k := by
    intro he; rw [he] at hr; omega
  simp [shiftSetup,block,preserves,preservesInstr,Arith.instr,
    hn 6 (by decide),hn 20 (by decide),hn 21 (by decide),hn 22 (by decide),hn 23 (by decide)]

theorem wrap_preserves (r : Reg) (hr : 24≤r.val) :
    preserves r (block (wrapSetup.map Arith.instr)) := by
  have hn (k : Reg) (hk : k.val<24) : r≠k := by
    intro he; rw [he] at hr; omega
  simp [wrapSetup,block,preserves,preservesInstr,Arith.instr,
    hn 6 (by decide),hn 20 (by decide),hn 23 (by decide)]

#print axioms shift_runs
#print axioms wrap_runs
end AssemblyP1.CleanRAMJunctionScanSetup
