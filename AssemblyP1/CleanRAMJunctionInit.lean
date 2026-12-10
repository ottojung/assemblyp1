import AssemblyP1.CleanRAMJunctionInputs
import AssemblyP1.CleanRAMNumeric

/-! Zero the two summary tables from arbitrary scratch memory. The
caller gives their common base, and the program calculates 4*K words. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMJunctionInit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanRAMJunctionSummary CleanRAMJunctionMem CleanRAMJunctionStep
open CleanRAMCopy (Outside)
variable {w : ℕ}

structure Input (s : State w) (np ep base K G : ℕ) : Prop where
  nodes : regVal s 24=np
  edges : regVal s 25=ep
  table : regVal s 26=base
  capacity : regVal s 27=K
  height : regVal s 28=G

def setup : List Arith :=
  [.imm 6 0,.bin .add 1 26 6,.bin .add 20 24 6,.bin .add 21 25 6,
   .bin .add 22 26 6,.bin .add 23 28 6,.imm 6 4,.bin .mul 2 27 6]
def code : Code := .seq (block (setup.map Arith.instr)) CleanRAMOutput.fillCode

theorem input_frame (s t : State w) (np ep base K G : ℕ)
    (hr : Input s np ep base K G) (hf : ∀ r : Reg,24≤r.val → regVal t r=regVal s r) :
    Input t np ep base K G :=
  ⟨(hf 24 (by decide)).trans hr.nodes,(hf 25 (by decide)).trans hr.edges,
    (hf 26 (by decide)).trans hr.table,(hf 27 (by decide)).trans hr.capacity,
    (hf 28 (by decide)).trans hr.height⟩

theorem setup_runs (s : State w) (np ep base K G : ℕ)
    (hr : Input s np ep base K G) (hw : 4<2^w) (hf : base+4*K<2^w) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 17 ∧ Ready t np ep base G ∧
      regVal t 1=base ∧ regVal t 2=4*K ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h0 : 0<2^w := by omega
  have hnp : np<2^w := hr.nodes ▸ (s.get 24).isLt
  have hep : ep<2^w := hr.edges ▸ (s.get 25).isLt
  have hb : base<2^w := by omega
  have hG : G<2^w := hr.height ▸ (s.get 28).isLt
  have hk : K*4<2^w := by omega
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.nodes,hr.edges,hr.table,hr.capacity,hr.height,h0,hnp,hep,hb,hG,hw,hk]
  obtain ⟨t,ht,hreg,hm,hbits⟩ := block_refines setup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,?_,?_,hm,hbits⟩ <;> rw [hreg] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.nodes,hr.edges,hr.table,hr.capacity,hr.height]; omega

theorem setup_preserves (r : Reg) (hr : 24≤r.val) :
    preserves r (block (setup.map Arith.instr)) := by
  have hn (k : Reg) (hk : k.val<24) : r≠k := by
    intro he; rw [he] at hr; omega
  simp [setup,block,preserves,preservesInstr,Arith.instr,
    hn 1 (by decide),hn 2 (by decide),hn 6 (by decide),
    hn 20 (by decide),hn 21 (by decide),hn 22 (by decide),hn 23 (by decide)]

theorem init_runs (s : State w) (np ep base K G : ℕ)
    (hr : Input s np ep base K G) (hw : 4<2^w) (hf : base+4*K<2^w) :
    ∃ t,Runs code s t (32*K+25) ∧ Input t np ep base K G ∧ Ready t np ep base G ∧
      TableAt t base K [] ∧ TableAt t (base+2*K) K [] ∧
      (∀ x,Outside x base (4*K) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hu1,hu2,hum,hub⟩ := setup_runs s np ep base K G hr hw hf
  let z := execBlock CleanRAMOutput.fillInit u
  obtain ⟨t,ht,hzero,htf,htb⟩ := CleanRAMOutput.fill_loop_runs z base (4*K)
    (CleanRAMOutput.fill_init u base _ (by omega) hu1 hu2) hf
  have hfill : Runs CleanRAMOutput.fillCode u t (32*K+7) := by
    have h := Runs.seq (block_runs CleanRAMOutput.fillInit u) ht
    have he : 1+5+(8*(4*K)+1)=32*K+7 := by omega
    rw [←he]
    exact h
  have hreg (r : Reg) (hr : 20≤r.val) : regVal t r=regVal u r := by
    have hn (k : Reg) (hk : k.val<20) : r≠k := by intro he; rw [he] at hr; omega
    exact congrArg Fin.val (run_frame hfill (CleanSuffixRAMInit.fill_preserves r
      (hn 1 (by decide)) (hn 2 (by decide)) (hn 3 (by decide)) (hn 4 (by decide))))
  have hInput := input_frame s t np ep base K G hr (fun r h=>
    (hreg r (by omega)).trans (congrArg Fin.val (run_frame hu (setup_preserves r h))))
  have hrun : Runs code s t (32*K+25) := by
    have he : 1+17+(32*K+7)=32*K+25 := by omega
    rw [←he]
    exact Runs.seq hu hfill
  refine ⟨t,hrun,hInput,⟨(hreg 20 (by decide)).trans hur.nodesReg,
    (hreg 21 (by decide)).trans hur.edgesReg,(hreg 22 (by decide)).trans hur.baseReg,
    (hreg 23 (by decide)).trans hur.count⟩,zero_at t base K (fun i hi=>hzero i (by omega)),?_,?_,
    htb.trans hub⟩
  · apply zero_at
    intro i hi
    rw [show base+2*K+i=base+(2*K+i) by omega]
    exact hzero _ (by omega)
  · intro x hx
    exact (htf x hx).trans (congrFun hum x)

#print axioms init_runs
end AssemblyP1.CleanRAMJunctionInit
