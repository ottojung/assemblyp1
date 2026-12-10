import AssemblyP1.CleanRAMRepresentativePairs
import AssemblyP1.CleanRAMNearTail

/-! Controller register layout for the near-candidate preparation and
score tail. The controller retains input dimensions, candidate size,
array bases and the winner's four registers while executing the fixed
histogram and pair-export subroutines. All register setup is charged
as arithmetic RAM instructions, not assumed as a state transformation. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearPrepareSetup
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMNearRegion

-- 7 L, 8 h, 9 item base, 19 K, 20 R, 21 rep IDs, 22 histogram base,
-- 28 candidate base, 29 log base, 30 n, 31 spill base.
-- 23 is anchor; 24..27 are winner descriptor, preserved through prep.
structure Config where
  L : ℕ
  h : ℕ
  items : ℕ
  K : ℕ
  R : ℕ
  repIDs : ℕ
  cells : ℕ
  base : ℕ
  logs : ℕ
  n : ℕ
  spill : ℕ

def controlRegs : List Reg := [7,8,9,19,20,21,22,23,24,25,26,27,28,29,30,31]

structure ConfigAt {w : ℕ} (s : State w) (c : Config) : Prop where
  L : regVal s 7=c.L
  h : regVal s 8=c.h
  items : regVal s 9=c.items
  K : regVal s 19=c.K
  R : regVal s 20=c.R
  repIDs : regVal s 21=c.repIDs
  cells : regVal s 22=c.cells
  base : regVal s 28=c.base
  logs : regVal s 29=c.logs
  n : regVal s 30=c.n
  spill : regVal s 31=c.spill

theorem config_frame {w : ℕ} (s t : State w) (c : Config) (h : ConfigAt s c)
    (hf : ∀ r∈controlRegs,t.get r=s.get r) : ConfigAt t c := by
  have he (r : Reg) (hm : r∈controlRegs) : regVal t r=regVal s r :=
    congrArg Fin.val (hf r hm)
  exact ⟨(he 7 (by decide)).trans h.L,(he 8 (by decide)).trans h.h,
    (he 9 (by decide)).trans h.items,(he 19 (by decide)).trans h.K,
    (he 20 (by decide)).trans h.R,(he 21 (by decide)).trans h.repIDs,
    (he 22 (by decide)).trans h.cells,(he 28 (by decide)).trans h.base,
    (he 29 (by decide)).trans h.logs,(he 30 (by decide)).trans h.n,
    (he 31 (by decide)).trans h.spill⟩

theorem config_fits {w : ℕ} (s : State w) (c : Config) (h : ConfigAt s c) :
    c.L<2^w ∧ c.h<2^w ∧ c.items<2^w ∧ c.K<2^w ∧ c.R<2^w ∧
      c.repIDs<2^w ∧ c.cells<2^w ∧ c.base<2^w ∧ c.logs<2^w ∧
      c.n<2^w ∧ c.spill<2^w := by
  exact ⟨h.L ▸ (s.get 7).isLt,h.h ▸ (s.get 8).isLt,h.items ▸ (s.get 9).isLt,
    h.K ▸ (s.get 19).isLt,h.R ▸ (s.get 20).isLt,h.repIDs ▸ (s.get 21).isLt,
    h.cells ▸ (s.get 22).isLt,h.base ▸ (s.get 28).isLt,h.logs ▸ (s.get 29).isLt,
    h.n ▸ (s.get 30).isLt,h.spill ▸ (s.get 31).isLt⟩

def histSetup : List Arith :=
  [.imm 6 0,.bin .add 10 9 6,.bin .add 11 22 6,.bin .add 12 8 6,
   .imm 13 1,.imm 14 5,.bin .add 18 19 6]
def pairSetup : List Arith :=
  [.imm 6 0,.bin .add 10 22 6,.imm 0 8,.bin .mul 11 7 0,.bin .add 11 28 11,
   .bin .add 12 19 6,.imm 13 1,.imm 14 2,.imm 15 5,.imm 16 4]
def repSetup : List Arith :=
  [.imm 6 0,.bin .add 10 21 6,.imm 0 4,.bin .mul 11 7 0,.bin .add 11 28 11,
   .bin .add 12 20 6,.imm 13 1,.imm 14 2,.imm 15 5,.imm 16 4,
   .bin .add 17 22 6,.imm 18 3]
def tailSetup : List Arith :=
  [.imm 6 0,.bin .add 0 19 6,
   .imm 1 8,.bin .mul 1 7 1,.bin .add 1 28 1,.bin .add 2 29 6,
   .imm 3 3,.bin .div 21 30 3,.imm 3 2,.bin .mul 11 21 3,.bin .sub 11 30 11,
   .bin .add 12 8 6,.bin .add 17 28 6,.bin .mul 18 7 3,.bin .add 18 28 18,
   .imm 3 4,.bin .mul 22 7 3,.bin .add 22 28 22]

def histCode : Code := .seq (block (histSetup.map Arith.instr)) CleanRAMLocalHistogram.aggregateCode
def pairCode : Code := .seq (block (pairSetup.map Arith.instr)) CleanRAMLocalPairs.code
def repCode : Code := .seq (block (repSetup.map Arith.instr)) CleanRAMRepresentativePairs.code
def prepareCode : Code := .seq histCode (.seq pairCode repCode)
def evaluateCode : Code := .seq prepareCode
  (.seq (block (tailSetup.map Arith.instr)) CleanRAMNearEntry.tailCode)

theorem hist_setup_runs {w : ℕ} (s : State w) (c : Config)
    (h : ConfigAt s c) (hw : 8<2^w) :
    ∃ t,Runs (block (histSetup.map Arith.instr)) s t 15 ∧
      CleanRAMLocalHistogram.Ready t c.items c.cells c.h ∧ regVal t 18=c.K ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨hL,hh,hi,hK,hR,hrep,hc,hb,hl,hn,hsp⟩ := config_fits s c h
  have h0 : 0<2^w := by omega
  have h1 : 1<2^w := by omega
  have h5 : 5<2^w := by omega
  have hs : Safe w histSetup (regVal s) := by
    simp [histSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      h.items,h.cells,h.h,h.K,h0,h1,h5,hi,hc,hh,hK]
  obtain ⟨t,ht,hr,hm,hbits⟩ := block_refines histSetup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_⟩,?_,hm,hbits⟩ <;> rw [hr] <;>
    simp [histSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      h.items,h.cells,h.h,h.K]

theorem pair_setup_runs {w : ℕ} (s : State w) (c : Config)
    (h : ConfigAt s c) (hw : 8<2^w) (hf : pairsBase c.base c.L<2^w) :
    ∃ t,Runs (block (pairSetup.map Arith.instr)) s t 21 ∧
      CleanRAMLocalPairs.Ready t c.cells (pairsBase c.base c.L) c.K ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨hL,hh,hi,hK,hR,hrep,hc,hb,hl,hn,hsp⟩ := config_fits s c h
  have h0 : 0<2^w := by omega
  have h1 : 1<2^w := by omega
  have h2 : 2<2^w := by omega
  have h4 : 4<2^w := by omega
  have h5 : 5<2^w := by omega
  have hf' : c.base+c.L*8<2^w := by unfold pairsBase at hf; omega
  have hprod : c.L*8<2^w := by omega
  have hs : Safe w pairSetup (regVal s) := by
    simp [pairSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      h.cells,h.L,h.base,h.K,h0,h1,h2,h4,h5,hw,hf',hprod,hc,hK]
  obtain ⟨t,ht,hr,hm,hbits⟩ := block_refines pairSetup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_⟩,hm,hbits⟩ <;> rw [hr] <;>
    simp [pairSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      h.cells,h.L,h.base,h.K,pairsBase,Nat.mul_comm]

theorem rep_setup_runs {w : ℕ} (s : State w) (c : Config)
    (h : ConfigAt s c) (hw : 8<2^w) (hf : repsBase c.base c.L<2^w) :
    ∃ t,Runs (block (repSetup.map Arith.instr)) s t 25 ∧
      CleanRAMRepresentativePairs.Ready t c.repIDs (repsBase c.base c.L) c.R c.cells ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨hL,hh,hi,hK,hR,hrep,hc,hb,hl,hn,hsp⟩ := config_fits s c h
  have h0 : 0<2^w := by omega
  have h1 : 1<2^w := by omega
  have h2 : 2<2^w := by omega
  have h3 : 3<2^w := by omega
  have h4 : 4<2^w := by omega
  have h5 : 5<2^w := by omega
  have hf' : c.base+c.L*4<2^w := by unfold repsBase at hf; omega
  have hprod : c.L*4<2^w := by omega
  have hs : Safe w repSetup (regVal s) := by
    simp [repSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      h.repIDs,h.cells,h.L,h.base,h.R,h0,h1,h2,h3,h4,h5,hf',hprod,hrep,hR,hc]
  obtain ⟨t,ht,hr,hm,hbits⟩ := block_refines repSetup s hs
  refine ⟨t,ht,⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,hm,hbits⟩ <;> rw [hr] <;>
    simp [repSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      h.repIDs,h.cells,h.L,h.base,h.R,repsBase,Nat.mul_comm]

structure TailAt {w : ℕ} (s : State w) (c : Config) : Prop where
  K : regVal s 0=c.K
  pairs : regVal s 1=pairsBase c.base c.L
  logs : regVal s 2=c.logs
  holdout : regVal s 11=c.n-2*(c.n/3)
  height : regVal s 12=c.h
  base : regVal s 17=c.base
  winner : regVal s 18=winnerBase c.base c.L
  R : regVal s 20=c.R
  training : regVal s 21=c.n/3
  reps : regVal s 22=repsBase c.base c.L
  spill : regVal s 31=c.spill

theorem tail_setup_runs {w : ℕ} (s : State w) (c : Config)
    (h : ConfigAt s c) (hw : 8<2^w) (hf : pairsBase c.base c.L<2^w) :
    ∃ t,Runs (block (tailSetup.map Arith.instr)) s t 37 ∧
      TailAt t c ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨hL,hh,hi,hK,hR,hrep,hc,hb,hl,hn,hsp⟩ := config_fits s c h
  have h0 : 0<2^w := by omega
  have h2 : 2<2^w := by omega
  have h3 : 3<2^w := by omega
  have h4 : 4<2^w := by omega
  have hf' : c.base+c.L*8<2^w := by unfold pairsBase at hf; omega
  have hf2 : c.base+c.L*2<2^w := by omega
  have hf4 : c.base+c.L*4<2^w := by omega
  have hp8 : c.L*8<2^w := by omega
  have hp2 : c.L*2<2^w := by omega
  have hp4 : c.L*4<2^w := by omega
  have hdiv : c.n/3<2^w := by omega
  have hmul : c.n/3*2<2^w := by omega
  have hsub : c.n-c.n/3*2<2^w := by omega
  have hs : Safe w tailSetup (regVal s) := by
    simp [tailSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      h.K,h.L,h.base,h.logs,h.n,h.h,h0,h2,h3,h4,hw,hf',hf2,hf4,hp8,hp2,hp4,
      hdiv,hmul,hsub,hK,hl,hh,hb]
  obtain ⟨t,ht,hr,hm,hbits⟩ := block_refines tailSetup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,hm,hbits⟩ <;> rw [hr] <;>
    simp [tailSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      h.K,h.L,h.base,h.logs,h.n,h.h,h.R,h.spill,pairsBase,repsBase,winnerBase,Nat.mul_comm]

/-- The controller's persistent registers, including the already-computed
anchor and the winner descriptor, are not written by the preparation
code. This is checked syntactically against the actual code. -/
theorem hist_preserves (r : Reg) (hr : r∈controlRegs) : preserves r histCode := by
  simp only [controlRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [histCode,histSetup,CleanRAMLocalHistogram.aggregateCode,CleanRAMLocalHistogram.initCode,
      CleanRAMLocalHistogram.initSetup,CleanRAMLocalHistogram.code,CleanRAMLocalHistogram.body,
      CleanRAMLocalHistogram.headInstrs,CleanRAMLocalHistogram.advanceInstrs,
      CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,CleanRAMOutput.fillLoop,
      CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,CleanRAMCopy.code,CleanRAMCopy.body,
      CleanRAMCopy.bodyInstrs,block,preserves,preservesInstr,Arith.instr]

theorem pair_preserves (r : Reg) (hr : r∈controlRegs) : preserves r pairCode := by
  simp only [controlRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [pairCode,pairSetup,CleanRAMLocalPairs.code,CleanRAMLocalPairs.body,
      CleanRAMLocalPairs.readInstrs,CleanRAMLocalPairs.guardCode,CleanRAMLocalPairs.writeInstrs,
      CleanRAMLocalPairs.advance,block,preserves,preservesInstr,Arith.instr]

theorem rep_preserves (r : Reg) (hr : r∈controlRegs) : preserves r repCode := by
  simp only [controlRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [repCode,repSetup,CleanRAMRepresentativePairs.code,CleanRAMRepresentativePairs.body,
      CleanRAMRepresentativePairs.readInstrs,CleanRAMLocalPairs.writeInstrs,
      CleanRAMRepresentativePairs.advance,block,preserves,preservesInstr,Arith.instr]

theorem prepare_preserves (r : Reg) (hr : r∈controlRegs) : preserves r prepareCode :=
  ⟨hist_preserves r hr,pair_preserves r hr,rep_preserves r hr⟩

theorem tail_preserves (r : Reg) (hr : r=23 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=27) :
    preserves r (block (tailSetup.map Arith.instr)) := by
  rcases hr with rfl|rfl|rfl|rfl|rfl <;>
    simp [tailSetup,block,preserves,preservesInstr,Arith.instr]

#print axioms prepare_preserves
#print axioms tail_preserves
#print axioms hist_setup_runs
#print axioms pair_setup_runs
#print axioms rep_setup_runs
#print axioms tail_setup_runs
end AssemblyP1.CleanRAMNearPrepareSetup
