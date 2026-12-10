import AssemblyP1.CleanRAMNearItemFinish

/-! Initialize a fixed candidate call from the real placement controller.
The header's first eighteen words save the controller and winner;
the remaining shared fields are read-only. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearCandidateInit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMSpill CleanRAMPlacement
open CleanRAMNearIndexLayout CleanRAMNearPrepare CleanRAMNearRegion
open CleanRAMCopy (Outside)
variable {w : ℕ}

def header (base : ℕ) := base-32
def controllers : List Reg := [10,11,12,13,14,15,16,17,18,19,20,21,22,23]
def savedRegs : List Reg := controllers++[24,25,26,27]
def headerSetup : List Arith := [.imm 6 32,.bin .sub 31 11 6]
def indexSetup : List Arith :=
  [.imm 6 0,.bin .add 20 11 6,.bin .add 31 11 6,.bin .add 22 14 6,.bin .add 23 13 6,
   .imm 6 57,.bin .mul 21 23 6,.imm 6 64,.bin .add 21 21 6,.bin .add 21 31 21]
def code : Code := .seq (block (headerSetup.map Arith.instr))
  (.seq (saveCode 0 savedRegs) (block (indexSetup.map Arith.instr)))

def Saved (s t : State w) (base : ℕ) : Prop :=
  ∀ i : Fin savedRegs.length,t.mem (encode w (header base+i.val))=s.get (savedRegs.get i)

theorem header_setup_runs (s : State w) (base : ℕ) (h11 : regVal s 11=base) (hb : 32≤base) :
    ∃ t,Runs (block (headerSetup.map Arith.instr)) s t 5 ∧
      regVal t 31=header base ∧ t.mem=s.mem ∧ t.bits=s.bits ∧
      (∀ r : Reg,r≠6 → r≠31 → t.get r=s.get r) := by
  have hf : base<2^w := h11 ▸ (s.get 11).isLt
  have h32 : 32<2^w := by omega
  have hsub : base-32<2^w := by omega
  have hs : Safe w headerSetup (regVal s) := by simp [headerSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h11,h32,hsub]
  obtain ⟨t,ht,hv,hm,hbits⟩ := block_refines headerSetup s hs
  refine ⟨t,ht,?_,hm,hbits,?_⟩
  · rw [hv]
    simp [headerSetup,header,calculate,Arith.result,Arith.update,Arith.dst,natEval,h11]
  · intro r h6 h31
    exact run_frame ht (by simp [headerSetup,block,preserves,preservesInstr,Arith.instr,h6,h31])

theorem index_setup_runs (s : State w) (base L G : ℕ)
    (h11 : regVal s 11=base) (h13 : regVal s 13=L) (h14 : regVal s 14=G)
    (hL : 1≤L) (hf : workEnd base L<2^w) :
    ∃ t,Runs (block (indexSetup.map Arith.instr)) s t 21 ∧
      regVal t 20=base ∧ regVal t 21=indexBase base L ∧ regVal t 22=G ∧
      regVal t 23=L ∧ regVal t 31=base ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hspace : base+166*L+96<2^w := by
    unfold workEnd streamBase indexLimit indexBase prepEnd repIDBase cellBase itemBase endAddr spillBase at hf
    omega
  have h0 : 0<2^w := by omega
  have h57 : 57<2^w := by omega
  have h64 : 64<2^w := by omega
  have hbase : base<2^w := by omega
  have hLf : L<2^w := by omega
  have hG : G<2^w := h14 ▸ (s.get 14).isLt
  have hmul : L*57<2^w := by omega
  have hadd : L*57+64<2^w := by omega
  have hidx : base+(L*57+64)<2^w := by omega
  have hs : Safe w indexSetup (regVal s) := by
    simp [indexSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h11,h13,h14,
      h0,h57,h64,hbase,hLf,hG,hmul,hadd,hidx]
  obtain ⟨t,ht,hv,hm,hbits⟩ := block_refines indexSetup s hs
  refine ⟨t,ht,?_,?_,?_,?_,?_,hm,hbits⟩ <;> rw [hv] <;>
    simp [indexSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h11,h13,h14,
      indexBase,prepEnd,repIDBase,cellBase,itemBase,endAddr,spillBase]; omega

theorem init_runs (s : State w) (base L G : ℕ)
    (h11 : regVal s 11=base) (h13 : regVal s 13=L) (h14 : regVal s 14=G)
    (hb : 32≤base) (hL : 1≤L) (hf : workEnd base L<2^w) :
    ∃ t,Runs code s t 173 ∧ Saved s t base ∧
      regVal t 20=base ∧ regVal t 21=indexBase base L ∧ regVal t 22=G ∧
      regVal t 23=L ∧ regVal t 31=base ∧
      (∀ x,Outside x (header base) 18 → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hbase : base<2^w := h11 ▸ (s.get 11).isLt
  obtain ⟨u,hu,hu31,hum,hub,hur⟩ := header_setup_runs s base h11 hb
  obtain ⟨v,hv,hvc,hvf,hvb,hvr⟩ := save_runs u (header base) 0 savedRegs hu31
    (by simp [savedRegs,controllers,header]; omega) (by decide)
  have hreg (r : Reg) (h6 : r≠6) (h30 : r≠30) (h31 : r≠31) :
      regVal v r=regVal s r :=
    congrArg Fin.val ((hvr r h30).trans (hur r h6 h31))
  obtain ⟨t,ht,ht20,ht21,ht22,ht23,ht31,htm,htb⟩ :=
    index_setup_runs v base L G ((hreg 11 (by decide) (by decide) (by decide)).trans h11)
      ((hreg 13 (by decide) (by decide) (by decide)).trans h13)
      ((hreg 14 (by decide) (by decide) (by decide)).trans h14) hL hf
  have hrun : Runs code s t 173 := Runs.seq hu (Runs.seq hv ht)
  refine ⟨t,hrun,?_,ht20,ht21,ht22,ht23,ht31,?_,htb.trans (hvb.trans hub)⟩
  · intro i
    rw [htm]
    have he := hvc i
    simp only [Nat.add_zero] at he
    rw [he,hur]
    · have hh := List.get_mem savedRegs i
      intro he
      rw [he] at hh
      exact (by decide : (6 : Reg)∉savedRegs) hh
    · have hh := List.get_mem savedRegs i
      intro he
      rw [he] at hh
      exact (by decide : (31 : Reg)∉savedRegs) hh
  · intro x hx
    rw [htm,hvf _ (by simpa [savedRegs,controllers,Outside] using hx),hum]

#print axioms init_runs
end AssemblyP1.CleanRAMNearCandidateInit
