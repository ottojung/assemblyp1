import AssemblyP1.CleanRAMNearMatch

/-! Copy the actual representative-ID list to the prepared evaluator's
fixed buffer. The list may be empty or contain repeated IDs. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearRepCopy
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMNearIndexLayout CleanRAMNearMatch
open CleanRAMNearPrepare CleanRAMNearRegion
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
variable {w : ℕ}

def setup : List Arith :=
  [.imm 6 0,.bin .add 0 30 6,.bin .add 2 20 6,
   .imm 6 55,.bin .mul 1 21 6,.imm 6 64,.bin .add 1 1 6,
   .bin .add 1 31 1,.imm 4 1]
def code : Code := .seq (block (setup.map Arith.instr)) CleanRAMCopy.code

theorem setup_runs (s : State w) (base L G ep rp K R : ℕ)
    (hr : Exit s base L G ep rp K R)
    (hL : 1≤L) (hf : workEnd base L<2^w) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 19 ∧
      CleanRAMCopy.Ready t rp (repIDBase base L) R ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hspace : base+166*L+96<2^w := by
    unfold workEnd streamBase indexLimit indexBase prepEnd repIDBase cellBase itemBase endAddr spillBase at hf
    omega
  have h0 : 0<2^w := by omega
  have h1 : 1<2^w := by omega
  have h55 : 55<2^w := by omega
  have h64 : 64<2^w := by omega
  have hR : R<2^w := hr.countReg ▸ (s.get 20).isLt
  have hrp : rp<2^w := hr.repReg ▸ (s.get 30).isLt
  have h55L : L*55<2^w := by omega
  have h55La : L*55+64<2^w := by omega
  have hdst : base+(L*55+64)<2^w := by omega
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.baseReg,hr.lengthReg,hr.repReg,hr.countReg,h0,h1,h55,h64,hR,hrp,h55L,h55La,hdst]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines setup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.baseReg,hr.lengthReg,hr.repReg,hr.countReg,repIDBase,cellBase,itemBase,endAddr,spillBase]; omega

theorem preserves_high (r : Reg) (hr : 7≤r.val) : preserves r code := by
  have hn (q : Reg) (hq : q.val<7) : r≠q := by intro he; rw [he] at hr; omega
  simp [code,CleanRAMNearRepCopy.setup,CleanRAMCopy.code,CleanRAMCopy.body,CleanRAMCopy.bodyInstrs,
    block,preserves,preservesInstr,Arith.instr,hn 0 (by decide),hn 1 (by decide),hn 2 (by decide),
    hn 3 (by decide),hn 4 (by decide),hn 6 (by decide)]

theorem copy_runs (s : State w) (base L G ep rp K : ℕ) (rs : List ℕ)
    (hr : Exit s base L G ep rp K rs.length) (hL : 1≤L) (hR : rs.length≤2*L)
    (hs : indexBase base L≤ rp) (he : rp+rs.length≤ indexLimit base L)
    (hf : workEnd base L<2^w) (hm : IDsAt s rp rs) :
    ∃ t,Runs code s t (12*rs.length+21) ∧ Exit t base L G ep rp K rs.length ∧
      IDsAt t (repIDBase base L) rs ∧
      (∀ x,Outside x (repIDBase base L) (2*L) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hspace : base+166*L+96<2^w := by
    unfold workEnd streamBase indexLimit indexBase prepEnd repIDBase cellBase itemBase endAddr spillBase at hf
    omega
  have hrange : repIDBase base L+2*L=indexBase base L := rfl
  have hidx : indexLimit base L<2^w := by unfold workEnd streamBase at hf; omega
  have hrepfit : repIDBase base L+rs.length<2^w := by unfold repIDBase cellBase itemBase endAddr spillBase; omega
  obtain ⟨u,hu,hur,hum,hub⟩ := setup_runs s base L G ep rp K rs.length hr hL hf
  obtain ⟨t,ht,_,htc,htf,htb⟩ :=
    CleanRAMCopy.loop_runs u rp (repIDBase base L) rs.length hur
      (by omega) hrepfit (Or.inr (by omega))
  have hrun : Runs code s t (1+19+(12*rs.length+1)) := Runs.seq hu ht
  have hreg (r : Reg) (hr : 7≤r.val) : regVal t r=regVal s r :=
    congrArg Fin.val (run_frame hrun (preserves_high r hr))
  refine ⟨t,?_,⟨(hreg 31 (by decide)).trans hr.baseReg,(hreg 21 (by decide)).trans hr.lengthReg,
    (hreg 28 (by decide)).trans hr.heightReg,(hreg 25 (by decide)).trans hr.classReg,
    (hreg 30 (by decide)).trans hr.repReg,(hreg 27 (by decide)).trans hr.liveReg,
    (hreg 20 (by decide)).trans hr.countReg⟩,?_,?_,htb.trans hub⟩
  · simpa [show ∀ x : ℕ,1+19+(12*x+1)=12*x+21 by omega] using hrun
  · intro i hi
    rw [htc i hi,hum]
    exact hm i hi
  · intro x hx
    rw [htf _ (by unfold Outside at *; omega),hum]

#print axioms copy_runs
end AssemblyP1.CleanRAMNearRepCopy
