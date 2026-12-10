import AssemblyP1.CleanRAMNearMatchSetup

/-! Execute the actual AC stream using the retained circular text.
The index data and shared matcher rows survive the scan. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearMatch
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMNearIndexLayout CleanRAMNearMatchSetup
open CleanRAMStreamRows
open CleanRAMStreamStep5 (cntR ptrR outR stR oneR rowBaseR)
open CleanRAMLocalItemsSource
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
open CleanCircularMatcher CleanDictionaryMatcher ResearchQuestions
variable {w : ℕ}

def code : Code := .seq (block (setup.map Arith.instr)) CleanRAMStreamStep5.code

def Kept (r : Reg) : Prop :=
  r=21 ∨ r=25 ∨ r=27 ∨ r=28 ∨ r=30 ∨ r=31

theorem setup_preserves (r : Reg) (hr : Kept r) : preserves r (block (setup.map Arith.instr)) := by
  rcases hr with h|h|h|h|h|h <;> subst r <;> simp [CleanRAMNearMatchSetup.setup,block,preserves,preservesInstr,Arith.instr]

theorem stream_preserves (r : Reg) (hr : 20≤r.val) : preserves r CleanRAMStreamStep5.code := by
  have hn (q : Reg) (hq : q.val<20) : r≠q := by intro he; rw [he] at hr; omega
  simp [CleanRAMStreamStep5.code,CleanRAMStreamStep5.body,CleanRAMStreamStep5.stepInstrs,
    CleanRAMStreamStep5.letR,CleanRAMStreamStep5.tmpR,CleanRAMStreamStep5.addrR,CleanRAMStreamStep5.nxtR,
    cntR,ptrR,outR,stR,oneR,rowBaseR,block,preserves,preservesInstr,
    hn 10 (by decide),hn 11 (by decide),hn 12 (by decide),hn 13 (by decide),hn 14 (by decide),
    hn 15 (by decide),hn 16 (by decide),hn 17 (by decide)]

structure Exit (s : State w) (base L G ep rp K R : ℕ) : Prop where
  baseReg : regVal s 31=base
  lengthReg : regVal s 21=L
  heightReg : regVal s 28=G
  classReg : regVal s 25=ep
  repReg : regVal s 30=rp
  liveReg : regVal s 27=K
  countReg : regVal s 20=R

theorem match_runs (s : State w) (D : DNAGenome) (L base row ep rp K R : ℕ) (m : Matcher)
    (hL : 1≤L) (_hG : L≤D.len) (hh : D.len≤2*L)
    (hr : Input s base L D.len row ep rp K R)
    (hrows : RowsLay s.mem row m.rows.size m.rows)
    (hrow : row+5*m.rows.size≤base)
    (hf : workEnd base L<2^w)
    (htext : ∀ j,j<(circularText D L).length →
      s.mem (encode w (indexBase base L+j))=encode w ((circularText D L)[j]!.val)) :
    ∃ t k,Runs code s t k ∧ k≤78*L+39 ∧
      Exit t base L D.len ep rp K R ∧
      IDsAt t (streamBase base L+(L-1)) (stateList m D L) ∧
      (∀ x,Outside x (streamBase base L) (3*L) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have haddr := addresses base L
  have hspace : streamBase base L+3*L<2^w := by rwa [haddr.2.2.2]
  have hbase : base ≤ streamBase base L := by omega
  obtain ⟨u,hu,hur,hum,hub⟩ := setup_runs s base L D.len row ep rp K R hr hL hh hf
  obtain ⟨t,ht,htids,htf,htb⟩ := CleanRAMCircularStream.circular_stream_runs u m D L row
    (indexBase base L) (streamBase base L) (by omega) hur.leftReg hur.textReg
    hur.outputReg hur.stateReg hur.oneReg hur.rowReg (hum.symm ▸ hrows)
    (by intro j hj; rw [hum]; exact htext j hj)
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
  have hreg (r : Reg) (hr : 20≤r.val) : regVal t r=regVal u r :=
    congrArg Fin.val (run_frame ht (stream_preserves r hr))
  refine ⟨t,1+37+(26*(D.len+L-1)+1),Runs.seq hu ht,by omega,
    ⟨(hreg 31 (by decide)).trans hur.baseReg,(hreg 21 (by decide)).trans hur.lengthReg,
      (hreg 28 (by decide)).trans hur.heightReg,(hreg 25 (by decide)).trans hur.classReg,
      (hreg 30 (by decide)).trans hur.repReg,(hreg 27 (by decide)).trans hur.liveReg,
      (hreg 20 (by decide)).trans hur.countReg⟩,htids,?_,htb.trans hub⟩
  intro x hx
  rw [htf _ (by unfold Outside at *; omega),hum]

#print axioms match_runs
end AssemblyP1.CleanRAMNearMatch
