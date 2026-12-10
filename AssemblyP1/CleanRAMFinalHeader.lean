import AssemblyP1.CleanRAMMainNear
import AssemblyP1.CleanRAMReturn
import AssemblyP1.CleanRAMFinalChoice

/-! Restore the actual descriptor and dispatch the near/fallback output.
All metadata loads use the fixed low-memory header. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMFinalHeader
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMLargeControlMem CleanRAMLargeControl CleanRAMLowHeader CleanRAMOuterHeader
open CleanRAMOuterLayout CleanRAMNearCandidateInit CleanRAMNearRegion CleanRAMNearFramed
open CleanRAMNearWinner CleanRAMSelection CleanRAMReturn CleanRAMFinalChoice
open ResearchQuestions
variable {n L : ℕ}

theorem header_frozen (s t : State (width n L)) (confidence : ℕ)
    (hh : Header s n L confidence) (hf : Frozen s t (nearBase n L))
    (hL : 2≤L) (hn : 64*L≤n) : Header t n L confidence := by
  have hfit := limit_fit n L hL hn
  have hhead : header (nearBase n L)<2^width n L := by unfold limit at hfit; unfold header; omega
  have hmin : 32≤header (nearBase n L) := by unfold header nearBase; omega
  exact ⟨values_before s t 0 1 _ _ hh.dims (by simp; omega) hhead hf.1,
    values_before s t 0 10 _ _ hh.layout (by simp; omega) hhead hf.1⟩

def restore : Code := .seq (load 10 [10]) (.prim (.mov 31 10))

theorem restore_runs (s : State (width n L)) (confidence : ℕ) (hh : Header s n L confidence)
    (hL : 2≤L) (hn : 64*L≤n) (near : Option (DNAGenome×ℤ))
    (hw : WinnerAt s (winnerBase (nearBase n L) L) near) :
    ∃ t,Runs restore s t 13 ∧ regVal t 31=descriptor n L ∧
      WinnerAt t (winnerBase (nearBase n L) L) near ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hf := limit_fit n L hL hn
  unfold limit nearBase at hf
  have hd : descriptor n L<2^width n L := by unfold descriptor; omega
  have hval : ValuesAt s 0 10 [descriptor n L] := by
    intro i
    have hi : i.val=0 := by have hi := i.isLt; change i.val<1 at hi; omega
    simpa [hi] using hh.layout ⟨0,by simp⟩
  obtain ⟨u,hu,hv,hm,hb,_,hr⟩ := load_runs s 10 [10] [descriptor n L]
    (by simp; omega) (by decide) (by decide) rfl (by simpa) hval
  have h10 : regVal u 10=descriptor n L := by simpa [RegValues] using hv
  let t := (Instr.mov 31 10).exec u
  have hreg (r : Reg) (h30 : r≠30) (h31 : r≠31) (h10 : r≠10) : regVal t r=regVal s r :=
    (congrArg Fin.val (instr_frame r (.mov 31 10) u h31)).trans (hr r h30 h31 (by simp [h10]))
  have hi := candidate_frame s t 26 25 24 27 (hreg 26 (by decide) (by decide) (by decide))
    (hreg 25 (by decide) (by decide) (by decide)) (hreg 24 (by decide) (by decide) (by decide))
    (hreg 27 (by decide) (by decide) (by decide))
  refine ⟨t,Runs.seq hu (Runs.prim _ _),h10,⟨hi.trans hw.1,?_⟩,hm,hb⟩
  intro D z he i
  change u.mem _=_
  rw [hm]
  exact hw.2 D z he i

def nearSetup : List Arith := [.imm 6 2,.bin .mul 0 13 6,.bin .add 0 0 11]
def nearReturn : Code := .seq (load 2 [13]) (.seq (load 11 [11])
  (.seq (block (nearSetup.map Arith.instr)) CleanRAMReturn.copyCode))
def fallbackReturn : Code := .seq (load 2 [27]) CleanRAMReturn.fallbackCode

theorem near_return_runs (s : State (width n L)) (confidence : ℕ) (hh : Header s n L confidence)
    (hL : 2≤L) (hn : 64*L≤n) (D : DNAGenome) (z : ℤ)
    (hw : WinnerAt s (winnerBase (nearBase n L) L) (some (D,z))) (hlen : D.len≤2*L) :
    ∃ t k,Runs nearReturn s t k ∧ k≤24*L+41 ∧ Returned t D ∧ t.bits=s.bits := by
  have hf := limit_fit n L hL hn
  unfold limit at hf
  have hb : nearBase n L<2^width n L := by omega
  have hLf : L<2^width n L := by omega
  have hval : ValuesAt s 0 2 [L] := by
    intro i
    have hi : i.val=0 := by have hi := i.isLt; change i.val<1 at hi; omega
    simpa [hi] using hh.dims ⟨1,by simp⟩
  obtain ⟨u,hu,huv,hum,hub,_,hur⟩ := load_runs s 2 [13] [L]
    (by simp; omega) (by decide) (by decide) rfl (by simp [hLf]) hval
  have hu13 : regVal u 13=L := by simpa [RegValues] using huv
  have hval' : ValuesAt u 0 11 [nearBase n L] := by
    intro i
    have hi : i.val=0 := by have hi := i.isLt; change i.val<1 at hi; omega
    rw [hum]
    simpa [hi] using hh.layout ⟨1,by simp⟩
  obtain ⟨v,hv,hvv,hvm,hvb,_,hvr⟩ := load_runs u 11 [11] [nearBase n L]
    (by simp; omega) (by decide) (by decide) rfl (by simp [hb]) hval'
  have hv11 : regVal v 11=nearBase n L := by simpa [RegValues] using hvv
  have hv13 := (hvr 13 (by decide) (by decide) (by decide)).trans hu13
  have hsafe : Safe (width n L) nearSetup (regVal v) := by
    simp [nearSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hv11,hv13,
      show 2<2^width n L by omega,show L*2<2^width n L by omega,
      show L*2+nearBase n L<2^width n L by omega]
  obtain ⟨a,ha,hav,ham,hab⟩ := block_refines nearSetup v hsafe
  have ha0 : regVal a 0=winnerBase (nearBase n L) L := by
    rw [hav]
    simp [nearSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hv11,hv13,winnerBase]
    omega
  have h27 := len_of_inc s D.len z hw.1
  have ha27 : regVal a 27=D.len := by
    rw [hav]
    simp [nearSetup,calculate,Arith.update,Arith.dst]
    exact (hvr 27 (by decide) (by decide) (by decide)).trans
      ((hur 27 (by decide) (by decide) (by decide)).trans h27)
  have hread : CleanRAMPlacement.ReadAt a (winnerBase (nearBase n L) L) D.sym := by
    intro i
    rw [ham,hvm,hum]
    exact hw.2 D z rfl i
  have hsrc : winnerBase (nearBase n L) L+D.len<2^width n L := by unfold winnerBase; omega
  obtain ⟨t,ht,hret,htb⟩ := copy_runs a _ D ha0 ha27 hread hsrc
    (by unfold winnerBase; omega) (by omega)
  exact ⟨t,_,Runs.seq hu (Runs.seq hv (Runs.seq ha ht)),by simp [nearSetup] at *; omega,hret,htb.trans (hab.trans (hvb.trans hub))⟩

theorem fallback_return_runs (s : State (width n L)) (confidence : ℕ) (hh : Header s n L confidence)
    (hL : 2≤L) (hn : 64*L≤n) :
    ∃ t k,Runs fallbackReturn s t k ∧ k≤8*L+25 ∧ Returned t (CleanStatisticalTheorem.fallback L) ∧ t.bits=s.bits := by
  have hf := limit_fit n L hL hn
  unfold limit at hf
  have hLf : L<2^width n L := by omega
  have hval : ValuesAt s 0 2 [L] := by
    intro i
    have hi : i.val=0 := by have hi := i.isLt; change i.val<1 at hi; omega
    simpa [hi] using hh.dims ⟨1,by simp⟩
  obtain ⟨u,hu,huv,hum,hub,_,_⟩ := load_runs s 2 [27] [L]
    (by simp; omega) (by decide) (by decide) rfl (by simp [hLf]) hval
  have hu27 : regVal u 27=L := by simpa [RegValues] using huv
  obtain ⟨t,ht,hret,htb⟩ := fallback_runs u L hu27 (by omega) hLf (by omega)
  exact ⟨t,_,Runs.seq hu ht,by simp at hu ⊢; omega,hret,htb.trans hub⟩

#print axioms restore_runs
#print axioms near_return_runs
#print axioms fallback_return_runs
end AssemblyP1.CleanRAMFinalHeader
