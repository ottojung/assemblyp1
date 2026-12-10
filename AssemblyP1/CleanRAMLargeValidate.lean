import AssemblyP1.CleanRAMLargeVector
import AssemblyP1.CleanRAMBalanceTest
import AssemblyP1.CleanRAMTapeFrame

/-! Compose the exact balance test with the other candidate validity
conditions. The final flag also checks L ≤ h, as required by the large
evaluation. No statistical premise is used in rejecting candidates. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeValidate
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMReachMarks
open CleanLargeCountVector CleanObservedGraph CleanArrayFlow
open CleanRAMCopy (Outside)
open CleanBalanceScanRAM (FlatEdges recordOf RegionsDisjoint)
variable {w L K : ℕ}

-- Registers 24/25 hold read length and original number of edges.
-- Registers 22/23 hold positivity and total of the actual vector.
def finish : List Arith :=
  [.imm 0 0,.imm 1 1,.bin .eq 20 20 1,
   .bin .lt 2 0 18,.bin .lt 3 0 25,.bin .eq 5 22 1,.bin .eq 6 23 18,
   .bin .lt 7 18 24,.bin .eq 7 7 0,
   .bin .mul 20 20 2,.bin .mul 20 20 3,.bin .mul 20 20 5,
   .bin .mul 20 20 6,.bin .mul 20 20 7]

def finishCode : Code := block (finish.map Arith.instr)
def code : Code := .seq CleanRAMBalanceTest.code finishCode

theorem finish_runs (s : State w) (h : ℕ) (xs : Weighted L K)
    (hL : 2≤L) (hw : 1<2^w)
    (h18 : regVal s 18=h) (h24 : regVal s 24=L) (h25 : regVal s 25=xs.length)
    (h22 : regVal s 22=boolWord (allPositive xs)) (h23 : regVal s 23=total xs)
    (h20 : regVal s 20=1 ↔ balanced K (indexedWeights xs)=true) :
    ∃ t,Runs finishCode s t 29 ∧
      regVal t 20=boolWord (validate L h K xs && decide (L≤h)) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hne : (0 < xs.length) ↔ xs.isEmpty=false := by cases xs <;> simp
  have hp : (boolWord (allPositive xs)=1) ↔ allPositive xs=true := by
    cases allPositive xs <;> decide
  have hf : Safe w finish (regVal s) := by
    simp only [finish,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      Function.update_self]
    simp [h18,h24,h25,h22,h23,h20,hp]
    all_goals split_ifs <;> simp_all
  obtain ⟨t,ht,htr,htm,htb⟩ := block_refines finish s hf
  refine ⟨t,ht,?_,htm,htb⟩
  rw [htr]
  simp only [finish,calculate,Arith.result,Arith.update,Arith.dst,natEval,
    Function.update_self]
  simp [h18,h24,h25,h22,h23,h20,validate,hL,boolWord,hne]
  all_goals split_ifs <;> simp_all

local instance (r : Reg) (c : Code) : Decidable (preserves r c) :=
  CleanRAMGraphLengthFrame.codeDec r c

theorem balance_preserves (r : Reg) (hr : r∈[(18 : Reg),22,23,24,25,26,27,28,29,30,31]) :
    preserves r CleanRAMBalanceTest.code := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem balance_tape : CleanRAMTapeFrame.noRead CleanRAMBalanceTest.code=true := by decide

set_option maxHeartbeats 1600000 in
theorem validate_runs {n h : ℕ} (s : State (width n L)) (base ptr : ℕ)
    (xs : Weighted L K) (hL : 2≤L) (hh : h≤n)
    (hb : base+K<2^width n L) (hp : ptr+3*xs.length<2^width n L)
    (hdisj : RegionsDisjoint base K ptr xs.length)
    (hxs : xs.length≤n) (hweight : ∀ p∈xs,p.2≤h)
    (hr : CleanBalanceScanRAM.Ready s base ptr xs.length)
    (h16 : regVal s 16=K) (h17 : regVal s 17=n) (h18 : regVal s 18=h)
    (h24 : regVal s 24=L) (h25 : regVal s 25=xs.length)
    (h22 : regVal s 22=boolWord (allPositive xs)) (h23 : regVal s 23=total xs)
    (hflat : FlatEdges s ptr (recordOf xs)) :
    ∃ t,Runs code s t (20*K+34*xs.length+65) ∧
      regVal t 20=boolWord (validate L h K xs && decide (L≤h)) ∧
      (∀ a : Word (width n L),Outside a base K → t.mem a=s.mem a) ∧
      FlatEdges t ptr (recordOf xs) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu20,huf,huflat⟩ :=
    CleanRAMBalanceTest.balanced_runs s base ptr xs hL hh hb hp hdisj hxs hweight hr h16 h17 h18 hflat
  have hreg (r : Reg) (he : r∈[(18 : Reg),22,23,24,25,26,27,28,29,30,31]) :
      regVal u r=regVal s r := congrArg Fin.val (run_frame hu (balance_preserves r he))
  have hw := (CleanRAMLargeVector.word_bounds n L h xs.length n hL hh hxs le_rfl).1
  obtain ⟨t,ht,ht20,htm,htb⟩ := finish_runs u h xs hL (by omega)
    ((hreg 18 (by decide)).trans h18) ((hreg 24 (by decide)).trans h24)
    ((hreg 25 (by decide)).trans h25) ((hreg 22 (by decide)).trans h22)
    ((hreg 23 (by decide)).trans h23) hu20
  refine ⟨t,?_,ht20,?_,?_,htb.trans (CleanRAMTapeFrame.run_frame hu balance_tape)⟩
  · simpa [code,show 1+(20*K+34*xs.length+35)+29=20*K+34*xs.length+65 by omega]
      using Runs.seq hu ht
  · intro a ha
    rw [htm,huf a ha]
  · exact CleanRAMLargeEmit.edges_mem_frame u t _ _ huflat (fun _ _=>congrFun htm _)

#print axioms validate_runs
end AssemblyP1.CleanRAMLargeValidate
