import AssemblyP1.CleanRAMComplete
import AssemblyP1.CleanRAMMachineStep

/-! The input-size-only initial machine, exact explicit output, and
small-step halting theorem. No intermediate representation is assumed. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEndToEnd
open ResearchQuestions CleanExplicitOutput CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMMachineStep CleanRAMReturn CleanGuardSuccess CleanRAMLocalCertificate
open CleanConcreteComposition CleanLinearRuntime

def registers (n L : ℕ) : Reg → Word (width n L) :=
  fun q=>encode _ (if q=30 then n else if q=26 then L else 0)

def initial {n L : ℕ} (r : Input n L) (bs : List Bool) : State (width n L) :=
  CleanRAMInput.initial r bs (registers n L)

def constant : ℕ := 2*(6*513*(workK+6)+543*(workK+2)+266400)+2800

theorem halts {n L : ℕ} (r : Input n L) (bs : List Bool) (hL : 2≤L)
    (hbs : bs=[] ∨ ∃ rest,bs=true::rest) :
    ∃ t k,advance k ([CleanRAMComplete.code],initial r bs)=some ([],t) ∧
      k≤(6*513*(workK+6)+543*(workK+2)+266400)*(n*L+L)+2800 ∧
      regVal t 27=(output bs r).size ∧ CleanRAMOutput.OutputAt t 0 (output bs r) := by
  obtain ⟨hw,hprod,hnfit,hLfit,h4⟩ := input_width n L hL
  let s := initial r bs
  have h30 : regVal s 30=n := by
    simp [s,initial,CleanRAMInput.initial,registers,regVal,State.get,encode_exact _ _ hnfit]
  have h26 : regVal s 26=L := by
    simp [s,initial,CleanRAMInput.initial,registers,regVal,State.get,encode_exact _ _ hLfit]
  have hin : CleanRAMInput.InputRegion s 0 r := CleanRAMInput.initial_region r bs _ hprod
  obtain ⟨t,k,ht,hk,hret⟩ := CleanRAMComplete.complete_runs s r hL h30 h26 hin hbs
  change Returned t (concreteClean L n bs (readAt r)) at hret
  exact ⟨t,k,runs_halt ht,hk,by simpa only [output,Array.size_ofFn] using hret.len,hret.data⟩

set_option maxRecDepth 4000 in
theorem joint_linear {n L : ℕ} (r : Input n L) (bs : List Bool) (hL : 2≤L)
    (hn : 0<n) (hbs : bs=[] ∨ ∃ rest,bs=true::rest) :
    ∃ t k,advance k ([CleanRAMComplete.code],initial r bs)=some ([],t) ∧
      k≤constant*n*L ∧ regVal t 27=(output bs r).size ∧ CleanRAMOutput.OutputAt t 0 (output bs r) := by
  obtain ⟨t,k,ht,hk,hlen,hout⟩ := halts r bs hL hbs
  have h1 : L≤n*L := by nlinarith
  have h2 : 1≤n*L := by nlinarith
  let c := 6*513*(workK+6)+543*(workK+2)+266400
  have hc : c*(n*L+L)≤c*(2*(n*L)) := Nat.mul_le_mul_left _ (by omega)
  change k≤c*(n*L+L)+2800 at hk
  have hconst : constant=2*c+2800 := rfl
  refine ⟨t,k,ht,?_,hlen,hout⟩
  rw [hconst,Nat.mul_assoc,Nat.add_mul]
  have he : c*(2*(n*L))=2*c*(n*L) := by ring
  rw [he] at hc
  have hadd : 2800≤2800*(n*L) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2800 h2
  exact hk.trans ((Nat.add_le_add_right hc 2800).trans (Nat.add_le_add_left hadd _))

#print axioms halts
#print axioms joint_linear
end AssemblyP1.CleanRAMEndToEnd
