import AssemblyP1.CleanRAMLargeControl
import AssemblyP1.CleanRAMSpillCall

/-! Save the raw sign/magnitude incumbent without changing the selected
value. Restore it either as an incoming comparison or as the incumbent. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMSavedInc
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMSpill
open CleanRAMLargeControl CleanRAMLargeControlMem CleanRAMSelection
open CleanRAMCopy (Outside)
variable {w : ℕ}

def save : Code := saveCode 11 incRegs
def incomingRegs : List Reg := [20,21,22,28]
def loadIncoming : Code := restoreCode 11 incomingRegs

theorem save_runs (s : State w) (d : ℕ)
    (h31 : regVal s 31=d) (hf : d+15<2^w) :
    ∃ u,Runs save s u 33 ∧ ValuesAt u d 11 (Inc.fromRegs s).words ∧
      incumbent u=incumbent s ∧ regVal u 31=d ∧
      (∀ x : Word w,Outside x (d+11) 4 → u.mem x=s.mem x) ∧ u.bits=s.bits := by
  obtain ⟨u,hu,hv,hm,hb,hr⟩ := store_runs s d 11 incRegs (Inc.fromRegs s).words h31
    (by simpa [incRegs] using hf) (by decide) rfl
  exact ⟨u,hu,hv,candidate_frame s u 26 25 24 27
      (hr 26 (by decide)) (hr 25 (by decide)) (hr 24 (by decide)) (hr 27 (by decide)),
    (hr 31 (by decide)).trans h31,hm,hb⟩

theorem incoming_runs (s : State w) (d : ℕ) (a : Inc)
    (h31 : regVal s 31=d) (hf : d+15<2^w) (hv : ValuesAt s d 11 a.words)
    (ha : a.Fits w) :
    ∃ u,Runs loadIncoming s u 33 ∧ incoming u=a.value ∧ incumbent u=incumbent s ∧
      regVal u 31=d ∧ u.mem=s.mem ∧ u.bits=s.bits := by
  obtain ⟨u,hu,hr,hm,hb,hf'⟩ := load_runs s d 11 incomingRegs a.words h31
    (by simpa [incomingRegs] using hf) (by decide) (by decide)
    (by cases a; rfl) ha hv
  change [regVal u 20,regVal u 21,regVal u 22,regVal u 28]=a.words at hr
  simp only [Inc.words,List.cons.injEq,and_true] at hr
  have hi : incoming u=a.value := by
    simp [incoming,candidateAt,signedAt,Inc.value,hr.1,hr.2.1,hr.2.2.1,hr.2.2.2]
  exact ⟨u,hu,hi,candidate_frame s u 26 25 24 27
    (hf' 26 (by decide) (by decide)) (hf' 25 (by decide) (by decide))
    (hf' 24 (by decide) (by decide)) (hf' 27 (by decide) (by decide)),
    (hf' 31 (by decide) (by decide)).trans h31,hm,hb⟩

#print axioms save_runs
#print axioms incoming_runs
end AssemblyP1.CleanRAMSavedInc
