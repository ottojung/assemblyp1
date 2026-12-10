import AssemblyP1.CleanRAMSavedInc
import AssemblyP1.CleanRAMNearWinner
import AssemblyP1.CleanDeferredWinner

/-! Compare the saved large score with the current near winner. The strict
comparison selects large only when it wins; ties stay with near. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMFinalChoice
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMLargeControl CleanRAMLargeControlMem CleanRAMSelection CleanRAMNearWinner
open ResearchQuestions
variable {w : ℕ}

def useLarge (near : Option (DNAGenome×ℤ)) (large : Option (ℕ×ℤ)) : Prop :=
  match near,large with
  | _,none => False
  | none,some _ => True
  | some (_,s),some (_,z) => s<z

instance (near : Option (DNAGenome×ℤ)) (large : Option (ℕ×ℤ)) :
    Decidable (useLarge near large) := by
  cases near <;> cases large <;> unfold useLarge <;> infer_instance

theorem choice_spec (fallback : DNAGenome) (spell : ℕ→DNAGenome)
    (near : Option (DNAGenome×ℤ)) (large : Option (ℕ×ℤ)) :
    CleanDeferredWinner.choose fallback spell near large =
      if useLarge near large then spell (large.getD (0,0)).1
      else (near.getD (fallback,0)).1 := by
  cases near with
  | none => cases large <;> rfl
  | some p =>
    obtain ⟨D,s⟩ := p
    cases large with
    | none => rfl
    | some q =>
      obtain ⟨h,z⟩ := q
      by_cases hlt : s<z
      · have hne : ¬ (z ≤ s) := by omega
        simp [CleanDeferredWinner.choose,useLarge,hlt,hne]
      · have hle : z ≤ s := by omega
        simp [CleanDeferredWinner.choose,useLarge,hlt,hle]

theorem wants_iff (s : State w) (near : Option (DNAGenome×ℤ)) (large : Option (ℕ×ℤ))
    (hn : incumbent s=summary near) (hl : incoming s=large) :
    wants s ↔ useLarge near large := by
  unfold incumbent candidateAt at hn
  unfold incoming candidateAt at hl
  unfold wants
  cases near with
  | none =>
    have hz : regVal s 26=0 := by
      by_contra h
      rw [ite_eq_right h] at hn
      simp [summary] at hn
    cases large with
    | none =>
      have h : regVal s 22=0 := by
        by_contra h
        rw [ite_eq_right h] at hl
        contradiction
      simp [hz,h,useLarge]
    | some p =>
      have h : regVal s 22≠0 := by intro h; simp [h] at hl
      simp [hz,h,useLarge]
  | some p =>
    obtain ⟨D,z⟩ := p
    have hnz : regVal s 26≠0 := by intro h; simp [h,summary] at hn
    have hnear : signedAt s 25 24=z := by
      rw [ite_eq_right hnz] at hn
      exact (Prod.mk.inj (Option.some.inj hn)).2
    cases large with
    | none =>
      have hz : regVal s 22=0 := by
        by_contra h
        rw [ite_eq_right h] at hl
        contradiction
      simp [hz,useLarge]
    | some q =>
      obtain ⟨h,v⟩ := q
      have hlarge : regVal s 22≠0 := by intro h; simp [h] at hl
      have hv : signedAt s 21 20=v := by
        rw [ite_eq_right hlarge] at hl
        exact (Prod.mk.inj (Option.some.inj hl)).2
      simp [hnz,hnear,hlarge,hv,useLarge]

def code : Code := .seq CleanRAMSavedInc.loadIncoming chooseCode

theorem choice_runs (s : State w) (d dst : ℕ) (near : Option (DNAGenome×ℤ)) (a : Inc)
    (hn : WinnerAt s dst near) (h31 : regVal s 31=d) (hf : d+15<2^w)
    (ha : ValuesAt s d 11 a.words) (hfit : a.Fits w) (hw : 1<2^w) :
    ∃ t k,Runs code s t k ∧ k≤44 ∧
      regVal t 29=(if useLarge near a.value then 1 else 0) ∧
      WinnerAt t dst near ∧ incoming t=a.value ∧ regVal t 31=d ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hi,hinc,hu31,hum,hub⟩ := CleanRAMSavedInc.incoming_runs s d a h31 hf ha hfit
  obtain ⟨t,k,ht,hflag,htm,htb,hk⟩ := choose_runs u hw
  have hp (r : Reg) (h29 : r≠29) (h30 : r≠30) : regVal t r=regVal u r :=
    congrArg Fin.val (run_frame ht (choose_preserves r h29 h30))
  have hnew := candidate_frame u t 22 21 20 28
      (hp 22 (by decide) (by decide)) (hp 21 (by decide) (by decide))
      (hp 20 (by decide) (by decide)) (hp 28 (by decide) (by decide))
  have hold := candidate_frame u t 26 25 24 27
      (hp 26 (by decide) (by decide)) (hp 25 (by decide) (by decide))
      (hp 24 (by decide) (by decide)) (hp 27 (by decide) (by decide))
  have hmem := htm.trans hum
  have hwants := wants_iff u near a.value (hinc.trans hn.1) hi
  refine ⟨t,1+33+k,Runs.seq hu ht,by omega,?_,⟨hold.trans (hinc.trans hn.1),?_⟩,
    hnew.trans hi,(hp 31 (by decide) (by decide)).trans hu31,hmem,htb.trans hub⟩
  · simpa only [hwants] using hflag
  · intro D z he i
    rw [hmem]
    exact hn.2 D z he i

#print axioms choice_spec
#print axioms choice_runs
end AssemblyP1.CleanRAMFinalChoice
