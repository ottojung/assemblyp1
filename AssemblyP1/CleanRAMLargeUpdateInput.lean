import AssemblyP1.CleanRAMLargeControl

/-! Recover the persistent scan descriptor after a candidate call,
normalize the optional signed score, and load the old incumbent.
The recovered base is the fixed sixteen-word prefix of the log table. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeUpdateInput
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMLargeControlMem CleanRAMLargeControl CleanRAMSpill CleanRAMSelection
variable {w : ℕ}

def normalize : List Arith :=
  [.imm 5 1,.bin .eq 22 22 5,.bin .eq 21 21 5,.imm 5 16,.bin .sub 31 30 5]
def normalizeCode : Code := block (normalize.map Arith.instr)

theorem normalize_runs (s : State w) (d : ℕ)
    (h30 : regVal s 30=d+16) (hf : d+16<2^w) :
    ∃ t,Runs normalizeCode s t 11 ∧
      regVal t 31=d ∧ regVal t 20=regVal s 20 ∧
      regVal t 22=(if regVal s 22=1 then 1 else 0) ∧
      regVal t 21=(if regVal s 21=1 then 1 else 0) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hw : 1<2^w := by omega
  have hs : Safe w normalize (regVal s) := by
    simp [normalize,Safe,Arith.result,Arith.update,Arith.dst,natEval,h30,
      hw,show 16<2^w by omega,show d<2^w by omega]
    split_ifs <;> omega
  obtain ⟨t,ht,htr,htm,htb⟩ := block_refines normalize s hs
  refine ⟨t,ht,?_,?_,?_,?_,htm,htb⟩ <;> rw [htr] <;>
    simp [normalize,calculate,Arith.result,Arith.update,Arith.dst,natEval,h30]

def reloadRegs : List Reg := [28,23]
def code : Code := .seq normalizeCode
  (.seq (restoreCode 9 reloadRegs) (restoreCode 11 incRegs))

theorem incoming_normalized (s t : State w) (h : ℕ)
    (h28 : regVal t 28=h) (h20 : regVal t 20=regVal s 20)
    (h22 : regVal t 22=(if regVal s 22=1 then 1 else 0))
    (h21 : regVal t 21=(if regVal s 21=1 then 1 else 0)) :
    incoming t=(CleanRAMFinalScore.readOut s).map (fun z=>(h,z)) := by
  change (if regVal t 22=0 then none else some (regVal t 28,signedAt t 21 20))=
    (if regVal s 22=1 then some (if regVal s 21=1 then -(regVal s 20:ℤ) else (regVal s 20:ℤ)) else none).map _
  rw [h22,h28]
  by_cases he : regVal s 22=1
  · simp [he,signedAt,h21,h20]
  · simp [he]

theorem reload_runs (s : State w) (d h left : ℕ) (a : Inc)
    (h30 : regVal s 30=d+16) (hf : d+16<2^w)
    (hh : h<2^w) (hl : left<2^w) (ha : a.Fits w)
    (hc : ValuesAt s d 9 [h,left]) (hi : ValuesAt s d 11 a.words) :
    ∃ t,Runs code s t 63 ∧
      regVal t 31=d ∧ regVal t 28=h ∧ regVal t 23=left ∧
      incumbent t=a.value ∧ incoming t=(CleanRAMFinalScore.readOut s).map (fun z=>(h,z)) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu31,hu20,hu22,hu21,hum,hub⟩ := normalize_runs s d h30 hf
  have huc : ValuesAt u d 9 [h,left] := by intro j; rw [hum]; exact hc j
  obtain ⟨v,hv,hvr,hvm,hvb,hvf⟩ :=
    load_runs u d 9 reloadRegs [h,left] hu31 (by simp [reloadRegs]; omega)
      (by decide) (by decide) (by rfl)
      (by intro q hq; simp at hq; rcases hq with rfl|rfl <;> assumption) huc
  have hv31 := (hvf 31 (by decide) (by decide)).trans hu31
  have hvi : ValuesAt v d 11 a.words := by intro j; rw [hvm,hum]; exact hi j
  obtain ⟨t,ht,htr,htm,htb,htf⟩ :=
    load_runs v d 11 incRegs a.words hv31 (by simp [incRegs]; omega)
      (by decide) (by decide) (by cases a; rfl) ha hvi
  change [regVal v 28,regVal v 23]=_ at hvr
  simp only [List.cons.injEq,and_true] at hvr
  change [regVal t 24,regVal t 25,regVal t 26,regVal t 27]=a.words at htr
  simp only [Inc.words,List.cons.injEq,and_true] at htr
  have hframe (r : Reg) (h30' : r≠30) (h1 : r∉reloadRegs) (h2 : r∉incRegs) :
      regVal t r=regVal u r := (htf r h30' h2).trans (hvf r h30' h1)
  have ht28 := (htf 28 (by decide) (by decide)).trans hvr.1
  have ht23 := (htf 23 (by decide) (by decide)).trans hvr.2
  refine ⟨t,Runs.seq hu (Runs.seq hv ht),(htf 31 (by decide) (by decide)).trans hv31,
    ht28,ht23,?_,?_,htm.trans (hvm.trans hum),htb.trans (hvb.trans hub)⟩
  · simp [incumbent,candidateAt,signedAt,Inc.value,htr.1,htr.2.1,htr.2.2.1,htr.2.2.2]
  · exact incoming_normalized s t h ht28
      ((hframe 20 (by decide) (by decide) (by decide)).trans hu20)
      ((hframe 22 (by decide) (by decide) (by decide)).trans hu22)
      ((hframe 21 (by decide) (by decide) (by decide)).trans hu21)

#print axioms normalize_runs
#print axioms reload_runs
end AssemblyP1.CleanRAMLargeUpdateInput
