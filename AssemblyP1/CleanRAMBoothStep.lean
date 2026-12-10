import AssemblyP1.CleanRAMBoothChoice

/-! Compose the reads, word arithmetic and branch choice into a single
actual Booth step. The genome is read-only and the fuel is preserved. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMBoothStep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMBoothRead CleanRAMBoothPrep CleanRAMBoothChoice
open CleanRAMPlacement
open ResearchQuestions
variable {w : ℕ}

def code : Code := .seq CleanRAMBoothRead.code
  (.seq (block (prep.map Arith.instr)) CleanRAMBoothChoice.code)

theorem step_runs (s : State w) (D : DNAGenome) (src : ℕ) (st : CleanMinRotation.State)
    (hr : Ready s src D.len st) (hnd : ¬CleanMinRotation.done (h:=D.len) st)
    (hf : src+D.len<2^w) (hw : 4*D.len+4<2^w) (hm : ReadAt s src D.sym) :
    ∃ t k,Runs code s t k ∧ k≤56 ∧ Ready t src D.len (CleanMinRotation.next D.sym D.len_pos st) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hu10,hu11,hum,hub⟩ := read_runs s D src st hr hnd hf hw hm
  obtain ⟨v,hv,hvr,hvd,hvm,hvb⟩ := prep_runs u src D.len _ _ st hur hnd hw hu10 hu11
  obtain ⟨t,k,ht,hk,htr,htm,htb⟩ := choice_runs v D src st hvr hvd
  exact ⟨t,1+19+(1+27+k),Runs.seq hu (Runs.seq hv ht),by omega,htr,
    htm.trans (hvm.trans hum),htb.trans (hvb.trans hub)⟩

theorem step_preserves (r : Reg) (hr : r=7 ∨ 23≤r.val) : preserves r code := by
  have hn (k : Reg) (hk : 8≤k.val ∧ k.val<23) : r≠k := by
    intro he
    rw [he] at hr
    rcases hr with he|h
    · have hv := congrArg Fin.val he
      omega
    · omega
  have hr' : 3≤r.val := by
    rcases hr with rfl|h
    · decide
    · omega
  exact ⟨read_preserves r (hn 8 (by decide)) (hn 9 (by decide)) (hn 10 (by decide)) (hn 11 (by decide)),
    prep_preserves r hr,choice_preserves r hr'⟩

#print axioms step_runs
end AssemblyP1.CleanRAMBoothStep
