import AssemblyP1.CleanRAMOutput
import AssemblyP1.CleanRAMSelection
import AssemblyP1.CleanRAMRegisterFrame

/-! External output convention: the actual explicit DNA word starts at
address zero; register 27 contains its length. This is independent of
which branch produces the genome. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMReturn
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMPlacement CleanRAMOutput CleanRAMCopy
open ResearchQuestions

structure Returned {w : ℕ} (s : State w) (D : DNAGenome) : Prop where
  len : regVal s 27=D.len
  data : OutputAt s 0 (Array.ofFn D.sym)

theorem read_of_output {w : ℕ} (s : State w) (base : ℕ) (D : DNAGenome)
    (h : OutputAt s base (Array.ofFn D.sym)) : ReadAt s base D.sym := by
  intro i
  let j : Fin (Array.ofFn D.sym).size := ⟨i.val,by simp⟩
  simpa [j] using h j

def copySetup : List Instr := [.mov 2 27,.imm 1 0,.imm 4 1]
def copyCode : Code := .seq (block copySetup) CleanRAMCopy.code

theorem copy_runs {w : ℕ} (s : State w) (src : ℕ) (D : DNAGenome)
    (h0 : regVal s 0=src) (h27 : regVal s 27=D.len)
    (hread : ReadAt s src D.sym) (hf : src+D.len<2^w)
    (hsep : D.len ≤ src) (hw : 1<2^w) :
    ∃ t,Runs copyCode s t (12*D.len+9) ∧ Returned t D ∧ t.bits=s.bits := by
  let u := execBlock copySetup s
  have hr : Ready u src 0 D.len := by
    refine ⟨?_,?_,?_,?_⟩
    · simpa [u,copySetup,execBlock,Instr.exec,at_put_other] using h0
    · simp [u,copySetup,execBlock,Instr.exec,at_put_other,encode_exact _ _ (by omega : 0<2^w)]
    · exact h27
    · simp [u,copySetup,execBlock,Instr.exec,encode_exact _ _ hw]
  have hu : ReadAt u src D.sym := hread
  obtain ⟨t,ht,ho,_,hb⟩ := copy_output u src 0 D hr hu hf (by omega) (Or.inr (by omega))
  have hrun : Runs copyCode s t (12*D.len+9) := by
    simpa [copyCode,copySetup,show ∀ c : ℕ,1+7+(12*c+1)=12*c+9 by omega] using Runs.seq (block_runs copySetup s) ht
  have h27' : regVal t 27=D.len :=
    (congrArg Fin.val (run_frame hrun (by simp [copyCode,copySetup,CleanRAMCopy.code,
      CleanRAMCopy.body,CleanRAMCopy.bodyInstrs,block,preserves,preservesInstr]))).trans h27
  exact ⟨t,hrun,⟨h27',ho⟩,hb⟩

def fallbackSetup : List Instr := [.imm 1 0,.mov 2 27]
def fallbackCode : Code := .seq (block fallbackSetup) CleanRAMOutput.fillCode

theorem fallback_runs {w : ℕ} (s : State w) (L : ℕ)
    (h27 : regVal s 27=L) (hL : 1≤L) (hfit : L<2^w) (hw : 1<2^w) :
    ∃ t,Runs fallbackCode s t (8*L+13) ∧
      Returned t (CleanStatisticalTheorem.fallback L) ∧ t.bits=s.bits := by
  let u := execBlock fallbackSetup s
  have hu1 : regVal u 1=0 := by simp [u,fallbackSetup,execBlock,Instr.exec,at_put_other,encode_exact _ _ (by omega : 0<2^w)]
  have hu2 : regVal u 2=L := h27
  obtain ⟨t,ht,ho,_,hb⟩ := CleanRAMOutput.fallback_runs u 0 L hL hw (by omega) hu1 hu2
  have hrun : Runs fallbackCode s t (8*L+13) := by
    simpa [fallbackCode,fallbackSetup,show ∀ c : ℕ,1+5+(8*c+7)=8*c+13 by omega] using Runs.seq (block_runs fallbackSetup s) ht
  have h27' : regVal t 27=L :=
    (congrArg Fin.val (run_frame hrun (by simp [fallbackCode,fallbackSetup,CleanRAMOutput.fillCode,
      CleanRAMOutput.fillInit,CleanRAMOutput.fillLoop,CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,block,preserves,preservesInstr]))).trans h27
  exact ⟨t,hrun,⟨h27'.trans (CleanExplicitOutput.fallback_len L hL).symm,ho⟩,hb⟩

theorem len_of_inc {w : ℕ} (s : State w) (h : ℕ) (z : ℤ)
    (hi : CleanRAMSelection.incumbent s=some (h,z)) : regVal s 27=h := by
  unfold CleanRAMSelection.incumbent CleanRAMSelection.candidateAt at hi
  split at hi
  · exact nomatch hi
  · exact congrArg Prod.fst (Option.some.inj hi)

theorem len_of_incoming {w : ℕ} (s : State w) (h : ℕ) (z : ℤ)
    (hi : CleanRAMSelection.incoming s=some (h,z)) : regVal s 28=h := by
  unfold CleanRAMSelection.incoming CleanRAMSelection.candidateAt at hi
  split at hi
  · exact nomatch hi
  · exact congrArg Prod.fst (Option.some.inj hi)

#print axioms copy_runs
#print axioms fallback_runs
end AssemblyP1.CleanRAMReturn
