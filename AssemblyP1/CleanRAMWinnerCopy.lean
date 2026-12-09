import AssemblyP1.CleanRAMScoreSelection
import AssemblyP1.CleanRAMCopy

/-! Preserve a selected near genome before reusing the scratch buffer.
The selection flag is explicit and controls the copy. The descriptor is
the candidate length, not an alias into a scratch buffer. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMWinnerCopy
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMSelection CleanRAMMachineStep

theorem selection_flag {w : ℕ} {s t : State w} {k : ℕ}
    (hw : 1<2^w) (hr : Runs CleanRAMSelection.code s t k) :
    regVal t 29=(if wants s then 1 else 0) := by
  unfold CleanRAMSelection.code at hr
  cases hr with
  | @seq _ _ _ u _ j k hc hr =>
    obtain ⟨a,ka,ha,hval,_,_,_⟩ := choose_runs s hw
    have he := (runs_unique hc ha).2
    subst a
    have hp : preserves 29 (.branch 29 (block replaceInstrs) .skip) := by
      simp [replaceInstrs,preserves,preservesInstr,block]
    exact (congrArg Fin.val (run_frame hr hp)).trans hval

-- 17 source base, 18 winner base, 28 candidate length, 29 selection flag.
def setup : List Instr := [.mov 0 17,.mov 1 18,.mov 2 28,.imm 4 1]
def copyCode : Code := .seq (block setup) CleanRAMCopy.code
def code : Code := .branch 29 copyCode .skip

theorem setup_ready {w : ℕ} (s : State w) (src dst h : ℕ)
    (hw : 1<2^w) (h17 : regVal s 17=src) (h18 : regVal s 18=dst)
    (h28 : regVal s 28=h) :
    CleanRAMCopy.Ready (execBlock setup s) src dst h := by
  constructor
  · simpa [setup,execBlock,Instr.exec,regVal,State.get,State.put,Function.update] using h17
  · simpa [setup,execBlock,Instr.exec,regVal,State.get,State.put,Function.update] using h18
  · simpa [setup,execBlock,Instr.exec,regVal,State.get,State.put,Function.update] using h28
  · simp [setup,execBlock,Instr.exec,encode_exact _ _ hw]

theorem copy_runs {w : ℕ} (s : State w) (src dst h : ℕ)
    (hw : 1<2^w) (hs : src+h<2^w) (hd : dst+h<2^w)
    (hsep : src+h ≤ dst ∨ dst+h ≤ src)
    (h17 : regVal s 17=src) (h18 : regVal s 18=dst)
    (h28 : regVal s 28=h) (hflag : regVal s 29≠0) :
    ∃ t,Runs code s t (12*h+12) ∧
      (∀ i<h,t.mem (encode w (dst+i))=s.mem (encode w (src+i))) ∧
      (∀ a : Word w,CleanRAMCopy.Outside a dst h → t.mem a=s.mem a) ∧
      t.bits=s.bits ∧ incumbent t=incumbent s := by
  let a := execBlock setup s
  have ha : CleanRAMCopy.Ready a src dst h := setup_ready s src dst h hw h17 h18 h28
  obtain ⟨t,ht,_,hc,hf,hb⟩ := CleanRAMCopy.loop_runs a src dst h ha hs hd hsep
  have hr : Runs code s t (12*h+12) := by
    have hrun := Runs.yes (b:=.skip) hflag (Runs.seq (block_runs setup s) ht)
    simpa [code,copyCode,setup,show ∀ j : ℕ,1+(1+9+(12*j+1))=12*j+12 by omega] using hrun
  have hp (r : Reg) (hh : 5≤r.val) : regVal t r=regVal s r := by
    apply congrArg Fin.val (run_frame hr ?_)
    have h0 : r≠0 := by intro he; have e : r.val=0 := congrArg Fin.val he; omega
    have h1 : r≠1 := by intro he; have e : r.val=1 := congrArg Fin.val he; omega
    have h2 : r≠2 := by intro he; have e : r.val=2 := congrArg Fin.val he; omega
    have h3 : r≠3 := by intro he; have e : r.val=3 := congrArg Fin.val he; omega
    have h4 : r≠4 := by intro he; have e : r.val=4 := congrArg Fin.val he; omega
    simp [code,copyCode,setup,CleanRAMCopy.code,CleanRAMCopy.body,CleanRAMCopy.bodyInstrs,
      preserves,preservesInstr,block,h0,h1,h2,h3,h4]
  exact ⟨t,hr,hc,hf,hb,candidate_frame s t 26 25 24 27
    (hp 26 (by decide)) (hp 25 (by decide)) (hp 24 (by decide)) (hp 27 (by decide))⟩

theorem conditional_copy {w : ℕ} (s : State w) (src dst h : ℕ)
    (hw : 1<2^w) (hs : src+h<2^w) (hd : dst+h<2^w)
    (hsep : src+h ≤ dst ∨ dst+h ≤ src)
    (h17 : regVal s 17=src) (h18 : regVal s 18=dst) (h28 : regVal s 28=h) :
    ∃ t k,Runs code s t k ∧
      (if regVal s 29=0 then t.mem=s.mem else
        ∀ i<h,t.mem (encode w (dst+i))=s.mem (encode w (src+i))) ∧
      (∀ a : Word w,CleanRAMCopy.Outside a dst h → t.mem a=s.mem a) ∧
      t.bits=s.bits ∧ incumbent t=incumbent s ∧ k≤12*h+12 := by
  by_cases hf : regVal s 29=0
  · exact ⟨s,2,Runs.no hf (Runs.skip s),by simp [hf],fun _ _=>rfl,rfl,rfl,by omega⟩
  · obtain ⟨t,hr,hc,hm,hb,hi⟩ := copy_runs s src dst h hw hs hd hsep h17 h18 h28 hf
    exact ⟨t,12*h+12,hr,by simpa [hf] using hc,hm,hb,hi,le_rfl⟩

#print axioms selection_flag
#print axioms conditional_copy
end AssemblyP1.CleanRAMWinnerCopy
