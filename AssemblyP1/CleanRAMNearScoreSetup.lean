import AssemblyP1.CleanRAMNearWinner
import AssemblyP1.CleanRAMSpill

/-! Load the prepared score inputs from seven fixed descriptor cells.
These cells are separate from the two temporary pointer-save cells.
The caller still needs to materialize the descriptor and the local
pair arrays; the setup itself is fully charged fixed code. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearScoreSetup
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMSelection CleanRAMSpill CleanRAMNearWinner

def regs : List Reg := [0,1,2,11,12,17,18]
def init : List Instr := [.imm 3 0,.imm 4 0,.imm 10 1]
def code : Code := .seq (restoreCode 2 regs) (block init)

def values (count cur logs m h src dst : ℕ) : List ℕ := [count,cur,logs,m,h,src,dst]
def ConfigMem {w : ℕ} (s : State w) (spill count cur logs m h src dst : ℕ) : Prop :=
  ∀ i : Fin 7,s.mem (encode w (spill+2+i.val))=
    encode w ((values count cur logs m h src dst)[i.val]!)

theorem regs_valid (r : Reg) (hr : r∈regs) : r≠30 ∧ r≠31 := by
  simp [regs] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem setup_runs {w : ℕ} (s : State w) (spill cur logs m h src dst : ℕ)
    (xs : List (ℕ×ℕ)) (hw : 1<2^w)
    (hspill : spill+9<2^w) (h31 : regVal s 31=spill)
    (hc : ConfigMem s spill xs.length cur logs m h src dst)
    (hfit : ∀ i : Fin 7,(values xs.length cur logs m h src dst)[i.val]!<2^w) :
    ∃ t,Runs code s t 65 ∧ CleanRAMSparseLoop.Ready cur logs 0 0 xs t ∧
      regVal t 11=m ∧ regVal t 12=h ∧ regVal t 17=src ∧ regVal t 18=dst ∧
      regVal t 28=regVal s 28 ∧ regVal t 31=spill ∧ incumbent t=incumbent s ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hvals,hum,hub,hur⟩ := restore_runs s spill 2 regs h31
    (by simpa [regs] using hspill) regs_valid (by decide)
  let t := execBlock init u
  have ht : Runs (block init) u t 7 := block_runs init u
  have hval (i : Fin 7) :
      regVal u (regs[i.val]!)=(values xs.length cur logs m h src dst)[i.val]! := by
    let j : Fin regs.length := ⟨i.val,by simp [regs, i.isLt]⟩
    have he := hvals j
    have hc' := hc i
    have e : regs.get j=regs[i.val]! := by
      fin_cases i <;> rfl
    rw [e] at he
    change u.get (regs[i.val]!)=s.mem (encode w (spill+2+i.val)) at he
    rw [hc'] at he
    exact (congrArg Fin.val he).trans (encode_exact _ _ (hfit i))
  have hframe (r : Reg) (h3 : r≠3) (h4 : r≠4) (h10 : r≠10) :
      regVal t r=regVal u r :=
    congrArg Fin.val (run_frame ht (by simp [init,block,preserves,preservesInstr,h3,h4,h10]))
  have hv (r : Reg) (h30 : r≠30) (hmem : r∉regs) (h3 : r≠3) (h4 : r≠4) (h10 : r≠10) :
      regVal t r=regVal s r := (hframe r h3 h4 h10).trans (congrArg Fin.val (hur r h30 hmem))
  have h3 : regVal t 3=0 := by
    change regVal (execBlock init u) 3=0
    simp only [init,execBlock,List.foldl,Instr.exec]
    repeat rw [at_put_other _ _ _ _ (by decide)]
    rw [at_put_same]
    exact encode_exact _ _ (by omega)
  have h4 : regVal t 4=0 := by
    change regVal (execBlock init u) 4=0
    simp only [init,execBlock,List.foldl,Instr.exec]
    repeat rw [at_put_other _ _ _ _ (by decide)]
    rw [at_put_same]
    exact encode_exact _ _ (by omega)
  have h10 : regVal t 10=1 := by
    change (encode w 1).val=1
    exact encode_exact _ _ hw
  have h0 : regVal u 0=xs.length := hval ⟨0,by decide⟩
  have h1 : regVal u 1=cur := hval ⟨1,by decide⟩
  have h2 : regVal u 2=logs := hval ⟨2,by decide⟩
  have h11 : regVal u 11=m := hval ⟨3,by decide⟩
  have h12 : regVal u 12=h := hval ⟨4,by decide⟩
  have h17 : regVal u 17=src := hval ⟨5,by decide⟩
  have h18 : regVal u 18=dst := hval ⟨6,by decide⟩
  exact ⟨t,Runs.seq hu ht,
    ⟨(hframe 0 (by decide) (by decide) (by decide)).trans h0,
      (hframe 1 (by decide) (by decide) (by decide)).trans h1,
      (hframe 2 (by decide) (by decide) (by decide)).trans h2,h3,h4,h10⟩,
    (hframe 11 (by decide) (by decide) (by decide)).trans h11,
    (hframe 12 (by decide) (by decide) (by decide)).trans h12,
    (hframe 17 (by decide) (by decide) (by decide)).trans h17,
    (hframe 18 (by decide) (by decide) (by decide)).trans h18,
    hv 28 (by decide) (by decide) (by decide) (by decide) (by decide),
    (hv 31 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h31,
    candidate_frame s t 26 25 24 27
      (hv 26 (by decide) (by decide) (by decide) (by decide) (by decide))
      (hv 25 (by decide) (by decide) (by decide) (by decide) (by decide))
      (hv 24 (by decide) (by decide) (by decide) (by decide) (by decide))
      (hv 27 (by decide) (by decide) (by decide) (by decide) (by decide)),
    hum,hub⟩


/-- The descriptor is actually written from the caller's registers.
The seven cells are not supplied by a proof-only memory initializer.
The caller can subsequently reuse the registers for the representative
filter; the stored descriptor is read by `code`. -/
def storeCode : Code := saveCode 2 regs

theorem store_runs {w : ℕ} (s : State w) (spill count cur logs m h src dst : ℕ)
    (h31 : regVal s 31=spill) (hspill : spill+9<2^w)
    (h0 : regVal s 0=count) (h1 : regVal s 1=cur)
    (h2 : regVal s 2=logs) (h11 : regVal s 11=m)
    (h12 : regVal s 12=h) (h17 : regVal s 17=src)
    (h18 : regVal s 18=dst) :
    ∃ t, Runs storeCode s t 57 ∧
      ConfigMem t spill count cur logs m h src dst ∧
      (∀ a : Word w, a.val<spill+2 ∨ spill+9≤a.val → t.mem a=s.mem a) ∧
      t.bits=s.bits ∧ (∀ r,r≠30 → t.get r=s.get r) := by
  obtain ⟨t,ht,hcells,hframe,hbits,hregs⟩ :=
    save_runs s spill 2 regs h31 (by simpa [regs] using hspill)
      (fun r hr=>(regs_valid r hr).1)
  refine ⟨t,ht,?_,?_,hbits,hregs⟩
  · intro i
    let j : Fin regs.length := ⟨i.val,by simp [regs, i.isLt]⟩
    have he := hcells j
    change t.mem (encode w (spill+2+i.val))=s.get (regs.get j) at he
    rw [he]
    have hv : (s.get (regs.get j)).val=(values count cur logs m h src dst)[i.val]! := by
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h11
      · exact h12
      · exact h17
      · exact h18
    have hf : (values count cur logs m h src dst)[i.val]!<2^w := by
      rw [←hv]
      exact (s.get (regs.get j)).isLt
    exact Fin.ext (hv.trans (encode_exact _ _ hf).symm)
  · intro a ha
    exact hframe a (by simpa [regs] using ha)

#print axioms store_runs

#print axioms setup_runs
end AssemblyP1.CleanRAMNearScoreSetup
