import AssemblyP1.CleanRAMLargeControlMem

/-! Access a fixed low-memory controller record even when all registers
have been clobbered. No distinguished extra RAM register is needed. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLowHeader
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMLargeControlMem CleanRAMSpill
open CleanRAMCopy (Outside)
variable {w : ℕ}

def load (off : ℕ) (rs : List Reg) : Code :=
  .seq (.prim (.imm 31 0)) (restoreCode off rs)

theorem load_runs (s : State w) (off : ℕ) (rs : List Reg) (vs : List ℕ)
    (hf : off+rs.length<2^w) (hregs : ∀ r∈rs,r≠30 ∧ r≠31)
    (hnd : rs.Nodup) (hlen : rs.length=vs.length)
    (hvs : ∀ v∈vs,v<2^w) (hm : ValuesAt s 0 off vs) :
    ∃ t,Runs (load off rs) s t (8*rs.length+3) ∧ RegValues t rs vs ∧
      t.mem=s.mem ∧ t.bits=s.bits ∧ regVal t 31=0 ∧
      (∀ r,r≠30 → r≠31 → r∉rs → regVal t r=regVal s r) := by
  let u := (Instr.imm 31 0).exec s
  have hu31 : regVal u 31=0 := by
    change regVal (s.put 31 (encode w 0)) 31=0
    rw [at_put_same,encode_exact _ _ (by omega)]
  obtain ⟨t,ht,hv,htm,htb,htr⟩ := CleanRAMLargeControlMem.load_runs u 0 off rs vs hu31
    (by simpa using hf) hregs hnd hlen hvs hm
  refine ⟨t,?_,hv,htm,htb,(htr 31 (by decide) (fun h=>(hregs 31 h).2 rfl)).trans hu31,?_⟩
  · have hr := Runs.seq (Runs.prim (.imm 31 0) s) ht
    simpa [load,show ∀ k : ℕ,1+1+(8*k+1)=8*k+3 by omega] using hr
  · intro r h30 h31 hr
    exact (htr r h30 hr).trans (congrArg Fin.val (instr_frame r (.imm 31 0) s h31))

theorem preserve_values (s t : State w) (off : ℕ) (vs : List ℕ)
    (h : ValuesAt s 0 off vs) (hf : off+vs.length<2^w)
    (hm : ∀ x : Word w,x.val<off+vs.length → t.mem x=s.mem x) :
    ValuesAt t 0 off vs := by
  apply values_before s t 0 off (off+vs.length) vs h (by omega) hf hm

#print axioms load_runs
end AssemblyP1.CleanRAMLowHeader
