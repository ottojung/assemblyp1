import AssemblyP1.CleanRAMLargeMinimumEntry
import AssemblyP1.CleanRAMLogTable

/-! The large work guard needs the exact binary logarithm of n+L+2.
Use the existing doubling scan, not an additional RAM primitive.
Preserve the payload pointer and previously computed minimum. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeLogBound
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanLogIntRAM
variable {w : ℕ}

def save : List Instr := [.mov 22 14,.mov 23 12]
def arg : List Arith := [.bin .add 13 0 31,.imm 7 2,.bin .add 13 13 7]
def finish : List Instr := [.imm 7 1,.bin .add 15 11 7,.mov 14 22,.mov 12 23]
def code : Code := .seq (block save) (.seq (block (arg.map Arith.instr))
  (.seq normalizeCode (block finish)))

theorem log_bound_runs (s : State w) (n L : ℕ)
    (h0 : regVal s 0=n) (h31 : regVal s 31=L) (hf : 2*(n+L+2)<2^w) :
    ∃ t k,Runs code s t k ∧ k≤12*Nat.log 2 (n+L+2)+40 ∧
      regVal t 15=Nat.log 2 (n+L+2)+1 ∧
      regVal t 14=regVal s 14 ∧ regVal t 12=regVal s 12 ∧
      (∀ r∈[(0 : Reg),1,16,17,18,19,20,21,24,25,26,27,28,29,30,31],
        regVal t r=regVal s r) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let u := execBlock save s
  have hu : Runs (block save) s u 5 := block_runs _ _
  have hu0 : regVal u 0=n := h0
  have hu31 : regVal u 31=L := h31
  have hu22 : regVal u 22=regVal s 14 := rfl
  have hu23 : regVal u 23=regVal s 12 := rfl
  have hs : Safe w arg (regVal u) := by
    simp [arg,Safe,Arith.result,Arith.update,Arith.dst,natEval,hu0,hu31,
      show n+L<2^w by omega,show 2<2^w by omega,show n+L+2<2^w by omega]
  obtain ⟨v,hv,hvr,hvm,hvb⟩ := block_refines arg u hs
  have hv13 : RV v rJ=n+L+2 := by
    change regVal v 13=_
    rw [hvr]; simp [arg,calculate,Arith.result,Arith.update,Arith.dst,natEval,hu0,hu31]
  obtain ⟨q,hq,hq11,_,_,_,hqreg,hqm,hqb⟩ := normalize_runs (by omega) hf hv13
  have hq11' : regVal q 11=Nat.log2 (n+L+2) := hq11
  have hq22 : regVal q 22=regVal s 14 := by
    change RV q 22=_
    rw [hqreg 22 (by decide) (by decide) (by decide) (by decide) (by decide)]
    change regVal v 22=_
    rw [hvr]; simpa [arg,calculate,Arith.update,Arith.dst] using hu22
  have hq23 : regVal q 23=regVal s 12 := by
    change RV q 23=_
    rw [hqreg 23 (by decide) (by decide) (by decide) (by decide) (by decide)]
    change regVal v 23=_
    rw [hvr]; simpa [arg,calculate,Arith.update,Arith.dst] using hu23
  let a := (Instr.imm 7 1).exec q
  have ha7 : regVal a 7=1 := by change (encode w 1).val=_; exact encode_exact _ _ (by omega)
  have ha11 : regVal a 11=Nat.log2 (n+L+2) := hq11'
  let b := (Instr.bin .add 15 11 7).exec a
  have hb15 : regVal b 15=Nat.log2 (n+L+2)+1 := by
    change (CleanRAMArithmetic.add (a.get 11) (a.get 7)).val=_
    have hlog := Nat.log_le_self 2 (n+L+2)
    rw [←Nat.log2_eq_log_two] at hlog
    rw [add_exact _ _ (by change regVal a 11+regVal a 7<2^w; rw [ha11,ha7]; omega)]
    change regVal a 11+regVal a 7=_
    rw [ha11,ha7]
  let t := execBlock ([.mov 14 22,.mov 12 23] : List Instr) b
  have ht : Runs (block finish) q t 9 := block_runs _ _
  have hrun : Runs code s t (1+5+(1+7+(1+(1+(2*entryInit.length+1)+(12*Nat.log2 (n+L+2)+1))+9))) :=
    Runs.seq hu (Runs.seq hv (Runs.seq hq ht))
  refine ⟨t,_,hrun,?_,?_,hq22,hq23,?_,hqm.trans hvm,hqb.trans hvb⟩
  · rw [entryInit_length,Nat.log2_eq_log_two]
    omega
  · change regVal b 15=_
    rw [hb15,Nat.log2_eq_log_two]
  · intro r hr
    have hne (j : Reg) (hj : j∈[(6 : Reg),7,11,12,13,14,15,22,23]) : r≠j := by
      intro h
      subst j
      simp at hj hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
    have hp : regVal q r=regVal v r :=
      hqreg r (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
        (hne _ (by decide)) (hne _ (by decide))
    have hv' : regVal v r=regVal u r := congrArg Fin.val (run_frame hv (by
      simp [arg,block,preserves,preservesInstr,Arith.instr,hne 13 (by decide),hne 7 (by decide)]))
    have hu' : regVal u r=regVal s r := congrArg Fin.val (run_frame hu (by
      simp [save,block,preserves,preservesInstr,hne 22 (by decide),hne 23 (by decide)]))
    have ht' : regVal t r=regVal q r := congrArg Fin.val (run_frame ht (by
      simp [finish,block,preserves,preservesInstr,hne 7 (by decide),hne 15 (by decide),
        hne 14 (by decide),hne 12 (by decide)]))
    exact ht'.trans (hp.trans (hv'.trans hu'))

#print axioms log_bound_runs
end AssemblyP1.CleanRAMLargeLogBound
