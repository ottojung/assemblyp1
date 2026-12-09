import AssemblyP1.CleanRAMArrayWrite
import AssemblyP1.CleanRAMRegisterFrame

/-!
Fixed RAM code block for one genuine stack push step (issue #506, clean
operational gate).

The block is explicit: compute `base + sp`, store a value there, then
increment the stack pointer. It models a push into a flat stack region in
memory; the residual/edge memory is left untouched by the write-frame fact.
No arbitrary source computation is packaged as a machine instruction.
-/
set_option autoImplicit false

namespace AssemblyP1.CleanStackEulerRAM

open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMArrayWrite CleanRAMRegisterFrame

/-- Fixed push block: write `value` to `base + sp`, then `sp := sp + 1`.
Registers: 0=base, 1=sp/index, 2=value, 5=address scratch, 6=constant 1. -/
def pushCode : List Instr :=
  CleanRAMArrayWrite.writeCode ++ [.bin .add 1 1 6]

theorem writeCode_preserves_base :
    preserves 0 (block CleanRAMArrayWrite.writeCode) := by
  have h : (0 : Reg) ≠ 5 := by decide
  simp [block, preserves, preservesInstr, CleanRAMArrayWrite.writeCode,
    CleanRAMArrayWrite.addrCode, h]

theorem writeCode_preserves_sp :
    preserves 1 (block CleanRAMArrayWrite.writeCode) := by
  have h : (1 : Reg) ≠ 5 := by decide
  simp [block, preserves, preservesInstr, CleanRAMArrayWrite.writeCode,
    CleanRAMArrayWrite.addrCode, h]

theorem writeCode_preserves_value :
    preserves 2 (block CleanRAMArrayWrite.writeCode) := by
  have h : (2 : Reg) ≠ 5 := by decide
  simp [block, preserves, preservesInstr, CleanRAMArrayWrite.writeCode,
    CleanRAMArrayWrite.addrCode, h]

theorem writeCode_preserves_one :
    preserves 6 (block CleanRAMArrayWrite.writeCode) := by
  have h : (6 : Reg) ≠ 5 := by decide
  simp [block, preserves, preservesInstr, CleanRAMArrayWrite.writeCode,
    CleanRAMArrayWrite.addrCode, h]

theorem push_runs {w : ℕ} (s : State w) (base sp value : ℕ)
    (hwAddr : base + sp < 2 ^ w)
    (hwSp : sp + 1 < 2 ^ w)
    (h0 : regVal s 0 = base) (h1 : regVal s 1 = sp)
    (h2 : regVal s 2 = value) (h6 : regVal s 6 = 1) :
    ∃ t, Runs (block pushCode) s t 7 ∧
      regVal t 1 = sp + 1 ∧
      t.mem (encode w (base + sp)) = encode w value ∧
      (∀ a, a ≠ encode w (base + sp) → t.mem a = s.mem a) ∧
      regVal t 0 = base ∧ regVal t 2 = value ∧ regVal t 6 = 1 ∧
      t.bits = s.bits := by
  let u := execBlock CleanRAMArrayWrite.writeCode s
  let t := execBlock pushCode s
  have hrun : Runs (block pushCode) s t 7 := by
    simpa [t, pushCode, CleanRAMArrayWrite.writeCode, CleanRAMArrayWrite.addrCode] using
      (block_runs pushCode s)
  have huRun : Runs (block CleanRAMArrayWrite.writeCode) s u 5 := by
    simpa [u, CleanRAMArrayWrite.writeCode, CleanRAMArrayWrite.addrCode] using
      (block_runs CleanRAMArrayWrite.writeCode s)
  have hu0 : regVal u 0 = base := by
    have hfr := run_frame huRun writeCode_preserves_base
    have heq : regVal u 0 = regVal s 0 := congrArg Fin.val hfr
    rw [heq, h0]
  have hu1 : regVal u 1 = sp := by
    have hfr := run_frame huRun writeCode_preserves_sp
    have heq : regVal u 1 = regVal s 1 := congrArg Fin.val hfr
    rw [heq, h1]
  have hu2 : regVal u 2 = value := by
    have hfr := run_frame huRun writeCode_preserves_value
    have heq : regVal u 2 = regVal s 2 := congrArg Fin.val hfr
    rw [heq, h2]
  have hu6 : regVal u 6 = 1 := by
    have hfr := run_frame huRun writeCode_preserves_one
    have heq : regVal u 6 = regVal s 6 := congrArg Fin.val hfr
    rw [heq, h6]
  have haddr : (execBlock CleanRAMArrayWrite.addrCode s).get 5 =
      encode w (base + sp) := by
    apply Fin.ext
    have h5 : regVal (execBlock CleanRAMArrayWrite.addrCode s) 5 = base + sp := by
      change (CleanRAMArithmetic.add (s.get 0) (s.get 1)).val = base + sp
      rw [add_exact _ _ (by
        change regVal s 0 + regVal s 1 < 2 ^ w
        rw [h0, h1]
        exact hwAddr)]
      change regVal s 0 + regVal s 1 = base + sp
      rw [h0, h1]
    exact h5.trans (encode_exact _ _ hwAddr).symm
  have hv : (execBlock CleanRAMArrayWrite.addrCode s).get 2 = encode w value := by
    apply Fin.ext
    have h2' : regVal (execBlock CleanRAMArrayWrite.addrCode s) 2 = value := by
      change regVal (s.put 5 (Bin.add.eval (s.get 0) (s.get 1))) 2 = value
      rw [at_put_other _ _ _ _ (by decide)]
      exact h2
    exact h2'.trans (encode_exact _ _ (by
      rw [← h2]
      exact (s.get 2).isLt)).symm
  have huMem : u.mem (encode w (base + sp)) = encode w value := by
    show (execBlock CleanRAMArrayWrite.writeCode s).mem (encode w (base + sp)) =
      encode w value
    change (State.write (execBlock CleanRAMArrayWrite.addrCode s)
        ((execBlock CleanRAMArrayWrite.addrCode s).get 5)
        ((execBlock CleanRAMArrayWrite.addrCode s).get 2)).mem
        (encode w (base + sp)) = encode w value
    simp [State.write, haddr, hv]
  have huFrame : ∀ a, a ≠ encode w (base + sp) → u.mem a = s.mem a := by
    intro a ha
    show (execBlock CleanRAMArrayWrite.writeCode s).mem a = s.mem a
    change (State.write (execBlock CleanRAMArrayWrite.addrCode s)
        ((execBlock CleanRAMArrayWrite.addrCode s).get 5)
        ((execBlock CleanRAMArrayWrite.addrCode s).get 2)).mem a = s.mem a
    rw [mem_write_other _ _ _ _ (by rwa [haddr])]
    rfl
  have huBits : u.bits = s.bits := rfl
  have ht_eq : t = (Instr.bin .add 1 1 6).exec u := by
    simp [t, u, pushCode, execBlock, List.foldl_append]
  have hmem : t.mem (encode w (base + sp)) = encode w value := by
    rw [ht_eq]
    show ((Instr.bin .add 1 1 6).exec u).mem (encode w (base + sp)) = encode w value
    simp only [Instr.exec, State.put]
    exact huMem
  have hframe : ∀ a, a ≠ encode w (base + sp) → t.mem a = s.mem a := by
    intro a ha
    rw [ht_eq]
    show ((Instr.bin .add 1 1 6).exec u).mem a = s.mem a
    simp only [Instr.exec, State.put]
    exact huFrame a ha
  have hinc : regVal t 1 = sp + 1 := by
    rw [ht_eq]
    change (CleanRAMArithmetic.add (u.get 1) (u.get 6)).val = sp + 1
    rw [add_exact _ _ (by
      change regVal u 1 + regVal u 6 < 2 ^ w
      rw [hu1, hu6]
      exact hwSp)]
    change regVal u 1 + regVal u 6 = sp + 1
    rw [hu1, hu6]
  have ht0 : regVal t 0 = base := by
    rw [ht_eq]
    show regVal ((Instr.bin .add 1 1 6).exec u) 0 = base
    have h : ((Instr.bin .add 1 1 6).exec u).get 0 = u.get 0 := by
      apply instr_frame
      show (0 : Reg) ≠ (1 : Reg)
      decide
    have heq : regVal ((Instr.bin .add 1 1 6).exec u) 0 = regVal u 0 :=
      congrArg Fin.val h
    rw [heq, hu0]
  have ht2 : regVal t 2 = value := by
    rw [ht_eq]
    show regVal ((Instr.bin .add 1 1 6).exec u) 2 = value
    have h : ((Instr.bin .add 1 1 6).exec u).get 2 = u.get 2 := by
      apply instr_frame
      show (2 : Reg) ≠ (1 : Reg)
      decide
    have heq : regVal ((Instr.bin .add 1 1 6).exec u) 2 = regVal u 2 :=
      congrArg Fin.val h
    rw [heq, hu2]
  have ht6 : regVal t 6 = 1 := by
    rw [ht_eq]
    show regVal ((Instr.bin .add 1 1 6).exec u) 6 = 1
    have h : ((Instr.bin .add 1 1 6).exec u).get 6 = u.get 6 := by
      apply instr_frame
      show (6 : Reg) ≠ (1 : Reg)
      decide
    have heq : regVal ((Instr.bin .add 1 1 6).exec u) 6 = regVal u 6 :=
      congrArg Fin.val h
    rw [heq, hu6]
  have hbits : t.bits = s.bits := by
    rw [ht_eq]
    show ((Instr.bin .add 1 1 6).exec u).bits = s.bits
    simp only [Instr.exec, State.put]
    exact huBits
  exact ⟨t, hrun, hinc, hmem, hframe, ht0, ht2, ht6, hbits⟩

/-- Fixed pop block: `sp := sp - 1`, compute `base + sp`, then load that
cell into register 2. Registers: 0=base, 1=sp/index, 2=loaded value,
5=address scratch, 6=constant 1. Register 31 (driver scratch base) is
never written. -/
def popCode : List Instr :=
  [.bin .sub 1 1 6] ++ CleanRAMArrayWrite.addrCode ++ [.load 2 5]

/-- One genuine pop step: the block runs in 7 machine steps, decrements the
stack pointer, loads the cell it now points at, leaves memory unchanged, and
preserves the base, constant and register 31. -/
theorem pop_runs {w : ℕ} (s : State w) (base sp : ℕ)
    (_hsp : 0 < sp)
    (hwAddr : base + (sp - 1) < 2 ^ w)
    (h0 : regVal s 0 = base) (h1 : regVal s 1 = sp)
    (h6 : regVal s 6 = 1) :
    ∃ t, Runs (block popCode) s t 7 ∧
      regVal t 1 = sp - 1 ∧
      regVal t 2 = (s.mem (encode w (base + (sp - 1)))).val ∧
      t.mem = s.mem ∧
      regVal t 0 = base ∧ regVal t 6 = 1 ∧
      regVal t 31 = regVal s 31 ∧
      t.bits = s.bits := by
  let u0 := execBlock [.bin .sub 1 1 6] s
  let u := execBlock CleanRAMArrayWrite.addrCode u0
  let t := execBlock popCode s
  have hrun : Runs (block popCode) s t 7 := by
    simpa [t, popCode, CleanRAMArrayWrite.addrCode] using (block_runs popCode s)
  have hu0_1 : regVal u0 1 = sp - 1 := by
    change (CleanRAMArithmetic.sub (s.get 1) (s.get 6)).val = sp - 1
    rw [sub_exact]
    change regVal s 1 - regVal s 6 = sp - 1
    rw [h1, h6]
  have hu0_0 : regVal u0 0 = base := by
    change regVal (s.put 1 (Bin.sub.eval (s.get 1) (s.get 6))) 0 = base
    rw [at_put_other _ _ _ _ (by decide)]
    exact h0
  have hu0_6 : regVal u0 6 = 1 := by
    change regVal (s.put 1 (Bin.sub.eval (s.get 1) (s.get 6))) 6 = 1
    rw [at_put_other _ _ _ _ (by decide)]
    exact h6
  have hu_1 : regVal u 1 = sp - 1 := by
    change regVal (u0.put 5 (Bin.add.eval (u0.get 0) (u0.get 1))) 1 = sp - 1
    rw [at_put_other _ _ _ _ (by decide)]
    exact hu0_1
  have hu_5 : regVal u 5 = base + (sp - 1) := by
    change (CleanRAMArithmetic.add (u0.get 0) (u0.get 1)).val = _
    rw [add_exact _ _ (by
      change regVal u0 0 + regVal u0 1 < 2 ^ w
      rw [hu0_0, hu0_1]
      exact hwAddr)]
    change regVal u0 0 + regVal u0 1 = _
    rw [hu0_0, hu0_1]
  have haddr : u.get 5 = encode w (base + (sp - 1)) :=
    Fin.ext (hu_5.trans (encode_exact _ _ hwAddr).symm)
  have ht_eq : t = (Instr.load 2 5).exec u := by
    simp [t, u, u0, popCode, execBlock, List.foldl_append]
  have hval : regVal t 2 = (s.mem (encode w (base + (sp - 1)))).val := by
    rw [ht_eq]
    change (u.mem (u.get 5)).val = _
    rw [haddr]
    rfl
  have hmem : t.mem = s.mem := by
    rw [ht_eq]
    rfl
  have hsp1 : regVal t 1 = sp - 1 := by
    rw [ht_eq]
    change regVal (u.put 2 (u.mem (u.get 5))) 1 = sp - 1
    rw [at_put_other _ _ _ _ (by decide)]
    exact hu_1
  have ht0 : regVal t 0 = base := by
    rw [ht_eq]
    change regVal (u.put 2 (u.mem (u.get 5))) 0 = base
    rw [at_put_other _ _ _ _ (by decide)]
    change regVal (u0.put 5 (Bin.add.eval (u0.get 0) (u0.get 1))) 0 = base
    rw [at_put_other _ _ _ _ (by decide)]
    exact hu0_0
  have ht6 : regVal t 6 = 1 := by
    rw [ht_eq]
    change regVal (u.put 2 (u.mem (u.get 5))) 6 = 1
    rw [at_put_other _ _ _ _ (by decide)]
    change regVal (u0.put 5 (Bin.add.eval (u0.get 0) (u0.get 1))) 6 = 1
    rw [at_put_other _ _ _ _ (by decide)]
    exact hu0_6
  have h31 : regVal t 31 = regVal s 31 := by
    rw [ht_eq]
    change regVal (u.put 2 (u.mem (u.get 5))) 31 = regVal s 31
    rw [at_put_other _ _ _ _ (by decide)]
    change regVal (u0.put 5 (Bin.add.eval (u0.get 0) (u0.get 1))) 31 = regVal s 31
    rw [at_put_other _ _ _ _ (by decide)]
    change regVal (s.put 1 (Bin.sub.eval (s.get 1) (s.get 6))) 31 = regVal s 31
    rw [at_put_other _ _ _ _ (by decide)]
  have hbits : t.bits = s.bits := by
    rw [ht_eq]
    rfl
  exact ⟨t, hrun, hsp1, hval, hmem, ht0, ht6, h31, hbits⟩

#print axioms push_runs
#print axioms pop_runs
end AssemblyP1.CleanStackEulerRAM
