import AssemblyP1.CleanStackEulerRAM

/-!
Fixed RAM code for one Euler backtrack-emit step (issue #506, clean
operational gate).

The step pops the edge on top of the edge stack (the integrated `popCode`
block of `CleanStackEulerRAM`), writes that edge ID to the output memory at
the output pointer, and advances the output pointer.  It is the machine-level
counterpart of the `stepCons_stuck_cons` branch of `CleanStackEuler`:
`outRev := e₀ :: outRev`.

Registers: 0 = edge-stack base, 1 = edge-stack pointer (persistent),
2 = loaded edge ID, 5 = address scratch, 6 = constant 1, 7 = output base
input, 8 = output pointer input, 9 = output base (persistent), 10 = output
pointer (persistent), 11 = edge value, 12 = output address scratch,
31 = controller spill base.  Register 31 is never written by this block.

No statistical model, estimator or manuscript content is involved.
-/
set_option autoImplicit false

namespace AssemblyP1.CleanEulerStepRAM

open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMArrayWrite CleanRAMRegisterFrame

/-- Pop the edge stack, write the popped edge to output memory, advance the
output pointer.  The stack base/pointer stay in registers 0/1; the output
base/pointer live in registers 9/10. -/
def emitCode : List Instr :=
  CleanStackEulerRAM.popCode ++ [.mov 11 2, .mov 9 7, .mov 10 8] ++
    [.bin .add 12 9 10, .store 12 11] ++ [.bin .add 10 10 6]

/-- The pop block never writes registers 7, 8 or 31. -/
theorem pop_preserves (r : Reg) (h : r = 7 ∨ r = 8 ∨ r = 31) :
    preserves r (block CleanStackEulerRAM.popCode) := by
  rcases h with rfl | rfl | rfl <;>
    simp [CleanStackEulerRAM.popCode, CleanRAMArrayWrite.addrCode,
      block, preserves, preservesInstr]

/-- One Euler backtrack-emit step with separate persistent pointers: pop the
top edge, store it at the output pointer held in register 10, increment that
pointer.  Registers 0/1 still hold the stack base and the (decremented)
stack pointer.  The block runs in exactly 19 charged steps (9 instructions),
writes only the output cell, and preserves register 31. -/
theorem emit_runs {w : ℕ} (s : State w) (stackBase sp outBase outPtr : ℕ)
  (_hsp : 0 < sp)
  (hwStack : stackBase + (sp - 1) < 2 ^ w)
  (hwOut : outBase + outPtr < 2 ^ w)
  (hwOutSucc : outPtr + 1 < 2 ^ w)
  (h0 : regVal s 0 = stackBase) (h1 : regVal s 1 = sp)
  (h6 : regVal s 6 = 1) (h7 : regVal s 7 = outBase)
  (h8 : regVal s 8 = outPtr) :
  ∃ t, Runs (block emitCode) s t 19 ∧
    regVal t 0 = stackBase ∧
    regVal t 1 = sp - 1 ∧
    regVal t 9 = outBase ∧
    regVal t 10 = outPtr + 1 ∧
    t.mem (encode w (outBase + outPtr)) =
      s.mem (encode w (stackBase + (sp - 1))) ∧
    (∀ a, a ≠ encode w (outBase + outPtr) → t.mem a = s.mem a) ∧
    regVal t 6 = 1 ∧
    regVal t 31 = regVal s 31 ∧ t.bits = s.bits := by
  -- The pop prefix.
  let u0 := execBlock [.bin .sub 1 1 6] s
  let u := execBlock CleanRAMArrayWrite.addrCode u0
  let p := execBlock CleanStackEulerRAM.popCode s
  have hp_1 : regVal p 1 = sp - 1 := by
    change (CleanRAMArithmetic.sub (s.get 1) (s.get 6)).val = sp - 1
    rw [sub_exact]
    change regVal s 1 - regVal s 6 = sp - 1
    rw [h1, h6]
  have hu0_0 : regVal u0 0 = stackBase := by
    change regVal (s.put 1 (Bin.sub.eval (s.get 1) (s.get 6))) 0 = stackBase
    rw [at_put_other _ _ _ _ (by decide)]
    exact h0
  have hu_5 : regVal u 5 = stackBase + (sp - 1) := by
    change (CleanRAMArithmetic.add (u0.get 0) (u0.get 1)).val = _
    rw [add_exact _ _ (by
      change regVal u0 0 + regVal u0 1 < 2 ^ w
      rw [hu0_0]
      have h1' : regVal u0 1 = sp - 1 := by
        change (CleanRAMArithmetic.sub (s.get 1) (s.get 6)).val = sp - 1
        rw [sub_exact]
        change regVal s 1 - regVal s 6 = sp - 1
        rw [h1, h6]
      rw [h1']
      exact hwStack)]
    change regVal u0 0 + regVal u0 1 = _
    rw [hu0_0]
    have h1' : regVal u0 1 = sp - 1 := by
      change (CleanRAMArithmetic.sub (s.get 1) (s.get 6)).val = sp - 1
      rw [sub_exact]
      change regVal s 1 - regVal s 6 = sp - 1
      rw [h1, h6]
    rw [h1']
  have hp_2 : regVal p 2 = (s.mem (encode w (stackBase + (sp - 1)))).val := by
    change (u.mem (u.get 5)).val = _
    have haddr : u.get 5 = encode w (stackBase + (sp - 1)) :=
      Fin.ext (hu_5.trans (encode_exact _ _ hwStack).symm)
    rw [haddr]
    rfl
  have hp_mem : p.mem = s.mem := by
    change (u.put 2 (u.mem (u.get 5))).mem = s.mem
    rfl
  have hp_0 : regVal p 0 = stackBase := by
    change regVal (u.put 2 (u.mem (u.get 5))) 0 = stackBase
    rw [at_put_other _ _ _ _ (by decide)]
    change regVal (u0.put 5 (Bin.add.eval (u0.get 0) (u0.get 1))) 0 = stackBase
    rw [at_put_other _ _ _ _ (by decide)]
    exact hu0_0
  have hp_6 : regVal p 6 = 1 := by
    change regVal (u.put 2 (u.mem (u.get 5))) 6 = 1
    rw [at_put_other _ _ _ _ (by decide)]
    change regVal (u0.put 5 (Bin.add.eval (u0.get 0) (u0.get 1))) 6 = 1
    rw [at_put_other _ _ _ _ (by decide)]
    change regVal (s.put 1 (Bin.sub.eval (s.get 1) (s.get 6))) 6 = 1
    rw [at_put_other _ _ _ _ (by decide)]
    exact h6
  have hp_31 : regVal p 31 = regVal s 31 := by
    have hfr := run_frame (block_runs CleanStackEulerRAM.popCode s)
      (pop_preserves 31 (Or.inr (Or.inr rfl)))
    exact congrArg Fin.val hfr
  have hp_7 : regVal p 7 = outBase :=
    (congrArg Fin.val (run_frame (block_runs CleanStackEulerRAM.popCode s)
      (pop_preserves 7 (Or.inl rfl)))).trans h7
  have hp_8 : regVal p 8 = outPtr :=
    (congrArg Fin.val (run_frame (block_runs CleanStackEulerRAM.popCode s)
      (pop_preserves 8 (Or.inr (Or.inl rfl))))).trans h8
  have hp_bits : p.bits = s.bits := rfl
  -- Separate persistent pointers: 0/1 remain the stack base/pointer;
  -- 9/10 are the output base/pointer.
  let moveCode : List Instr := [.mov 11 2, .mov 9 7, .mov 10 8]
  let q := execBlock moveCode p
  have hq_0 : regVal q 0 = stackBase := by
    have hfr := run_frame (block_runs moveCode p) (r := 0) (by
      simp [moveCode, block, preserves, preservesInstr])
    exact (congrArg Fin.val hfr).trans hp_0
  have hq_1 : regVal q 1 = sp - 1 := by
    have hfr := run_frame (block_runs moveCode p) (r := 1) (by
      simp [moveCode, block, preserves, preservesInstr])
    exact (congrArg Fin.val hfr).trans hp_1
  have hq_6 : regVal q 6 = 1 := by
    have hfr := run_frame (block_runs moveCode p) (r := 6) (by
      simp [moveCode, block, preserves, preservesInstr])
    exact (congrArg Fin.val hfr).trans hp_6
  have hq_31 : regVal q 31 = regVal s 31 := by
    have hfr := run_frame (block_runs moveCode p) (r := 31) (by
      simp [moveCode, block, preserves, preservesInstr])
    exact (congrArg Fin.val hfr).trans hp_31
  have hq_11 : regVal q 11 = (s.mem (encode w (stackBase + (sp - 1)))).val := by
    have e : q = ((p.put 11 (p.get 2)).put 9 (p.get 7)).put 10 (p.get 8) := rfl
    rw [e, at_put_other _ _ _ _ (by decide), at_put_other _ _ _ _ (by decide),
      at_put_same]
    exact hp_2
  have hq_9 : regVal q 9 = outBase := by
    have e : q = ((p.put 11 (p.get 2)).put 9 (p.get 7)).put 10 (p.get 8) := rfl
    rw [e, at_put_other _ _ _ _ (by decide), at_put_same]
    exact hp_7
  have hq_10 : regVal q 10 = outPtr := by
    have e : q = ((p.put 11 (p.get 2)).put 9 (p.get 7)).put 10 (p.get 8) := rfl
    rw [e, at_put_same]
    exact hp_8
  have hq_mem : q.mem = p.mem := rfl
  have hq_bits : q.bits = p.bits := rfl
  -- Address computation for the output cell.
  let a := execBlock [.bin .add 12 9 10] q
  have ha_12 : regVal a 12 = outBase + outPtr := by
    change (CleanRAMArithmetic.add (q.get 9) (q.get 10)).val = _
    rw [add_exact _ _ (by
      change regVal q 9 + regVal q 10 < 2 ^ w
      rw [hq_9, hq_10]
      exact hwOut)]
    change regVal q 9 + regVal q 10 = _
    rw [hq_9, hq_10]
  have ha_11 : regVal a 11 = (s.mem (encode w (stackBase + (sp - 1)))).val := by
    change regVal (q.put 12 (Bin.add.eval (q.get 9) (q.get 10))) 11 = _
    rw [at_put_other _ _ _ _ (by decide)]
    exact hq_11
  have ha_0 : regVal a 0 = stackBase := by
    change regVal (q.put 12 (Bin.add.eval (q.get 9) (q.get 10))) 0 = _
    rw [at_put_other _ _ _ _ (by decide)]
    exact hq_0
  have ha_1 : regVal a 1 = sp - 1 := by
    change regVal (q.put 12 (Bin.add.eval (q.get 9) (q.get 10))) 1 = _
    rw [at_put_other _ _ _ _ (by decide)]
    exact hq_1
  have ha_9 : regVal a 9 = outBase := by
    change regVal (q.put 12 (Bin.add.eval (q.get 9) (q.get 10))) 9 = _
    rw [at_put_other _ _ _ _ (by decide)]
    exact hq_9
  have ha_10 : regVal a 10 = outPtr := by
    change regVal (q.put 12 (Bin.add.eval (q.get 9) (q.get 10))) 10 = _
    rw [at_put_other _ _ _ _ (by decide)]
    exact hq_10
  have ha_6 : regVal a 6 = 1 := by
    change regVal (q.put 12 (Bin.add.eval (q.get 9) (q.get 10))) 6 = _
    rw [at_put_other _ _ _ _ (by decide)]
    exact hq_6
  have ha_31 : regVal a 31 = regVal s 31 := by
    change regVal (q.put 12 (Bin.add.eval (q.get 9) (q.get 10))) 31 = _
    rw [at_put_other _ _ _ _ (by decide)]
    exact hq_31
  have haddr : a.get 12 = encode w (outBase + outPtr) :=
    Fin.ext (ha_12.trans (encode_exact _ _ hwOut).symm)
  have hval : a.get 11 = s.mem (encode w (stackBase + (sp - 1))) := by
    apply Fin.ext
    exact ha_11
  -- The output store.
  let b := (Instr.store 12 11).exec a
  have hb_mem : b.mem (encode w (outBase + outPtr)) =
      s.mem (encode w (stackBase + (sp - 1))) := by
    change (State.write a (a.get 12) (a.get 11)).mem
      (encode w (outBase + outPtr)) = _
    simp [State.write, haddr, hval]
  have hb_frame : ∀ x, x ≠ encode w (outBase + outPtr) → b.mem x = s.mem x := by
    intro x hx
    change (State.write a (a.get 12) (a.get 11)).mem x = s.mem x
    rw [mem_write_other _ _ _ _ (by rwa [haddr])]
    rw [show a.mem = q.mem from rfl, hq_mem, hp_mem]
  have hb_0 : regVal b 0 = stackBase :=
    (congrArg Fin.val (instr_frame 0 (.store 12 11) a (by simp [preservesInstr]))).trans ha_0
  have hb_1 : regVal b 1 = sp - 1 :=
    (congrArg Fin.val (instr_frame 1 (.store 12 11) a (by simp [preservesInstr]))).trans ha_1
  have hb_9 : regVal b 9 = outBase :=
    (congrArg Fin.val (instr_frame 9 (.store 12 11) a (by simp [preservesInstr]))).trans ha_9
  have hb_10 : regVal b 10 = outPtr :=
    (congrArg Fin.val (instr_frame 10 (.store 12 11) a (by simp [preservesInstr]))).trans ha_10
  have hb_6 : regVal b 6 = 1 :=
    (congrArg Fin.val (instr_frame 6 (.store 12 11) a (by simp [preservesInstr]))).trans ha_6
  have hb_31 : regVal b 31 = regVal s 31 :=
    (congrArg Fin.val (instr_frame 31 (.store 12 11) a (by simp [preservesInstr]))).trans ha_31
  have hb_bits : b.bits = s.bits := by
    change a.bits = s.bits
    rw [show a.bits = q.bits from rfl, hq_bits, hp_bits]
  -- Increment the persistent output pointer.
  let t := (Instr.bin .add 10 10 6).exec b
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [t, b, a, q, moveCode, p, u, u0, emitCode,
      CleanRAMArrayWrite.addrCode, CleanStackEulerRAM.popCode,
      execBlock, List.foldl_append] using (block_runs emitCode s)
  · change regVal (b.put 10 (Bin.add.eval (b.get 10) (b.get 6))) 0 = stackBase
    rw [at_put_other _ _ _ _ (by decide)]
    exact hb_0
  · change regVal (b.put 10 (Bin.add.eval (b.get 10) (b.get 6))) 1 = sp - 1
    rw [at_put_other _ _ _ _ (by decide)]
    exact hb_1
  · change regVal (b.put 10 (Bin.add.eval (b.get 10) (b.get 6))) 9 = outBase
    rw [at_put_other _ _ _ _ (by decide)]
    exact hb_9
  · change (CleanRAMArithmetic.add (b.get 10) (b.get 6)).val = outPtr + 1
    rw [add_exact _ _ (by
      change regVal b 10 + regVal b 6 < 2 ^ w
      rw [hb_10, hb_6]
      exact hwOutSucc)]
    change regVal b 10 + regVal b 6 = outPtr + 1
    rw [hb_10, hb_6]
  · change (b.put 10 (Bin.add.eval (b.get 10) (b.get 6))).mem
      (encode w (outBase + outPtr)) = _
    rw [show (b.put 10 (Bin.add.eval (b.get 10) (b.get 6))).mem = b.mem from rfl]
    exact hb_mem
  · intro x hx
    change (b.put 10 (Bin.add.eval (b.get 10) (b.get 6))).mem x = s.mem x
    rw [show (b.put 10 (Bin.add.eval (b.get 10) (b.get 6))).mem = b.mem from rfl]
    exact hb_frame x hx
  · change regVal (b.put 10 (Bin.add.eval (b.get 10) (b.get 6))) 6 = 1
    rw [at_put_other _ _ _ _ (by decide)]
    exact hb_6
  · change regVal (b.put 10 (Bin.add.eval (b.get 10) (b.get 6))) 31 = regVal s 31
    rw [at_put_other _ _ _ _ (by decide)]
    exact hb_31
  · change (b.put 10 (Bin.add.eval (b.get 10) (b.get 6))).bits = s.bits
    exact hb_bits

#print axioms emit_runs

end AssemblyP1.CleanEulerStepRAM
