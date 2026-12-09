import AssemblyP1.CleanStackEulerRAM

/-!
Fixed RAM code for one Euler backtrack-emit step (issue #506, clean
operational gate).

The step pops the edge on top of the edge stack (the integrated `popCode`
block of `CleanStackEulerRAM`), writes that edge ID to the output memory at
the output pointer, and advances the output pointer.  It is the machine-level
counterpart of the `stepCons_stuck_cons` branch of `CleanStackEuler`:
`outRev := e₀ :: outRev`.

Registers: 0 = edge-stack base, 1 = edge-stack pointer, 2 = loaded edge ID,
5 = address scratch, 6 = constant 1, 7 = output base, 8 = output pointer,
31 = controller spill base.  Register 31 is never written by this block.

No statistical model, estimator or manuscript content is involved.
-/
set_option autoImplicit false

namespace AssemblyP1.CleanEulerStepRAM

open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMArrayWrite CleanRAMRegisterFrame

/-- Pop the edge stack, write the popped edge to output memory, advance the
output pointer. -/
def emitCode : List Instr :=
  CleanStackEulerRAM.popCode ++ [.mov 0 7, .mov 1 8] ++
    CleanRAMArrayWrite.writeCode ++ [.bin .add 1 1 6]

/-- The pop block never writes registers 7, 8 or 31. -/
theorem pop_preserves (r : Reg) (h : r = 7 ∨ r = 8 ∨ r = 31) :
    preserves r (block CleanStackEulerRAM.popCode) := by
  rcases h with rfl | rfl | rfl <;>
    simp [CleanStackEulerRAM.popCode, CleanRAMArrayWrite.addrCode,
      block, preserves, preservesInstr]

/-- One Euler backtrack-emit step: pop the top edge, store it at the output
pointer, increment the pointer.  The block runs in exactly 17 charged steps
(8 instructions), writes only the output cell, and preserves register 31. -/
theorem emit_runs {w : ℕ} (s : State w) (stackBase sp outBase outPtr : ℕ)
  (_hsp : 0 < sp)
  (hwStack : stackBase + (sp - 1) < 2 ^ w)
  (hwOut : outBase + outPtr < 2 ^ w)
  (hwOutSucc : outPtr + 1 < 2 ^ w)
  (h0 : regVal s 0 = stackBase) (h1 : regVal s 1 = sp)
  (h6 : regVal s 6 = 1) (h7 : regVal s 7 = outBase)
  (h8 : regVal s 8 = outPtr) :
  ∃ t, Runs (block emitCode) s t 17 ∧
    regVal t 1 = outPtr + 1 ∧
    t.mem (encode w (outBase + outPtr)) =
      s.mem (encode w (stackBase + (sp - 1))) ∧
    (∀ a, a ≠ encode w (outBase + outPtr) → t.mem a = s.mem a) ∧
    regVal t 0 = outBase ∧ regVal t 6 = 1 ∧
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
  -- The two moves that put the output base/pointer in registers 0/1.
  let q := execBlock [.mov 0 7, .mov 1 8] p
  have hq_0 : regVal q 0 = outBase := by
    have e1 : (q.get 0) = ((Instr.mov 0 7).exec p).get 0 :=
      instr_frame 0 (.mov 1 8) _ (by simp [preservesInstr])
    have e2 : ((Instr.mov 0 7).exec p).get 0 = p.get 7 := get_put_same p 0 (p.get 7)
    exact (congrArg Fin.val e1).trans ((congrArg Fin.val e2).trans hp_7)
  have hq_1 : regVal q 1 = outPtr := by
    have e1 : (q.get 1) = ((Instr.mov 0 7).exec p).get 8 :=
      get_put_same ((Instr.mov 0 7).exec p) 1 (((Instr.mov 0 7).exec p).get 8)
    have e2 : ((Instr.mov 0 7).exec p).get 8 = p.get 8 :=
      instr_frame 8 (.mov 0 7) p (by simp [preservesInstr])
    exact (congrArg Fin.val e1).trans ((congrArg Fin.val e2).trans hp_8)
  have hq_2 : regVal q 2 = (s.mem (encode w (stackBase + (sp - 1)))).val :=
    (congrArg Fin.val (instr_frame 2 (.mov 1 8) _ (by simp [preservesInstr]))).trans
      ((congrArg Fin.val (instr_frame 2 (.mov 0 7) p (by simp [preservesInstr]))).trans
        hp_2)
  have hq_6 : regVal q 6 = 1 :=
    (congrArg Fin.val (instr_frame 6 (.mov 1 8) _ (by simp [preservesInstr]))).trans
      ((congrArg Fin.val (instr_frame 6 (.mov 0 7) p (by simp [preservesInstr]))).trans
        hp_6)
  have hq_31 : regVal q 31 = regVal s 31 :=
    (congrArg Fin.val (instr_frame 31 (.mov 1 8) _ (by simp [preservesInstr]))).trans
      ((congrArg Fin.val (instr_frame 31 (.mov 0 7) p (by simp [preservesInstr]))).trans
        hp_31)
  have hq_mem : q.mem = p.mem := rfl
  have hq_bits : q.bits = p.bits := rfl
  -- The output write.
  let a := execBlock CleanRAMArrayWrite.addrCode q
  have ha_5 : regVal a 5 = outBase + outPtr := by
    change (CleanRAMArithmetic.add (q.get 0) (q.get 1)).val = _
    rw [add_exact _ _ (by
      change regVal q 0 + regVal q 1 < 2 ^ w
      rw [hq_0, hq_1]
      exact hwOut)]
    change regVal q 0 + regVal q 1 = _
    rw [hq_0, hq_1]
  have ha_2 : regVal a 2 = (s.mem (encode w (stackBase + (sp - 1)))).val := by
    change regVal (q.put 5 (Bin.add.eval (q.get 0) (q.get 1))) 2 = _
    rw [at_put_other _ _ _ _ (by decide)]
    exact hq_2
  have haddr : a.get 5 = encode w (outBase + outPtr) :=
    Fin.ext (ha_5.trans (encode_exact _ _ hwOut).symm)
  have hval : a.get 2 = s.mem (encode w (stackBase + (sp - 1))) := by
    apply Fin.ext
    exact ha_2
  let b := execBlock CleanRAMArrayWrite.writeCode q
  have hb_mem : b.mem (encode w (outBase + outPtr)) =
      s.mem (encode w (stackBase + (sp - 1))) := by
    change (State.write a (a.get 5) (a.get 2)).mem (encode w (outBase + outPtr)) = _
    simp [State.write, haddr, hval]
  have hb_frame : ∀ x, x ≠ encode w (outBase + outPtr) → b.mem x = s.mem x := by
    intro x hx
    change (State.write a (a.get 5) (a.get 2)).mem x = s.mem x
    rw [mem_write_other _ _ _ _ (by rwa [haddr])]
    rw [show a.mem = q.mem from rfl, hq_mem, hp_mem]
  have hb_0 : regVal b 0 = outBase := by
    change regVal a 0 = outBase
    change regVal (q.put 5 (Bin.add.eval (q.get 0) (q.get 1))) 0 = outBase
    rw [at_put_other _ _ _ _ (by decide)]
    exact hq_0
  have hb_1 : regVal b 1 = outPtr := by
    change regVal a 1 = outPtr
    change regVal (q.put 5 (Bin.add.eval (q.get 0) (q.get 1))) 1 = outPtr
    rw [at_put_other _ _ _ _ (by decide)]
    exact hq_1
  have hb_6 : regVal b 6 = 1 := by
    change regVal a 6 = 1
    change regVal (q.put 5 (Bin.add.eval (q.get 0) (q.get 1))) 6 = 1
    rw [at_put_other _ _ _ _ (by decide)]
    exact hq_6
  have hb_31 : regVal b 31 = regVal s 31 := by
    change regVal a 31 = regVal s 31
    change regVal (q.put 5 (Bin.add.eval (q.get 0) (q.get 1))) 31 = regVal s 31
    rw [at_put_other _ _ _ _ (by decide)]
    exact hq_31
  have hb_bits : b.bits = s.bits := by
    change a.bits = s.bits
    rw [show a.bits = q.bits from rfl, hq_bits, hp_bits]
  -- Final pointer increment.
  let t := (Instr.bin .add 1 1 6).exec b
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [t, b, a, q, p, u, u0, emitCode, CleanRAMArrayWrite.writeCode,
      CleanRAMArrayWrite.addrCode, CleanStackEulerRAM.popCode,
      execBlock, List.foldl_append] using
      (block_runs emitCode s)
  · change (CleanRAMArithmetic.add (b.get 1) (b.get 6)).val = outPtr + 1
    rw [add_exact _ _ (by
      change regVal b 1 + regVal b 6 < 2 ^ w
      rw [hb_1, hb_6]
      exact hwOutSucc)]
    change regVal b 1 + regVal b 6 = outPtr + 1
    rw [hb_1, hb_6]
  · change (b.put 1 (Bin.add.eval (b.get 1) (b.get 6))).mem
      (encode w (outBase + outPtr)) = _
    rw [show (b.put 1 (Bin.add.eval (b.get 1) (b.get 6))).mem = b.mem from rfl]
    exact hb_mem
  · intro x hx
    change (b.put 1 (Bin.add.eval (b.get 1) (b.get 6))).mem x = s.mem x
    rw [show (b.put 1 (Bin.add.eval (b.get 1) (b.get 6))).mem = b.mem from rfl]
    exact hb_frame x hx
  · change regVal (b.put 1 (Bin.add.eval (b.get 1) (b.get 6))) 0 = outBase
    rw [at_put_other _ _ _ _ (by decide)]
    exact hb_0
  · change regVal (b.put 1 (Bin.add.eval (b.get 1) (b.get 6))) 6 = 1
    rw [at_put_other _ _ _ _ (by decide)]
    exact hb_6
  · change regVal (b.put 1 (Bin.add.eval (b.get 1) (b.get 6))) 31 = regVal s 31
    rw [at_put_other _ _ _ _ (by decide)]
    exact hb_31
  · change (b.put 1 (Bin.add.eval (b.get 1) (b.get 6))).bits = s.bits
    exact hb_bits

#print axioms emit_runs

end AssemblyP1.CleanEulerStepRAM
