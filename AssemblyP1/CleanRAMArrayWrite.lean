import AssemblyP1.CleanRAMMachine
import AssemblyP1.CleanRAMDecode

/-!
Narrow RAM block for indexed memory update: compute `base + index` with
word arithmetic, store a value there, and prove the exact memory effect.
This is the basic primitive behind the dense balance/representative-table
updates in the graph phase. It does not claim a full graph-prep RAM proof.
-/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMArrayWrite
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode

-- Registers: 0=base, 1=index, 2=value, 5=address scratch.
def addrCode : List Instr := [.bin .add 5 0 1]
def writeCode : List Instr := addrCode ++ [.store 5 2]
def readCode : List Instr := addrCode ++ [.load 3 5]

theorem addr_runs {w : ℕ} (s : State w) (base index : ℕ)
    (hw : base + index < 2 ^ w)
    (h0 : regVal s 0 = base) (h1 : regVal s 1 = index) :
    ∃ t, Runs (block addrCode) s t 3 ∧
      regVal t 5 = base + index ∧
      t.mem = s.mem ∧ t.bits = s.bits ∧
      regVal t 0 = base ∧ regVal t 1 = index ∧ regVal t 2 = regVal s 2 := by
  let t := execBlock addrCode s
  have h5 : regVal t 5 = base + index := by
    change (CleanRAMArithmetic.add (s.get 0) (s.get 1)).val = _
    rw [add_exact _ _ (by change regVal s 0 + regVal s 1 < 2 ^ w; rw [h0, h1]; exact hw)]
    change regVal s 0 + regVal s 1 = _
    rw [h0, h1]
  refine ⟨t, block_runs addrCode s, h5, rfl, rfl, ?_, ?_, ?_⟩
  · simpa [addrCode, execBlock, Instr.exec, at_put_other, t] using h0
  · simpa [addrCode, execBlock, Instr.exec, at_put_other, t] using h1
  · change regVal (s.put 5 (Bin.add.eval (s.get 0) (s.get 1))) 2 = regVal s 2
    rw [at_put_other _ _ _ _ (by decide)]

theorem write_runs {w : ℕ} (s : State w) (base index value : ℕ)
    (hw : base + index < 2 ^ w)
    (h0 : regVal s 0 = base) (h1 : regVal s 1 = index) (h2 : regVal s 2 = value) :
    ∃ t, Runs (block writeCode) s t 5 ∧
      t.mem (encode w (base + index)) = encode w value ∧
      (∀ a, a ≠ encode w (base + index) → t.mem a = s.mem a) ∧
      t.bits = s.bits := by
  let t := execBlock writeCode s
  have hrun : Runs (block writeCode) s t 5 := by
    simpa [t, writeCode, addrCode] using block_runs writeCode s
  have haddr : (execBlock addrCode s).get 5 = encode w (base + index) := by
    apply Fin.ext
    have h5 : regVal (execBlock addrCode s) 5 = base + index := by
      change (CleanRAMArithmetic.add (s.get 0) (s.get 1)).val = _
      rw [add_exact _ _ (by change regVal s 0 + regVal s 1 < 2 ^ w; rw [h0, h1]; exact hw)]
      change regVal s 0 + regVal s 1 = _
      rw [h0, h1]
    exact h5.trans (encode_exact _ _ hw).symm
  have hv : (execBlock addrCode s).get 2 = encode w value := by
    apply Fin.ext
    have h2' : regVal (execBlock addrCode s) 2 = value := by
      change regVal (s.put 5 (Bin.add.eval (s.get 0) (s.get 1))) 2 = value
      rw [at_put_other _ _ _ _ (by decide)]
      exact h2
    exact h2'.trans (encode_exact _ _ (by
      rw [← h2]
      exact (s.get 2).isLt)).symm
  refine ⟨t, hrun, ?_, ?_, ?_⟩
  · change (State.write (execBlock addrCode s) ((execBlock addrCode s).get 5)
        ((execBlock addrCode s).get 2)).mem (encode w (base + index)) = encode w value
    simp [State.write, haddr, hv]
  · intro a ha
    change (State.write (execBlock addrCode s) ((execBlock addrCode s).get 5)
        ((execBlock addrCode s).get 2)).mem a = s.mem a
    rw [mem_write_other _ _ _ _ (by rwa [haddr])]
    rfl
  · rfl

theorem read_runs {w : ℕ} (s : State w) (base index : ℕ)
    (hw : base + index < 2 ^ w)
    (h0 : regVal s 0 = base) (h1 : regVal s 1 = index) :
    ∃ t, Runs (block readCode) s t 5 ∧
      t.get 3 = s.mem (encode w (base + index)) ∧
      t.mem = s.mem ∧ t.bits = s.bits ∧
      regVal t 0 = base ∧ regVal t 1 = index := by
  let t := execBlock readCode s
  have hu5 : regVal (execBlock addrCode s) 5 = base + index := by
    change (CleanRAMArithmetic.add (s.get 0) (s.get 1)).val = _
    rw [add_exact _ _ (by change regVal s 0 + regVal s 1 < 2 ^ w; rw [h0, h1]; exact hw)]
    change regVal s 0 + regVal s 1 = _
    rw [h0, h1]
  have hu0 : regVal (execBlock addrCode s) 0 = base := by
    simpa [addrCode, execBlock, Instr.exec, at_put_other] using h0
  have hu1 : regVal (execBlock addrCode s) 1 = index := by
    simpa [addrCode, execBlock, Instr.exec, at_put_other] using h1
  have hrun : Runs (block readCode) s t 5 := by
    simpa [t, readCode, addrCode] using block_runs readCode s
  refine ⟨t, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · have haddr : (execBlock addrCode s).get 5 = encode w (base + index) := by
      apply Fin.ext
      exact hu5.trans (encode_exact _ _ hw).symm
    change (execBlock addrCode s).mem ((execBlock addrCode s).get 5) = s.mem (encode w (base + index))
    rw [haddr]
    rfl
  · simp [t, readCode, execBlock, addrCode, Instr.exec, State.put]
  · simp [t, readCode, execBlock, addrCode, Instr.exec, State.put]
  · simpa [t, readCode, execBlock, addrCode, Instr.exec, at_put_other] using hu0
  · simpa [t, readCode, execBlock, addrCode, Instr.exec, at_put_other] using hu1

#print axioms addr_runs
#print axioms write_runs
#print axioms read_runs
end AssemblyP1.CleanRAMArrayWrite
