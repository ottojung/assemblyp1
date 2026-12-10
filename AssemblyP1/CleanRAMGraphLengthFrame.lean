import AssemblyP1.CleanRAMGraphConnected
import AssemblyP1.CleanRAMRegisterFrame

/-! A kernel-checked syntactic register-frame decision for the
concrete graph program. Register 15 carries the original read length. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphLengthFrame
open CleanRAMMachine CleanRAMRegisterFrame

def instrDec (r : Reg) (i : Instr) : Decidable (preservesInstr r i) := by
  cases i <;> unfold preservesInstr <;> infer_instance

def codeDec (r : Reg) : (c : Code) → Decidable (preserves r c)
  | .skip => isTrue trivial
  | .prim i => instrDec r i
  | .seq a b => by
      change Decidable (preserves r a ∧ preserves r b)
      letI := codeDec r a
      letI := codeDec r b
      infer_instance
  | .branch _ a b => by
      change Decidable (preserves r a ∧ preserves r b)
      letI := codeDec r a
      letI := codeDec r b
      infer_instance
  | .loop _ b => codeDec r b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
theorem graph_preserves15 : preserves 15 CleanRAMGraphConnected.code := by
  let _ := codeDec 15 CleanRAMGraphConnected.code
  decide

#print axioms graph_preserves15
end AssemblyP1.CleanRAMGraphLengthFrame
