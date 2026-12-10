import AssemblyP1.CleanRAMDecode

/-! A refinement lemma for the fixed arithmetic instruction blocks
used in the candidate filters and rounded count calculation. This is
only a proof convenience: every operation is still a RAM instruction. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNumeric
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode

def natEval (op : Bin) (a b : ℕ) : ℕ :=
  match op with
  | .add => a+b
  | .sub => a-b
  | .mul => a*b
  | .div => a/b
  | .mod => a%b
  | .lt => if a<b then 1 else 0
  | .eq => if a=b then 1 else 0

theorem natEval_exact {w : ℕ} (op : Bin) (a b : Word w)
    (hf : natEval op a.val b.val<2^w) :
    (op.eval a b).val=natEval op a.val b.val := by
  cases op
  · exact add_exact _ _ hf
  · exact sub_exact _ _
  · exact mul_exact _ _ hf
  · exact div_exact _ _
  · exact mod_exact _ _
  · exact encode_exact _ _ hf
  · change (encode w (if a=b then 1 else 0)).val=_
    have h : a=b ↔ a.val=b.val := ⟨fun e => congrArg Fin.val e,Fin.ext⟩
    simp only [h]
    exact encode_exact _ _ hf

/-- Only arithmetic instructions, not memory access or arbitrary
source-language expressions. -/
inductive Arith where
  | imm (dst : Reg) (literal : ℕ)
  | bin (op : Bin) (dst lhs rhs : Reg)

def Arith.dst : Arith → Reg
  | .imm d _ => d
  | .bin _ d _ _ => d

def Arith.instr : Arith → Instr
  | .imm d c => .imm d c
  | .bin op d a b => .bin op d a b

def Arith.result (i : Arith) (v : Reg → ℕ) : ℕ :=
  match i with
  | .imm _ c => c
  | .bin op _ a b => natEval op (v a) (v b)

def Arith.update (i : Arith) (v : Reg → ℕ) : Reg → ℕ :=
  Function.update v i.dst (i.result v)

def calculate : List Arith → (Reg → ℕ) → (Reg → ℕ)
  | [],v => v
  | i::is,v => calculate is (i.update v)

def Safe (w : ℕ) : List Arith → (Reg → ℕ) → Prop
  | [],_ => True
  | i::is,v => i.result v<2^w ∧ Safe w is (i.update v)

theorem step_refines {w : ℕ} (i : Arith) (s : State w)
    (h : i.result (regVal s)<2^w) :
    regVal (i.instr.exec s)=i.update (regVal s) := by
  funext r
  cases i with
  | imm d c =>
    by_cases he : r=d
    · subst r
      change c<2^w at h
      simp [Arith.instr,Arith.update,Arith.dst,Arith.result,Instr.exec,encode_exact _ _ h]
    · simp [Arith.instr,Arith.update,Arith.dst,Arith.result,Instr.exec,
        at_put_other _ _ _ _ he,Function.update_of_ne he]
  | bin op d a b =>
    by_cases he : r=d
    · subst r
      simp [Arith.instr,Arith.update,Arith.dst,Arith.result,Instr.exec]
      exact natEval_exact _ _ _ h
    · simp [Arith.instr,Arith.update,Arith.dst,Arith.result,Instr.exec,
        at_put_other _ _ _ _ he,Function.update_of_ne he]

theorem calculate_refines {w : ℕ} (is : List Arith) (s : State w)
    (h : Safe w is (regVal s)) :
    regVal (execBlock (is.map Arith.instr) s)=calculate is (regVal s) := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    have he := step_refines i s h.1
    have hf : Safe w is (regVal (i.instr.exec s)) := by rw [he]; exact h.2
    change regVal (execBlock (is.map Arith.instr) (i.instr.exec s))=_
    rw [ih _ hf]
    change calculate is (regVal (i.instr.exec s))=calculate is (i.update (regVal s))
    rw [he]

theorem calculate_mem {w : ℕ} (is : List Arith) (s : State w) :
    (execBlock (is.map Arith.instr) s).mem=s.mem ∧
      (execBlock (is.map Arith.instr) s).bits=s.bits := by
  induction is generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    change (execBlock (is.map Arith.instr) (i.instr.exec s)).mem=s.mem ∧
      (execBlock (is.map Arith.instr) (i.instr.exec s)).bits=s.bits
    rw [(ih (i.instr.exec s)).1,(ih (i.instr.exec s)).2]
    cases i <;> exact ⟨rfl,rfl⟩

theorem block_refines {w : ℕ} (is : List Arith) (s : State w)
    (h : Safe w is (regVal s)) :
    ∃ t,Runs (block (is.map Arith.instr)) s t (2*is.length+1) ∧
      regVal t=calculate is (regVal s) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  refine ⟨execBlock (is.map Arith.instr) s,?_,calculate_refines is s h,calculate_mem is s⟩
  simpa using block_runs (is.map Arith.instr) s

#print axioms block_refines
end AssemblyP1.CleanRAMNumeric
