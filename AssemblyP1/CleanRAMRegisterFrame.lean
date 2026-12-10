import AssemblyP1.CleanRAMMachine

/-! Register-frame rule for composing the fixed operational blocks.
This syntactic condition only asserts absence of a register write.
It does not abstract an arbitrary high-level computation into one step. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMRegisterFrame
open CleanRAMMachine CleanRAMArithmetic

def preservesInstr (r : Reg) : Instr → Prop
  | .imm d _ => r ≠ d
  | .mov d _ => r ≠ d
  | .bin _ d _ _ => r ≠ d
  | .load d _ => r ≠ d
  | .store _ _ => True
  | .readBit d ok => r ≠ d ∧ r ≠ ok

def preserves (r : Reg) : Code → Prop
  | .skip => True
  | .prim i => preservesInstr r i
  | .seq a b => preserves r a ∧ preserves r b
  | .branch _ a b => preserves r a ∧ preserves r b
  | .loop _ body => preserves r body

theorem instr_frame {w : ℕ} (r : Reg) (i : Instr) (s : State w)
    (h : preservesInstr r i) : (i.exec s).get r=s.get r := by
  cases i with
  | imm d k => exact get_put_other _ _ _ _ h
  | mov d src => exact get_put_other _ _ _ _ h
  | bin op d a b => exact get_put_other _ _ _ _ h
  | load d a => exact get_put_other _ _ _ _ h
  | store a src => rfl
  | readBit d ok =>
    change r ≠ d ∧ r ≠ ok at h
    unfold Instr.exec
    cases hs : s.bits with
    | nil =>
      rw [get_put_other _ _ _ _ h.2,get_put_other _ _ _ _ h.1]
    | cons b bs =>
      rw [get_put_other _ _ _ _ h.2,get_put_other _ _ _ _ h.1]
      rfl

theorem run_frame {w : ℕ} {r : Reg} {c : Code} {s t : State w} {k : ℕ}
    (hr : Runs c s t k) (hp : preserves r c) : t.get r=s.get r := by
  induction hr with
  | skip => rfl
  | prim i s => exact instr_frame r i s hp
  | seq ha hb ia ib => exact (ib hp.2).trans (ia hp.1)
  | yes _ ha ih => exact ih hp.1
  | no _ hb ih => exact ih hp.2
  | done => rfl
  | more _ hb hl ib il => exact (il hp).trans (ib hp)

theorem preserves_block (r : Reg) (is : List Instr)
    (h : ∀ i∈is,preservesInstr r i) : preserves r (block is) := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    exact ⟨h i List.mem_cons_self,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))⟩

#print axioms run_frame
end AssemblyP1.CleanRAMRegisterFrame
