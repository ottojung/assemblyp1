import AssemblyP1.CleanRAMMachine

/-! A structural tape-frame rule: code without readBit cannot consume
confidence bits. It applies even when the execution mutates memory. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMTapeFrame
open CleanRAMMachine

def noReadInstr : Instr → Bool
  | .readBit _ _ => false
  | _ => true

def noRead : Code → Bool
  | .skip => true
  | .prim i => noReadInstr i
  | .seq a b => noRead a && noRead b
  | .branch _ a b => noRead a && noRead b
  | .loop _ body => noRead body

theorem instr_frame {w : ℕ} (s : State w) (i : Instr) (h : noReadInstr i=true) :
    (i.exec s).bits=s.bits := by
  cases i <;> first | rfl | contradiction

theorem run_frame {w : ℕ} {s t : State w} {c : Code} {k : ℕ}
    (hr : Runs c s t k) (hp : noRead c=true) : t.bits=s.bits := by
  induction hr with
  | skip => rfl
  | prim i s => exact instr_frame s i hp
  | seq ha hb ia ib => exact (ib (Bool.and_eq_true_iff.mp hp).2).trans (ia (Bool.and_eq_true_iff.mp hp).1)
  | yes _ ha ih => exact ih (Bool.and_eq_true_iff.mp hp).1
  | no _ hb ih => exact ih (Bool.and_eq_true_iff.mp hp).2
  | done => rfl
  | more _ hb hl ib il => exact (il hp).trans (ib hp)

#print axioms run_frame
end AssemblyP1.CleanRAMTapeFrame
