import AssemblyP1.CleanRAMArithmetic

/-!
# A small operational word RAM for the clean estimator

The program is fixed independently of n, L, the reads, and the confidence
exponent. No instruction calls a Lean function on a genome, list or array.
A machine word is finite; registers and addresses contain words.
The semantic memory is a function (not an implementation by a function
update chain). Reading or writing one addressed cell is one RAM instruction.
A separate read-only sequential bit tape permits early confidence saturation.
The structured control instructions are charged as well. This is not a
semantics of compiled Lean, or an extension of the statistical model.
-/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMMachine
open CleanRAMArithmetic

abbrev Reg := Fin 32

structure State (w : ℕ) where
  regs : Reg → Word w
  mem : Word w → Word w
  bits : List Bool

def State.get {w : ℕ} (s : State w) (r : Reg) : Word w := s.regs r

def State.put {w : ℕ} (s : State w) (r : Reg) (v : Word w) : State w :=
  {s with regs := Function.update s.regs r v}

def State.write {w : ℕ} (s : State w) (a v : Word w) : State w :=
  {s with mem := Function.update s.mem a v}

@[simp] theorem get_put_same {w : ℕ} (s : State w) (r : Reg) (v : Word w) :
    (s.put r v).get r = v := by simp [State.get, State.put]

theorem get_put_other {w : ℕ} (s : State w) (r q : Reg) (v : Word w)
    (h : q ≠ r) : (s.put r v).get q = s.get q := by
  simp [State.get, State.put, h]

@[simp] theorem mem_write_same {w : ℕ} (s : State w) (a v : Word w) :
    (s.write a v).mem a = v := by simp [State.write]

theorem mem_write_other {w : ℕ} (s : State w) (a b v : Word w)
    (h : b ≠ a) : (s.write a v).mem b = s.mem b := by simp [State.write,h]

inductive Bin where
  | add | sub | mul | div | mod | lt | eq
  deriving DecidableEq

def Bin.eval {w : ℕ} (op : Bin) (a b : Word w) : Word w :=
  match op with
  | .add => CleanRAMArithmetic.add a b
  | .sub => CleanRAMArithmetic.sub a b
  | .mul => CleanRAMArithmetic.mul a b
  | .div => CleanRAMArithmetic.div a b
  | .mod => CleanRAMArithmetic.mod a b
  | .lt => encode w (if a.val < b.val then 1 else 0)
  | .eq => encode w (if a = b then 1 else 0)

/-- Constants in a program are immediate words, not supplied computations.
All programs below use fixed small constants. readBit consumes at most
one input bit, setting ok=0 at EOF; neither readBit nor any other
instruction computes the length of the tape. -/
inductive Instr where
  | imm (dst : Reg) (literal : ℕ)
  | mov (dst src : Reg)
  | bin (op : Bin) (dst lhs rhs : Reg)
  | load (dst addr : Reg)
  | store (addr src : Reg)
  | readBit (dst ok : Reg)

def Instr.exec {w : ℕ} (i : Instr) (s : State w) : State w :=
  match i with
  | .imm d k => s.put d (encode w k)
  | .mov d r => s.put d (s.get r)
  | .bin op d a b => s.put d (op.eval (s.get a) (s.get b))
  | .load d a => s.put d (s.mem (s.get a))
  | .store a r => s.write (s.get a) (s.get r)
  | .readBit d ok =>
    match s.bits with
    | [] => (s.put d (encode w 0)).put ok (encode w 0)
    | b::bs => ({s with bits := bs}.put d (encode w (if b then 1 else 0))).put ok (encode w 1)

/-- A bounded-size code tree, independent of the input. While checks a
word register for nonzero. Its body must update that register if it
wishes to terminate. No arbitrary predicates or higher-order callbacks. -/
inductive Code where
  | skip
  | prim (i : Instr)
  | seq (a b : Code)
  | branch (r : Reg) (yes no : Code)
  | loop (r : Reg) (body : Code)

def block : List Instr → Code
  | [] => .skip
  | i::is => .seq (.prim i) (block is)

/-- Operational derivation counts all primitive instructions and control
dispatches; even the final loop test costs one. -/
inductive Runs {w : ℕ} : Code → State w → State w → ℕ → Prop where
  | skip (s : State w) : Runs .skip s s 1
  | prim (i : Instr) (s : State w) : Runs (.prim i) s (i.exec s) 1
  | seq {a b : Code} {s t u : State w} {j k : ℕ} :
      Runs a s t j → Runs b t u k → Runs (.seq a b) s u (1+j+k)
  | yes {r : Reg} {a b : Code} {s t : State w} {k : ℕ} :
      (s.get r).val ≠ 0 → Runs a s t k → Runs (.branch r a b) s t (1+k)
  | no {r : Reg} {a b : Code} {s t : State w} {k : ℕ} :
      (s.get r).val = 0 → Runs b s t k → Runs (.branch r a b) s t (1+k)
  | done {r : Reg} {b : Code} {s : State w} :
      (s.get r).val = 0 → Runs (.loop r b) s s 1
  | more {r : Reg} {b : Code} {s t u : State w} {j k : ℕ} :
      (s.get r).val ≠ 0 → Runs b s t j → Runs (.loop r b) t u k →
      Runs (.loop r b) s u (1+j+k)

def execBlock {w : ℕ} (is : List Instr) (s : State w) : State w :=
  is.foldl (fun t i => i.exec t) s

theorem block_runs {w : ℕ} (is : List Instr) (s : State w) :
    Runs (block is) s (execBlock is s) (2*is.length+1) := by
  induction is generalizing s with
  | nil => exact Runs.skip s
  | cons i is ih =>
    have h := Runs.seq (Runs.prim i s) (ih (i.exec s))
    simpa [block,execBlock,List.length_cons,show ∀ n : ℕ,1+1+(2*n+1)=2*(n+1)+1 by omega] using h

theorem runs_pos {w : ℕ} {c : Code} {s t : State w} {k : ℕ}
    (h : Runs c s t k) : 0<k := by
  cases h <;> omega

#print axioms block_runs
end AssemblyP1.CleanRAMMachine
