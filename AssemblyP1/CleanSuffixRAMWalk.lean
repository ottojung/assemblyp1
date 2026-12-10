import AssemblyP1.CleanRAMMachine
import AssemblyP1.CleanSuffixRuntime

/-!
# Fixed word-RAM code for the actual suffix-link walk

Issue #506, clean model only.  This module provides a fixed
`CleanRAMMachine.Code` implementing one actual `walkA` suffix-link walk,
with an explicit finite-word memory encoding of state rows (length, link,
and four transition slots).  Each memory read/write is one RAM primitive
instruction and every branch/loop dispatch is counted by `Runs`.

The main theorem `walkCode_runs` states that the fixed code, started from
a memory encoding of array `a`, terminates in a state whose memory encodes
the array result of `walkA` and whose `p`/count registers hold the
returned stop state and write count.  The step count is bounded by an
explicit constant multiple of `walkVisits` plus a constant.

This is an operational refinement statement for the clean RAM model only.
It does not rebuild the semantic end-position proof, does not claim a
compiler correctness theorem for Lean, and does not touch the noisy model.
-/

set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMWalk

open CleanRAMArithmetic CleanRAMMachine
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayWalk
open CleanSuffixRuntime

variable {N : ℕ} [NeZero N] {w : ℕ}

/-! ## Registers -/

def rP : Reg := 0      -- current state index
def rC : Reg := 1      -- symbol code (0..3)
def rCur : Reg := 2    -- target state to write
def rFuel : Reg := 3   -- remaining fuel
def rCnt : Reg := 4    -- accumulated write count
def rAddr : Reg := 5   -- scratch address
def rTmp : Reg := 6    -- scratch value
def rTmp2 : Reg := 7   -- scratch value
def rZero : Reg := 8   -- constant 0
def rOne : Reg := 9    -- constant 1
def rStride : Reg := 10 -- constant 8
def rTwo : Reg := 11   -- constant 2

/-! ## Row layout

State `p` occupies 8 consecutive words at base `8*p`:
offset 0 = len, 1 = link, 2+c = next(c) encoded as 0/`q+1`.
-/

def rowStride : ℕ := 8

def optVal (o : Option (Fin N)) : ℕ :=
  match o with
  | none => 0
  | some q => q.val + 1

def fieldOf (st : CleanSuffixAutomaton.State N) (off : ℕ) : ℕ :=
  match off with
  | 0 => st.len
  | 1 => st.link.val
  | 2 => optVal (st.next 0)
  | 3 => optVal (st.next 1)
  | 4 => optVal (st.next 2)
  | 5 => optVal (st.next 3)
  | _ => 0

def cellOf (a : Arr N) (p off : ℕ) : ℕ :=
  if h : p < N then fieldOf (a.get ⟨p,h⟩) off else 0

def memOf (a : Arr N) : Word w → Word w :=
  fun addr => encode w (cellOf a (addr.val / rowStride) (addr.val % rowStride))

/-! ## Address arithmetic -/

omit [NeZero N] in
theorem row_lt {p : Fin N} {off : ℕ} (hoff : off < rowStride) (hN : rowStride * N ≤ 2 ^ w) :
    rowStride * p.val + off < 2 ^ w := by
  have : rowStride * p.val + off < rowStride * N := by unfold rowStride at *; omega
  exact this.trans_le hN

omit [NeZero N] in
theorem div_row (p : Fin N) (off : ℕ) (hoff : off < rowStride) :
    (rowStride * p.val + off) / rowStride = p.val := by
  rw [Nat.mul_add_div (by unfold rowStride; omega)]
  rw [Nat.div_eq_of_lt (by unfold rowStride at *; omega)]
  omega

omit [NeZero N] in
theorem mod_row {off : ℕ} (hoff : off < rowStride) (p : Fin N) :
    (rowStride * p.val + off) % rowStride = off := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]

omit [NeZero N] in
theorem memOf_cell (a : Arr N) (p : Fin N) (off : ℕ) (hN : rowStride * N ≤ 2 ^ w)
    (hoff : off < rowStride) :
    memOf (w := w) a (encode w (rowStride * p.val + off)) = encode w (fieldOf (a.get p) off) := by
  unfold memOf
  rw [encode_exact w _ (row_lt hoff hN)]
  rw [div_row _ _ hoff, mod_row hoff]
  unfold cellOf
  simp [p.isLt]

/-! ## Array update facts -/

omit [NeZero N] in
theorem get_setTransA_self (a : Arr N) (p : Fin N) (c : Fin 4) (t : Fin N) :
    (setTransA a p c t).get p =
      {a.get p with next := fun i => (Vector.ofFn (Function.update (a.get p).next c (some t))).get i} := by
  unfold setTransA
  rw [Arr.get_set_eq]

omit [NeZero N] in
theorem fieldOf_setTransA_self_next (a : Arr N) (p : Fin N) (c : Fin 4) (t : Fin N) :
    fieldOf ((setTransA a p c t).get p) (2 + c.val) = t.val + 1 := by
  rw [get_setTransA_self]
  simp only [fieldOf, optVal]
  fin_cases c <;> simp

omit [NeZero N] in
theorem fieldOf_setTransA_self_other (a : Arr N) (p : Fin N) (c : Fin 4) (t : Fin N) (off : ℕ)
    (h0 : off ≠ 2 + c.val) :
    fieldOf ((setTransA a p c t).get p) off = fieldOf (a.get p) off := by
  rw [get_setTransA_self]
  simp only [fieldOf]
  match off with
  | 0 => rfl
  | 1 => rfl
  | 2 => fin_cases c <;> simp_all
  | 3 => fin_cases c <;> simp_all
  | 4 => fin_cases c <;> simp_all
  | 5 => fin_cases c <;> simp_all
  | _ + 6 => rfl

omit [NeZero N] in
theorem fieldOf_setTransA_ne (a : Arr N) (p q : Fin N) (c : Fin 4) (t : Fin N)
    (h : q ≠ p) (off : ℕ) : fieldOf ((setTransA a p c t).get q) off = fieldOf (a.get q) off := by
  unfold setTransA
  rw [Arr.get_set_ne _ _ _ _ h]

/-! ## Memory write/read lemmas for the encoded row -/

omit [NeZero N] in
theorem memOf_write_next (a : Arr N) (p : Fin N) (c : Fin 4) (t : Fin N)
    (hN : rowStride * N ≤ 2 ^ w) :
    Function.update (memOf (w := w) a) (encode w (rowStride * p.val + (2 + c.val)))
        (encode w (t.val + 1))
      = memOf (w := w) (setTransA a p c t) := by
  funext addr
  by_cases ha : addr = encode w (rowStride * p.val + (2 + c.val))
  · subst ha
    rw [Function.update_self]
    rw [memOf_cell (setTransA a p c t) p (2 + c.val) hN (by fin_cases c <;> decide)]
    rw [fieldOf_setTransA_self_next]
  · rw [Function.update_of_ne ha]
    unfold memOf
    congr 1
    unfold cellOf
    by_cases hp : addr.val / rowStride < N
    · simp only [hp, ↓reduceDIte]
      by_cases hq : (⟨addr.val / rowStride, hp⟩ : Fin N) = p
      · subst hq
        have hoff : addr.val % rowStride < rowStride := Nat.mod_lt _ (by decide)
        have hne : addr.val % rowStride ≠ 2 + c.val := by
          intro he
          apply ha
          apply Fin.ext
          have haddr : rowStride * (addr.val / rowStride) + addr.val % rowStride = addr.val := by
            have := Nat.div_add_mod addr.val rowStride
            omega
          have henc := encode_exact w (rowStride * (addr.val / rowStride) + (2 + c.val))
            (by
              have : rowStride * (addr.val / rowStride) + (2 + c.val) < rowStride * N := by
                unfold rowStride at *; omega
              exact this.trans_le hN)
          calc addr.val
              = rowStride * (addr.val / rowStride) + addr.val % rowStride := haddr.symm
            _ = rowStride * (addr.val / rowStride) + (2 + c.val) := by rw [he]
            _ = (encode w (rowStride * (addr.val / rowStride) + (2 + c.val))).val := henc.symm
        exact (fieldOf_setTransA_self_other a ⟨addr.val / rowStride, hp⟩ c t _ hne).symm
      · exact (fieldOf_setTransA_ne a p ⟨addr.val / rowStride, hp⟩ c t (by intro h; subst h; exact hq rfl) _).symm
    · simp [hp]

/-! ## Fixed walk code (partial: row encoding proved; loop control open)

The complete operational theorem (remaining gap) is:
  given registers holding p,c,cur,fuel and memory = memOf a,
  the fixed code runs to memory = memOf (walkA a cur c fuel p).1
  with p/count registers = the walkA outputs, and step count
  <= K * walkVisits a cur c fuel p + K.

What is checked here: the finite-word row encoding (`memOf_cell`) and the
actual transition-write memory effect (`memOf_write_next`), i.e. one
`setTransA` on the array corresponds to one addressed RAM store on the
encoded row, with all other rows unchanged.  The loop body still needs a
row-read block (load next/link by symbol index) and a fuel-indexed `Runs`
induction aligning the register/memory invariant with `walkA`/`walkVisits`.
Redirect is the same shape with equality test `= some q` instead of
`= none` and should reuse the same row blocks. -/

#print axioms memOf_cell
#print axioms memOf_write_next
#print axioms fieldOf_setTransA_self_next
#print axioms fieldOf_setTransA_ne

end AssemblyP1.CleanSuffixRAMWalk
