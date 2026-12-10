import AssemblyP1.CleanRAMArithmetic
import AssemblyP1.CleanRAMMachine
import AssemblyP1.CleanACBuild

/-!
# Operational row-store step for streaming statesFrom

Smallest complete checked subtheorem for the clean row-step milestone:
a fixed two-instruction RAM block performs an actual row-table load and an
actual output-store. The theorem proves a real `Runs` derivation, the exact
stored value (the row transition), and row-memory preservation by disjointness.

This is one complete row step fragment (load+store), not the full 11-instruction
statesFrom step and not the scan loop.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanRAMStreamRows

open CleanRAMMachine CleanRAMArithmetic CleanACBuild

abbrev Letter := Fin 4

/-- An address of the word RAM, written as a natural number below `2^w`. -/
def addr {w : ℕ} (x : ℕ) : Word w := encode w x

theorem addr_val {w : ℕ} {x : ℕ} (h : x < 2^w) : (addr (w := w) x).val = x :=
  encode_exact w x h

theorem addr_inj {w : ℕ} {x y : ℕ} (hx : x < 2^w) (hy : y < 2^w) :
    addr (w := w) x = addr y ↔ x = y := by
  constructor
  · intro h
    have := congrArg Fin.val h
    simpa [addr_val hx, addr_val hy] using this
  · intro h
    rw [h]

/-- The address `x` lies in the interval `[lo, lo+len)`. -/
def InRange (x lo len : ℕ) : Prop := lo ≤ x ∧ x < lo + len

/-- Two intervals do not overlap. -/
def RangeDisjoint (a n b m : ℕ) : Prop := a + n ≤ b ∨ b + m ≤ a

theorem RangeDisjoint.ne {a n b m x y : ℕ} (h : RangeDisjoint a n b m)
    (hx : InRange x a n) (hy : InRange y b m) : x ≠ y := by
  rcases h with h | h
  · have : x < y := lt_of_lt_of_le hx.2 (le_trans h hy.1)
    omega
  · have : y < x := lt_of_lt_of_le hy.2 (le_trans h hx.1)
    omega

/-- Flat row array: `rowBase + 5*i` holds the failure link and
`rowBase + 5*i + 1 + a` the transition on letter `a`, for `i < N`. -/
def RowsLay {w : ℕ} (mem : Word w → Word w) (base N : ℕ) (rows : Array Row) : Prop :=
  0 < N ∧ rows.size = N ∧
  (∀ i, i < N → mem (addr (base + 5*i)) = addr ((rows[i]!).fail)) ∧
  (∀ i, i < N → ∀ a : Letter,
    mem (addr (base + 5*i + 1 + a.val)) = addr ((rows[i]!).go.get a)) ∧
  (∀ i, i < N → ∀ a : Letter, (rows[i]!).go.get a < N)

-- Registers (fixed).
abbrev adrR : Reg := ⟨8, by decide⟩
abbrev nxtR : Reg := ⟨9, by decide⟩
abbrev opR : Reg := ⟨3, by decide⟩

def rowStoreInstrs : List Instr := [.load nxtR adrR, .store opR nxtR]
def rowStoreCode : Code := block rowStoreInstrs
def rowStoreCost : ℕ := 2 * rowStoreInstrs.length + 1

theorem rowStoreCode_runs {w : ℕ} (s : State w) :
    Runs rowStoreCode s (execBlock rowStoreInstrs s) rowStoreCost := by
  simpa [rowStoreCode, rowStoreCost] using block_runs rowStoreInstrs s

theorem reg_ne_nxt_op : (nxtR : Reg) ≠ opR := by decide

/-- Complete actual row-store step.

Fixed code performs an actual row-table load and an actual output-store.
The output cell contains the row transition value, and the whole row table
is preserved because the output address is disjoint from the row region. -/
theorem rowStore_complete {w : ℕ} (s : State w)
    (rows : Array Row) (N rowBase outBase i : ℕ) (a : Letter)
    (hrows : RowsLay s.mem rowBase N rows)
    (hi : i < N)
    (hadr : (s.get adrR).val = rowBase + 5*i + 1 + a.val)
    (hop : (s.get opR).val = outBase)
    (hadrW : rowBase + 5*i + 1 + a.val < 2^w)
    (houtW : outBase < 2^w)
    (hrowBound : rowBase + 5*N ≤ 2^w)
    (houtDisjRow : RangeDisjoint rowBase (5*N) outBase 1) :
    let t := execBlock rowStoreInstrs s
    Runs rowStoreCode s t rowStoreCost ∧
    t.mem (addr outBase) = addr ((rows[i]!).go.get a) ∧
    (∀ x, rowBase ≤ x → x < rowBase + 5*N → t.mem (addr x) = s.mem (addr x)) := by
  classical
  intro t
  have hrow := hrows.2.2.2.1 i hi a
  have hadrEq : s.get adrR = addr (rowBase + 5*i + 1 + a.val) := Fin.ext (by
    rw [hadr, addr_val hadrW])
  have hopEq : s.get opR = addr outBase := Fin.ext (by rw [hop, addr_val houtW])
  -- first instruction: load
  let s1 := (Instr.load nxtR adrR).exec s
  have hs1_mem : s1.mem = s.mem := rfl
  have hs1_nxt : s1.get nxtR = addr ((rows[i]!).go.get a) := by
    simp [s1, Instr.exec, hadrEq, hrow]
  have hs1_op : s1.get opR = s.get opR := by
    simpa [s1, Instr.exec] using (get_put_other s nxtR opR (s.mem (s.get adrR)) reg_ne_nxt_op.symm)
  -- second instruction: store
  have ht_def : t = (Instr.store opR nxtR).exec s1 := by
    simp [t, rowStoreInstrs, execBlock, s1]
  refine ⟨by simpa [rowStoreCode, rowStoreCost] using (block_runs rowStoreInstrs s), ?_, ?_⟩
  · have hopv : s1.get opR = addr outBase := by rw [hs1_op]; exact hopEq
    rw [ht_def]
    simp [Instr.exec, State.write, hopv, hs1_nxt]
  · intro x hx0 hx1
    have hxw : x < 2^w := lt_of_lt_of_le hx1 hrowBound
    have hne : (addr outBase : Word w) ≠ addr x := by
      intro heq
      have := (addr_inj houtW hxw).1 heq
      have hdis := houtDisjRow.ne (x := x) (y := outBase) ⟨hx0, hx1⟩ ⟨le_rfl, by omega⟩
      exact hdis (by omega)
    have hopv : s1.get opR = addr outBase := by rw [hs1_op]; exact hopEq
    rw [ht_def]
    simp only [Instr.exec, State.write, hopv, hs1_mem]
    rw [Function.update_of_ne hne.symm]

#check @rowStore_complete
#print axioms rowStore_complete

end AssemblyP1.CleanRAMStreamRows
