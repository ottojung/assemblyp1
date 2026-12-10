import AssemblyP1.CleanRAMMachine
import AssemblyP1.CleanRAMArithmetic
import AssemblyP1.CleanRAMStreamRows
import AssemblyP1.CleanACBuild
import AssemblyP1.CleanACStream

/-!
# Fixed-program streaming Aho–Corasick loop on the five-cell row layout

Operational streaming scan for issue #506 on the integrated five-cell row
layout `CleanRAMStreamRows.RowsLay` (`rowBase + 5*i` failure cell,
`rowBase + 5*i + 1 + a` transition cell). No competing four-cell layout is
defined or used here.

The fixed per-symbol program (12 instructions, no oracle, no estimator
call) loads the next text letter, computes the row address with explicit
word arithmetic, loads the next automaton state, stores it to the output
stream, moves it into the state register, advances both pointers, and
decrements the remaining-symbol counter. Register 31 is never written and
remains available as a controller spill base.

Main results:

* `body_step`: exact post-state of one streaming iteration, including the
  actual address computation, the actual row load, the actual output
  store with its memory frame, and the pointer/counter updates.
* `loop_runs`: the full text loop. Starting from `Ready`, after one
  iteration per symbol, the output region holds exactly
  `CleanACStream.statesFrom rows s text`, the state register holds
  `scanRows rows s text`, the row table and the text buffer are preserved,
  and the exact cost is `26 * text.length + 1`.
* `stream_runs`: the same loop stated from concrete initial registers.

The fixed twelve-instruction body recovers the `20c0b19` draft and keeps its
exact-cost `body_runs`; the per-symbol step and the text loop that the draft
left unverified are proved here.

Explicitly not claimed: terminal reporting/dictionary semantics,
statistical statements, the noisy-read model, and composition into an
end-to-end runtime bound.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanRAMStreamStep5

open CleanRAMMachine CleanRAMArithmetic CleanACBuild CleanRAMStreamRows
open CleanACStream

/-- Streaming letters are the four DNA symbols. -/
abbrev Sym := Fin 4

def regVal {w : ℕ} (s : State w) (r : Reg) : ℕ := (s.get r).val

theorem at_put_other {w : ℕ} (s : State w) (r q : Reg) (v : Word w)
    (h : q ≠ r) : regVal (s.put r v) q = regVal s q := by
  unfold regVal
  rw [get_put_other _ _ _ _ h]

theorem get_of_regVal {w : ℕ} (s : State w) (r : Reg) (x : ℕ)
    (h : regVal s r = x) (hx : x < 2 ^ w) : s.get r = encode w x := by
  apply Fin.ext
  exact h.trans (encode_exact _ _ hx).symm

/-- Fixed registers. Register 31 is the controller spill base and is never
written by the body. -/
def stR : Reg := ⟨10, by decide⟩
def letR : Reg := ⟨11, by decide⟩
def tmpR : Reg := ⟨12, by decide⟩
def addrR : Reg := ⟨13, by decide⟩
def nxtR : Reg := ⟨14, by decide⟩
def ptrR : Reg := ⟨15, by decide⟩
def outR : Reg := ⟨16, by decide⟩
def cntR : Reg := ⟨17, by decide⟩
def oneR : Reg := ⟨18, by decide⟩
def rowBaseR : Reg := ⟨19, by decide⟩
def base31R : Reg := ⟨31, by decide⟩

/-- Fixed per-symbol body with both pointer increments. -/
def stepInstrs : List Instr :=
  [.load letR ptrR,
   .imm tmpR 5,
   .bin .mul tmpR stR tmpR,
   .bin .add tmpR tmpR letR,
   .bin .add tmpR tmpR oneR,
   .bin .add addrR rowBaseR tmpR,
   .load nxtR addrR,
   .store outR nxtR,
   .mov stR nxtR,
   .bin .add ptrR ptrR oneR,
   .bin .add outR outR oneR,
   .bin .sub cntR cntR oneR]

def body : Code := block stepInstrs

def code : Code := .loop cntR body

theorem step_length : stepInstrs.length = 12 := rfl

theorem body_runs {w : ℕ} (s : State w) :
    Runs body s (execBlock stepInstrs s) (2 * stepInstrs.length + 1) := by
  simpa [body] using block_runs stepInstrs s

/-! ## Generic list and block lemmas -/

theorem execBlock_cons {w : ℕ} (i : Instr) (is : List Instr) (s : State w) :
    execBlock (i :: is) s = execBlock is (i.exec s) := rfl

/-- Registers written by an instruction. -/
def written : Instr → List Reg
  | .imm d _ => [d]
  | .mov d _ => [d]
  | .bin _ d _ _ => [d]
  | .load d _ => [d]
  | .store _ _ => []
  | .readBit d ok => [d, ok]

/-- Executable test that an instruction list avoids a register. -/
def avoids (q : Reg) (is : List Instr) : Bool :=
  is.all (fun i => decide (q ∉ written i))

theorem avoids_sound {q : Reg} {is : List Instr} (h : avoids q is = true) :
    ∀ i ∈ is, q ∉ written i := by
  intro i hi
  have hall : (fun i => decide (q ∉ written i)) i = true :=
    List.all_eq_true.1 h i hi
  exact of_decide_eq_true hall

/-- A register not written by a block keeps its value. -/
theorem regVal_frame {w : ℕ} (is : List Instr) (s : State w) (q : Reg)
    (h : ∀ i ∈ is, q ∉ written i) : regVal (execBlock is s) q = regVal s q := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [execBlock_cons]
    rw [ih (i.exec s) (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    have hi := h i (by simp)
    cases i with
    | imm d k => exact at_put_other s d q _ (by simpa [written] using hi)
    | mov d r => exact at_put_other s d q _ (by simpa [written] using hi)
    | bin op d a b => exact at_put_other s d q _ (by simpa [written] using hi)
    | load d a => exact at_put_other s d q _ (by simpa [written] using hi)
    | store a r => rfl
    | readBit d ok =>
      have h' : q ≠ d ∧ q ≠ ok := by simpa [written] using hi
      cases hb : s.bits with
      | nil =>
        simp only [Instr.exec, hb]
        exact (at_put_other _ ok q _ h'.2).trans (at_put_other s d q _ h'.1)
      | cons b bs =>
        simp only [Instr.exec, hb]
        exact (at_put_other _ ok q _ h'.2).trans (at_put_other s d q _ h'.1)

/-! ## List lemmas for `List Letter` -/

theorem getElem!_append_left {α : Type} [Inhabited α] (l₁ l₂ : List α) (i : ℕ)
    (h : i < l₁.length) : (l₁ ++ l₂)[i]! = l₁[i]! := by
  have h' : i < (l₁ ++ l₂).length := by
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  rw [getElem!_pos (l₁ ++ l₂) i h', getElem!_pos l₁ i h]
  exact List.getElem_append_left (bs := l₂) (h' := h') h

theorem getElem!_append_length {α : Type} [Inhabited α] (l : List α) (a : α) :
    (l ++ [a])[l.length]! = a := by
  have h' : l.length < (l ++ [a]).length := by simp
  rw [getElem!_pos (l ++ [a]) l.length h',
    List.getElem_append_right (bs := [a]) (h₂ := h') (Nat.le_refl _)]
  simp

theorem getElem!_append_at {α : Type} [Inhabited α] (l : List α) (a : α) (i : ℕ)
    (h : i = l.length) : (l ++ [a])[i]! = a := by
  subst h
  exact getElem!_append_length l a

theorem getElem!_concat_last {α : Type} [Inhabited α] (l : List α) (a : α) :
    (l ++ [a])[l.length]! = a := getElem!_append_length l a

theorem scanRows_append (rows : Array Row) (s : ℕ) (l₁ l₂ : List Sym) :
    scanRows rows s (l₁ ++ l₂) = scanRows rows (scanRows rows s l₁) l₂ := by
  simp [scanRows, List.foldl_append]

theorem statesFrom_append (rows : Array Row) (s : ℕ) (l₁ l₂ : List Sym) :
    statesFrom rows s (l₁ ++ l₂) =
      statesFrom rows s l₁ ++ statesFrom rows (scanRows rows s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons a l ih =>
    exact congrArg (List.cons (rows[s]!.go.get a)) (ih (rows[s]!.go.get a))

theorem statesFrom_singleton (rows : Array Row) (s : ℕ) (a : Sym) :
    statesFrom rows s [a] = [rows[s]!.go.get a] := rfl

/-! ## Loop invariant -/

/-- Invariant of the streaming loop. `pre` is the processed prefix and `xs`
the remaining text. The output region contains the states of `pre`, the text
buffer still contains the whole text, and the row table is untouched. -/
structure Ready {w : ℕ} (s : State w) (rows : Array Row)
    (N rowBase textBase outBase st0 : ℕ) (pre xs : List Sym) : Prop where
  count : regVal s cntR = xs.length
  ptr : regVal s ptrR = textBase + pre.length
  out : regVal s outR = outBase + pre.length
  state : regVal s stR = scanRows rows st0 pre
  stateLt : regVal s stR < N
  one : regVal s oneR = 1
  rowBaseVal : regVal s rowBaseR = rowBase
  rowsLay : RowsLay s.mem rowBase N rows
  textDone : ∀ j, j < pre.length →
    s.mem (addr (textBase + j)) = addr (pre[j]!.val)
  textRest : ∀ j, j < xs.length →
    s.mem (addr (textBase + pre.length + j)) = addr (xs[j]!.val)
  outDone : ∀ i, i < pre.length →
    s.mem (addr (outBase + i)) = addr ((statesFrom rows st0 pre)[i]!)

/-- Numeric side conditions of one streaming step, isolated so that
`omega` sees a small context (the row-table terms contain case splits). -/
theorem step_bounds {st N rowBase w a : ℕ} (h1 : st < N)
    (h2 : rowBase + 5 * N ≤ 2 ^ w) (ha : a < 4) :
    5 * st < 2 ^ w ∧ 5 * st + a < 2 ^ w ∧ 5 * st + a + 1 < 2 ^ w ∧
      rowBase + (5 * st + a + 1) < 2 ^ w := by
  omega

theorem inc_bound {base k total w : ℕ} (h : base + k + total < 2 ^ w)
    (ht : 1 ≤ total) : base + k + 1 < 2 ^ w := by
  omega

theorem lt_of_lt_add_bound {x lo len w : ℕ} (hx : x < lo + len)
    (h : lo + len < 2 ^ w) : x < 2 ^ w := by
  omega

theorem lt_of_lt_le {x y w : ℕ} (hx : x < y) (h : y ≤ 2 ^ w) : x < 2 ^ w := by
  omega

theorem out_index_lt {outBase i preLen total w : ℕ} (hi : i < preLen)
    (h : outBase + preLen + total < 2 ^ w) : outBase + i < 2 ^ w := by
  omega

theorem le_add_mid (b k j : ℕ) : b ≤ b + k + j := by omega

theorem out_lt_total {outBase preLen total : ℕ} (h : 1 ≤ total) :
    outBase + preLen < outBase + (preLen + total) := by
  omega

theorem addr_shape (rowBase st a : ℕ) :
    rowBase + (5 * st + a + 1) = rowBase + 5 * st + 1 + a := by
  omega

/-- A word that holds the five transition cells also holds the constant 5:
`2^w` is a power of two and `5 ≤ 2^w` forces `w ≥ 3`. -/
theorem five_lt_two_pow {w : ℕ} (h : 5 ≤ 2 ^ w) : 5 < 2 ^ w := by
  have hw : 3 ≤ w := by
    by_contra hw
    have h2 : 2 ^ w ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ w ≤ 4 := by simpa using h2
    omega
  have h8 : 2 ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have : (8 : ℕ) ≤ 2 ^ w := by simpa using h8
  omega

/-- Exact one-symbol streaming step. The fixed twelve-instruction body
performs the actual address computation, row load, output store, state
move, pointer increments and counter decrement. The store frame is explicit:
the row table and the text buffer are preserved. -/
theorem body_step {w : ℕ} (s : State w) (rows : Array Row)
    (N rowBase textBase outBase st0 : ℕ) (pre : List Sym) (a : Sym) (rest : List Sym)
    (hr : Ready s rows N rowBase textBase outBase st0 pre (a :: rest))
    (hRowW : rowBase + 5 * N ≤ 2 ^ w)
    (hTextW : textBase + pre.length + (a :: rest).length < 2 ^ w)
    (hOutW : outBase + pre.length + (a :: rest).length < 2 ^ w)
    (hDisTO : RangeDisjoint textBase (pre.length + (a :: rest).length)
      outBase (pre.length + (a :: rest).length))
    (hDisRO : RangeDisjoint rowBase (5 * N) outBase (pre.length + (a :: rest).length)) :
    ∃ t, Runs body s t 25 ∧
      Ready t rows N rowBase textBase outBase st0 (pre ++ [a]) rest ∧ t.bits = s.bits ∧
      (∀ b : Word w, b ≠ addr (outBase + pre.length) → t.mem b = s.mem b) := by
  classical
  have hN : 0 < N := hr.rowsLay.1
  have h2w : 5 ≤ 2 ^ w := by have := hRowW; omega
  have haW : a.val < 2 ^ w := by have := a.isLt; omega
  have hstLt : regVal s stR < N := hr.stateLt
  have hGoLt : (rows[regVal s stR]!).go.get a < N := hr.rowsLay.2.2.2.2 _ hstLt a
  have hGoW : (rows[regVal s stR]!).go.get a < 2 ^ w := by have := hRowW; omega
  have hCell : s.mem (addr (rowBase + 5 * regVal s stR + 1 + a.val)) =
      addr ((rows[regVal s stR]!).go.get a) := hr.rowsLay.2.2.2.1 _ hstLt a
  have hptrW : textBase + pre.length < 2 ^ w := by omega
  have houtW : outBase + pre.length < 2 ^ w := by omega
  obtain ⟨h5, h5a, h5a1, haddr⟩ := step_bounds hstLt hRowW a.isLt
  -- 1. load the text letter
  let s1 := (Instr.load letR ptrR).exec s
  have hs1_let : regVal s1 letR = a.val := by
    change (s.mem (s.get ptrR)).val = a.val
    rw [show s.get ptrR = addr (textBase + pre.length) from
      get_of_regVal s ptrR _ hr.ptr hptrW]
    have h0 : s.mem (addr (textBase + pre.length)) = addr a.val := by
      simpa using hr.textRest 0 (by simp)
    rw [h0, addr_val haW]
  -- 2. five-instruction address computation
  let s2 := (Instr.imm tmpR 5).exec s1
  have hs2_tmp : regVal s2 tmpR = 5 := by
    change (encode w 5).val = 5
    exact encode_exact _ _ (five_lt_two_pow h2w)
  let s3 := (Instr.bin .mul tmpR stR tmpR).exec s2
  have hs2_st : regVal s2 stR = regVal s stR :=
    regVal_frame (stepInstrs.take 2) s stR (avoids_sound (by decide))
  have hs3_tmp : regVal s3 tmpR = 5 * regVal s stR := by
    change (CleanRAMArithmetic.mul (s2.get stR) (s2.get tmpR)).val = _
    rw [mul_exact _ _ (by
      change regVal s2 stR * regVal s2 tmpR < 2 ^ w
      rw [hs2_st, hs2_tmp, Nat.mul_comm]; exact h5)]
    change regVal s2 stR * regVal s2 tmpR = _
    rw [hs2_st, hs2_tmp, Nat.mul_comm]
  let s4 := (Instr.bin .add tmpR tmpR letR).exec s3
  have hs3_let : regVal s3 letR = a.val := by
    have h := regVal_frame [Instr.imm tmpR 5, Instr.bin .mul tmpR stR tmpR] s1 letR
      (avoids_sound (by decide))
    rw [hs1_let] at h
    exact h
  have hs4_tmp : regVal s4 tmpR = 5 * regVal s stR + a.val := by
    change (CleanRAMArithmetic.add (s3.get tmpR) (s3.get letR)).val = _
    rw [add_exact _ _ (by
      change regVal s3 tmpR + regVal s3 letR < 2 ^ w
      rw [hs3_tmp, hs3_let]; exact h5a)]
    change regVal s3 tmpR + regVal s3 letR = _
    rw [hs3_tmp, hs3_let]
  let s5 := (Instr.bin .add tmpR tmpR oneR).exec s4
  have hs4_one : regVal s4 oneR = 1 := by
    have h := regVal_frame (stepInstrs.take 4) s oneR (avoids_sound (by decide))
    rw [hr.one] at h
    exact h
  have hs5_tmp : regVal s5 tmpR = 5 * regVal s stR + a.val + 1 := by
    change (CleanRAMArithmetic.add (s4.get tmpR) (s4.get oneR)).val = _
    rw [add_exact _ _ (by
      change regVal s4 tmpR + regVal s4 oneR < 2 ^ w
      rw [hs4_tmp, hs4_one]; exact h5a1)]
    change regVal s4 tmpR + regVal s4 oneR = _
    rw [hs4_tmp, hs4_one]
  let s6 := (Instr.bin .add addrR rowBaseR tmpR).exec s5
  have hs5_rowBase : regVal s5 rowBaseR = rowBase := by
    have h := regVal_frame (stepInstrs.take 5) s rowBaseR (avoids_sound (by decide))
    rw [hr.rowBaseVal] at h
    exact h
  have hs6_addr_raw : regVal s6 addrR = rowBase + (5 * regVal s stR + a.val + 1) := by
    change (CleanRAMArithmetic.add (s5.get rowBaseR) (s5.get tmpR)).val = _
    rw [add_exact _ _ (by
      change regVal s5 rowBaseR + regVal s5 tmpR < 2 ^ w
      rw [hs5_rowBase, hs5_tmp]; exact haddr)]
    change regVal s5 rowBaseR + regVal s5 tmpR = _
    rw [hs5_rowBase, hs5_tmp]
  have hs6_addr : regVal s6 addrR = rowBase + 5 * regVal s stR + 1 + a.val := by
    rw [hs6_addr_raw, addr_shape]
  have hs6_st : regVal s6 stR = regVal s stR :=
    regVal_frame (stepInstrs.take 6) s stR (avoids_sound (by decide))
  have hs6_mem : s6.mem = s.mem := rfl
  have hs6_addrW : rowBase + 5 * regVal s stR + 1 + a.val < 2 ^ w := by
    rw [← addr_shape]; exact haddr
  -- 3. row load
  let s7 := (Instr.load nxtR addrR).exec s6
  have hs7_nxt : regVal s7 nxtR = (rows[regVal s stR]!).go.get a := by
    change (s6.mem (s6.get addrR)).val = _
    rw [hs6_mem, show s6.get addrR = addr (rowBase + 5 * regVal s stR + 1 + a.val) from
      get_of_regVal s6 addrR _ hs6_addr hs6_addrW, hCell, addr_val hGoW]
  -- 4. output store
  let s8 := (Instr.store outR nxtR).exec s7
  have hs7_out : regVal s7 outR = outBase + pre.length := by
    have h := regVal_frame (stepInstrs.take 7) s outR (avoids_sound (by decide))
    rw [hr.out] at h
    exact h
  have hs7_mem : s7.mem = s.mem := rfl
  have hs8_mem : s8.mem = Function.update s.mem (addr (outBase + pre.length))
      (addr ((rows[regVal s stR]!).go.get a)) := by
    change Function.update s7.mem (s7.get outR) (s7.get nxtR) = _
    rw [hs7_mem,
      show s7.get outR = addr (outBase + pre.length) from
        get_of_regVal s7 outR _ hs7_out houtW,
      show s7.get nxtR = addr ((rows[regVal s stR]!).go.get a) from
        get_of_regVal s7 nxtR _ hs7_nxt hGoW]
  -- 5. state move
  let s9 := (Instr.mov stR nxtR).exec s8
  have hs9_st : regVal s9 stR = (rows[regVal s stR]!).go.get a := by
    change regVal s8 nxtR = _
    exact hs7_nxt
  -- 6. pointer and counter updates
  let s10 := (Instr.bin .add ptrR ptrR oneR).exec s9
  have hs9_ptr : regVal s9 ptrR = textBase + pre.length := by
    have h := regVal_frame (stepInstrs.take 9) s ptrR (avoids_sound (by decide))
    rw [hr.ptr] at h
    exact h
  have hs9_one : regVal s9 oneR = 1 := by
    have h := regVal_frame (stepInstrs.take 9) s oneR (avoids_sound (by decide))
    rw [hr.one] at h
    exact h
  have hs10_ptr : regVal s10 ptrR = textBase + pre.length + 1 := by
    change (CleanRAMArithmetic.add (s9.get ptrR) (s9.get oneR)).val = _
    rw [add_exact _ _ (by
      change regVal s9 ptrR + regVal s9 oneR < 2 ^ w
      rw [hs9_ptr, hs9_one]
      exact inc_bound hTextW (by simp))]
    change regVal s9 ptrR + regVal s9 oneR = _
    rw [hs9_ptr, hs9_one]
  let s11 := (Instr.bin .add outR outR oneR).exec s10
  have hs10_out : regVal s10 outR = outBase + pre.length := by
    have h := regVal_frame (stepInstrs.take 10) s outR (avoids_sound (by decide))
    rw [hr.out] at h
    exact h
  have hs10_one : regVal s10 oneR = 1 := by
    have h := regVal_frame (stepInstrs.take 10) s oneR (avoids_sound (by decide))
    rw [hr.one] at h
    exact h
  have hs11_out : regVal s11 outR = outBase + pre.length + 1 := by
    change (CleanRAMArithmetic.add (s10.get outR) (s10.get oneR)).val = _
    rw [add_exact _ _ (by
      change regVal s10 outR + regVal s10 oneR < 2 ^ w
      rw [hs10_out, hs10_one]
      exact inc_bound hOutW (by simp))]
    change regVal s10 outR + regVal s10 oneR = _
    rw [hs10_out, hs10_one]
  let t := (Instr.bin .sub cntR cntR oneR).exec s11
  have hs11_cnt : regVal s11 cntR = (a :: rest).length := by
    have h := regVal_frame (stepInstrs.take 11) s cntR (avoids_sound (by decide))
    rw [hr.count] at h
    exact h
  have hs11_one : regVal s11 oneR = 1 := by
    have h := regVal_frame (stepInstrs.take 11) s oneR (avoids_sound (by decide))
    rw [hr.one] at h
    exact h
  have ht_cnt : regVal t cntR = rest.length := by
    change (CleanRAMArithmetic.sub (s11.get cntR) (s11.get oneR)).val = _
    rw [sub_exact]
    change regVal s11 cntR - regVal s11 oneR = _
    rw [hs11_cnt, hs11_one]
    simp
  have ht_st : regVal t stR = (rows[regVal s stR]!).go.get a := by
    have h := regVal_frame ((stepInstrs.drop 9).take 3) s9 stR (avoids_sound (by decide))
    exact h.trans hs9_st
  have ht_ptr : regVal t ptrR = textBase + pre.length + 1 := by
    have h12 := regVal_frame ((stepInstrs.drop 11).take 1) s11 ptrR (avoids_sound (by decide))
    have h11 := regVal_frame ((stepInstrs.drop 10).take 1) s10 ptrR (avoids_sound (by decide))
    exact h12.trans (h11.trans hs10_ptr)
  have ht_out : regVal t outR = outBase + pre.length + 1 := by
    have h12 := regVal_frame ((stepInstrs.drop 11).take 1) s11 outR (avoids_sound (by decide))
    exact h12.trans hs11_out
  have ht_one : regVal t oneR = 1 := by
    have h := regVal_frame stepInstrs s oneR (avoids_sound (by decide))
    rw [hr.one] at h
    exact h
  have ht_rowBase : regVal t rowBaseR = rowBase := by
    have h := regVal_frame stepInstrs s rowBaseR (avoids_sound (by decide))
    rw [hr.rowBaseVal] at h
    exact h
  have ht_mem : t.mem = s8.mem := rfl
  have ht_bits : t.bits = s.bits := rfl
  -- store frame
  have hframe_row : ∀ x, rowBase ≤ x → x < rowBase + 5 * N →
      t.mem (addr x) = s.mem (addr x) := by
    intro x hx0 hx1
    have hne : (addr x : Word w) ≠ addr (outBase + pre.length) := by
      intro heq
      have hxw : x < 2 ^ w := lt_of_lt_le hx1 hRowW
      have hnat : x = outBase + pre.length := (addr_inj hxw houtW).1 heq
      exact (hDisRO.ne (x := x) (y := outBase + pre.length) ⟨hx0, hx1⟩
        ⟨Nat.le_add_right _ _, out_lt_total (by simp)⟩) hnat
    rw [ht_mem, hs8_mem, Function.update_of_ne hne]
  have hframe_text : ∀ x, textBase ≤ x → x < textBase + pre.length + (a :: rest).length →
      t.mem (addr x) = s.mem (addr x) := by
    intro x hx0 hx1
    have hx1' : x < textBase + (pre.length + (a :: rest).length) := by
      rw [← Nat.add_assoc]; exact hx1
    have hTextW' : textBase + (pre.length + (a :: rest).length) < 2 ^ w := by
      rw [← Nat.add_assoc]; exact hTextW
    have hne : (addr x : Word w) ≠ addr (outBase + pre.length) := by
      intro heq
      have hxw : x < 2 ^ w := lt_of_lt_add_bound hx1' hTextW'
      have hnat : x = outBase + pre.length := (addr_inj hxw houtW).1 heq
      exact (hDisTO.ne (x := x) (y := outBase + pre.length) ⟨hx0, hx1'⟩
        ⟨Nat.le_add_right _ _, out_lt_total (by simp)⟩) hnat
    rw [ht_mem, hs8_mem, Function.update_of_ne hne]
  have hout_old : ∀ i, i < pre.length →
      t.mem (addr (outBase + i)) = s.mem (addr (outBase + i)) := by
    intro i hi
    have hne : (addr (outBase + i) : Word w) ≠ addr (outBase + pre.length) := by
      intro heq
      have h1 : outBase + i < 2 ^ w := out_index_lt hi hOutW
      have h2 := (addr_inj h1 houtW).1 heq
      omega
    rw [ht_mem, hs8_mem, Function.update_of_ne hne]
  have hout_new : t.mem (addr (outBase + pre.length)) =
      addr ((rows[regVal s stR]!).go.get a) := by
    rw [ht_mem, hs8_mem, Function.update_self]
  refine ⟨t, ?_, ?_, ht_bits, ?_⟩
  · have h : Runs body s t 25 := body_runs s
    exact h
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ht_cnt
    · rw [ht_ptr]
      simp only [List.length_append, List.length_singleton]
      exact Nat.add_assoc _ _ _
    · rw [ht_out]
      simp only [List.length_append, List.length_singleton]
      exact Nat.add_assoc _ _ _
    · rw [ht_st, scanRows_append, hr.state]
      simp [scanRows]
    · rw [ht_st]; exact hGoLt
    · exact ht_one
    · exact ht_rowBase
    · refine ⟨hr.rowsLay.1, hr.rowsLay.2.1, ?_, ?_, hr.rowsLay.2.2.2.2⟩
      · intro i hi
        rw [hframe_row (rowBase + 5 * i) (by omega) (by omega)]
        exact hr.rowsLay.2.2.1 i hi
      · intro i hi b
        rw [hframe_row (rowBase + 5 * i + 1 + b.val) (by omega) (by omega)]
        exact hr.rowsLay.2.2.2.1 i hi b
    · intro j hj
      have hle : j ≤ pre.length := Nat.lt_succ_iff.mp (by simpa using hj)
      rcases Nat.lt_or_eq_of_le hle with hj' | rfl
      · rw [hframe_text (textBase + j) (by omega) (by omega)]
        have hidx : (pre ++ [a])[j]! = pre[j]! := getElem!_append_left pre [a] j hj'
        rw [hidx]
        exact hr.textDone j hj'
      · rw [hframe_text (textBase + pre.length) (Nat.le_add_right _ _)
          (Nat.lt_add_of_pos_right (by simp))]
        have h0 := hr.textRest 0 (by simp)
        simp only [Nat.add_zero, List.getElem!_cons_zero] at h0
        rw [h0, getElem!_concat_last]
    · intro j hj
      have hidx : textBase + (pre ++ [a]).length + j = textBase + pre.length + (j + 1) := by
        rw [List.length_append, List.length_singleton]
        ring
      rw [hidx, hframe_text (textBase + pre.length + (j + 1)) (le_add_mid _ _ _)
        (Nat.add_lt_add_left (Nat.succ_lt_succ hj) _)]
      have h := hr.textRest (j + 1) (by simpa using Nat.succ_lt_succ hj)
      simpa using h
    · intro i hi
      have hle : i ≤ pre.length := Nat.lt_succ_iff.mp (by simpa using hi)
      rcases Nat.lt_or_eq_of_le hle with hi' | rfl
      · rw [show (statesFrom rows st0 (pre ++ [a]))[i]! = (statesFrom rows st0 pre)[i]! from ?_]
        · rw [hout_old i hi']
          exact hr.outDone i hi'
        · rw [statesFrom_append]
          exact getElem!_append_left _ _ i (by rw [statesFrom_length]; exact hi')
      · rw [hout_new]
        have hnew : (statesFrom rows st0 (pre ++ [a]))[pre.length]! =
            (rows[regVal s stR]!).go.get a := by
          rw [statesFrom_append, statesFrom_singleton]
          rw [getElem!_append_at _ _ pre.length (statesFrom_length rows st0 pre).symm]
          exact congrArg (fun q => rows[q]!.go.get a) hr.state.symm
        rw [hnew]
  · intro b hb
    rw [ht_mem, hs8_mem, Function.update_of_ne hb]

/-- Full streaming loop: one iteration per text symbol.  At the end the
output region contains exactly `statesFrom rows st0 text`, the state
register holds `scanRows rows st0 text`, the row table and the text buffer
are preserved, and the exact cost is `26 * text.length + 1`. -/
theorem loop_runs {w : ℕ} (s : State w) (rows : Array Row)
    (N rowBase textBase outBase st0 : ℕ) (pre xs : List Sym)
    (hr : Ready s rows N rowBase textBase outBase st0 pre xs)
    (hRowW : rowBase + 5 * N ≤ 2 ^ w)
    (hTextW : textBase + pre.length + xs.length < 2 ^ w)
    (hOutW : outBase + pre.length + xs.length < 2 ^ w)
    (hDisTO : RangeDisjoint textBase (pre.length + xs.length)
      outBase (pre.length + xs.length))
    (hDisRO : RangeDisjoint rowBase (5 * N) outBase (pre.length + xs.length)) :
    ∃ t, Runs code s t (26 * xs.length + 1) ∧
      Ready t rows N rowBase textBase outBase st0 (pre ++ xs) [] ∧ t.bits = s.bits ∧
      (∀ b : Word w, b.val < outBase+pre.length ∨ outBase+pre.length+xs.length ≤ b.val →
        t.mem b=s.mem b) := by
  induction xs generalizing s pre with
  | nil =>
    refine ⟨s, ?_, ?_, rfl, fun _ _ => rfl⟩
    · simpa [code] using Runs.done hr.count
    · simpa [List.append_nil] using hr
  | cons a rest ih =>
    obtain ⟨u, hu, hready, hub, huf⟩ := body_step s rows N rowBase textBase outBase st0 pre a rest hr
      hRowW hTextW hOutW hDisTO hDisRO
    have hlenEq : (pre ++ [a]).length + rest.length = pre.length + (a :: rest).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    obtain ⟨t, ht, htready, htb, htf⟩ := ih u (pre ++ [a]) hready
      (by rw [Nat.add_assoc, hlenEq, ← Nat.add_assoc]; exact hTextW)
      (by rw [Nat.add_assoc, hlenEq, ← Nat.add_assoc]; exact hOutW)
      (by rw [hlenEq]; exact hDisTO)
      (by rw [hlenEq]; exact hDisRO)
    have hgo : (s.get cntR).val ≠ 0 := by
      change regVal s cntR ≠ 0
      rw [hr.count]
      simp
    refine ⟨t, ?_, ?_, htb.trans hub, ?_⟩
    · have hrun := Runs.more hgo hu ht
      simpa [code, show 1 + 25 + (26 * rest.length + 1) = 26 * (rest.length + 1) + 1 by omega]
        using hrun
    · simpa only [List.append_assoc, List.singleton_append] using htready
    · intro b hb
      have hb' : b.val < outBase+(pre ++ [a]).length ∨
          outBase+(pre ++ [a]).length+rest.length ≤ b.val := by
        rcases hb with h|h
        · left
          simp only [List.length_append, List.length_singleton]
          omega
        · right
          rw [Nat.add_assoc, hlenEq, ← Nat.add_assoc]
          exact h
      have hne : b ≠ addr (outBase+pre.length) := by
        intro he
        have hv := congrArg Fin.val he
        rw [addr_val (show outBase+pre.length<2^w by omega)] at hv
        simp only [List.length_cons] at hb
        omega
      exact (htf b hb').trans (huf b hne)

/-- Concrete endpoint from the initial streaming registers. -/
theorem stream_runs {w : ℕ} (s : State w) (rows : Array Row)
    (N rowBase textBase outBase st0 : ℕ) (text : List Sym) (hst0 : st0 < N)
    (hcnt : regVal s cntR = text.length)
    (hptr : regVal s ptrR = textBase)
    (hout : regVal s outR = outBase)
    (hstate : regVal s stR = st0)
    (hone : regVal s oneR = 1)
    (hrowb : regVal s rowBaseR = rowBase)
    (hrows : RowsLay s.mem rowBase N rows)
    (htext : ∀ j, j < text.length → s.mem (addr (textBase + j)) = addr (text[j]!.val))
    (hRowW : rowBase + 5 * N ≤ 2 ^ w)
    (hTextW : textBase + text.length < 2 ^ w)
    (hOutW : outBase + text.length < 2 ^ w)
    (hDisTO : RangeDisjoint textBase text.length outBase text.length)
    (hDisRO : RangeDisjoint rowBase (5 * N) outBase text.length) :
    ∃ t, Runs code s t (26 * text.length + 1) ∧ t.bits = s.bits ∧
      regVal t stR = scanRows rows st0 text ∧
      (∀ i, i < text.length →
        t.mem (addr (outBase + i)) = addr ((statesFrom rows st0 text)[i]!)) ∧
      (∀ j, j < text.length → t.mem (addr (textBase + j)) = s.mem (addr (textBase + j))) ∧
      RowsLay t.mem rowBase N rows ∧
      (∀ b : Word w, b.val < outBase ∨ outBase+text.length ≤ b.val → t.mem b=s.mem b) := by
  have hr : Ready s rows N rowBase textBase outBase st0 [] text :=
    ⟨by simpa using hcnt, by simpa using hptr, by simpa using hout,
     hstate, by rw [hstate]; exact hst0, hone, hrowb, hrows,
     (by intro j hj; simp at hj),
     (by intro j hj; simpa using htext j hj),
     (by intro i hi; simp at hi)⟩
  obtain ⟨t, ht, htready, hbits, hframe⟩ := loop_runs s rows N rowBase textBase outBase st0 [] text hr
    hRowW (by simpa using hTextW) (by simpa using hOutW)
    (by simpa using hDisTO) (by simpa using hDisRO)
  refine ⟨t, by simpa using ht, hbits, htready.state, htready.outDone, ?_, htready.rowsLay, by simpa using hframe⟩
  intro j hj
  have h1 : t.mem (addr (textBase + j)) = addr (text[j]!.val) :=
    htready.textDone j (by simpa using hj)
  exact h1.trans (htext j hj).symm

#check @body_step
#check @loop_runs
#check @stream_runs
#print axioms body_step
#print axioms loop_runs
#print axioms stream_runs

end AssemblyP1.CleanRAMStreamStep5
