import AssemblyP1.CleanSuffixRAMWalkStep

/-!
# Suffix redirect loop on the eight-cell RAM layout with an arbitrary row base

Issue #506, clean model only.  This module continues the fixed word-RAM
refinement of the suffix automaton beyond the complete missing-transition
walk.  It implements the redirect loop of `redirectA` (retarget the `c`
transitions on the suffix chain from `p` that point to `q` into `clone`),
using the existing eight-cell row layout: `len`, `link`, and four encoded
transition slots.

Two points distinguish this from the earlier walk loop:

* the encoded store occupies a region based at an arbitrary word address
  held in a register, so the block composes with shared memory that holds
  other data;
* every statement is a region/frame statement (`MemFrame`), never
  `s.mem = memOf a`.

The main theorem `redirect_loop_runs` gives an actual `Runs` derivation for
the fixed loop, with the final array, stop state and write count equal to
`redirectA`'s result, preservation of memory outside the store region, and
the amortized charge `30*(K-cnt+1)+1` where `K-cnt` is the number of
performed redirect writes.  Register 31 is never written.

No semantic end-position result is re-proved or assumed here.
-/

set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMRedirect

open CleanRAMArithmetic CleanRAMMachine
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayWalk CleanSuffixRuntime
open AssemblyP1.CleanSuffixRAMWalk CleanSuffixRAMWalkLoop

variable {N : ℕ} [NeZero N] {w : ℕ}

/-! ## Registers -/

/-- Row base of the encoded store in shared memory. -/
def rBase : Reg := 13
/-- `q+1`, the encoded redirect target. -/
def rQ1 : Reg := 14

attribute [local simp] rP rC rCur rFuel rCnt rAddr rTmp rTmp2 rZero rOne rStride rTwo rCur1
  rBase rQ1

/-! ## Region agreement (frame)

`MemFrame base a m` says that memory `m` agrees with the encoded array `a`
on the store region `[base, base+8*N)`.  Nothing is said outside, so this
is usable when the store shares memory with other data. -/

/-- Address range occupied by the encoded store at row base `base`. -/
def Region (N : ℕ) (base : ℕ) (addr : Word w) : Prop :=
  base ≤ addr.val ∧ addr.val < base + rowStride * N

/-- Region agreement of memory with the encoded array. -/
def MemFrame (base : ℕ) (a : Arr N) (m : Word w → Word w) : Prop :=
  ∀ (p : Fin N) (off : ℕ), off < rowStride →
    m (encode w (base + rowStride * p.val + off)) = encode w (fieldOf (a.get p) off)

/-! ## Address facts -/

omit [NeZero N] in
theorem row_addr_lt {base : ℕ} (hfit : base + rowStride * N ≤ 2 ^ w)
    (p : Fin N) (off : ℕ) (hoff : off < rowStride) :
    base + rowStride * p.val + off < 2 ^ w := by
  have hp := p.isLt
  unfold rowStride at *
  omega

omit [NeZero N] in
theorem region_row {base : ℕ} (hfit : base + rowStride * N ≤ 2 ^ w)
    (p : Fin N) (off : ℕ) (hoff : off < rowStride) :
    Region N base (encode w (base + rowStride * p.val + off)) := by
  have hlt := row_addr_lt hfit p off hoff
  unfold Region
  rw [encode_exact _ _ hlt]
  constructor
  · omega
  · have hp := p.isLt
    unfold rowStride at *
    omega

omit [NeZero N] in
/-- Distinct cells of the region have distinct addresses. -/
theorem row_addr_inj {base : ℕ} {p p' : Fin N} {off off' : ℕ}
    (hoff : off < rowStride) (hoff' : off' < rowStride)
    (h : base + rowStride * p.val + off = base + rowStride * p'.val + off') :
    p = p' ∧ off = off' := by
  have h' : rowStride * p.val + off = rowStride * p'.val + off' := by omega
  have h1 : p.val = p'.val := by
    have := congrArg (· / rowStride) h'
    rwa [Nat.mul_add_div (by unfold rowStride; omega), Nat.div_eq_of_lt hoff,
      Nat.mul_add_div (by unfold rowStride; omega), Nat.div_eq_of_lt hoff'] at this
  have h2 : off = off' := by
    have := congrArg (· % rowStride) h'
    rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt hoff,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hoff'] at this
  exact ⟨Fin.ext h1, h2⟩

omit [NeZero N] in
theorem rowStride_pos : 0 < rowStride := by decide

omit [NeZero N] in
theorem two_add_val_lt (c : Fin 4) : 2 + c.val < rowStride := by
  have := c.isLt
  unfold rowStride
  omega

/-! ## Row reads and writes under a frame -/

theorem read_next {base : ℕ} {a : Arr N} {m : Word w → Word w}
    (hf : MemFrame base a m) (hfit : base + rowStride * N ≤ 2 ^ w)
    (p : Fin N) (c : Fin 4) :
    (m (encode w (base + rowStride * p.val + (2 + c.val)))).val =
      optVal ((a.get p).next c) := by
  have hN : rowStride * N ≤ 2 ^ w := by omega
  have h := hf p (2 + c.val) (two_add_val_lt c)
  rw [fieldOf_next] at h
  rw [h]
  exact encode_exact _ _ (optVal_lt a p c hN)

theorem read_link {base : ℕ} {a : Arr N} {m : Word w → Word w}
    (hf : MemFrame base a m) (hfit : base + rowStride * N ≤ 2 ^ w) (p : Fin N) :
    (m (encode w (base + rowStride * p.val + 1))).val = (a.get p).link.val := by
  have h := hf p 1 (by decide)
  rw [h]
  show (encode w ((a.get p).link.val)).val = (a.get p).link.val
  rw [encode_exact _ _ (by
    have hN : rowStride * N ≤ 2 ^ w := by omega
    have hlt := N_lt (N := N) hN
    have := (a.get p).link.isLt
    omega)]

omit [NeZero N] in
/-- One addressed store at a transition slot turns the frame for `a` into
the frame for `setTransA a p c t`. -/
theorem memFrame_setTrans {base : ℕ} {a : Arr N} {m : Word w → Word w}
    (hf : MemFrame base a m) (hfit : base + rowStride * N ≤ 2 ^ w)
    (p : Fin N) (c : Fin 4) (t : Fin N) :
    MemFrame base (setTransA a p c t)
      (Function.update m (encode w (base + rowStride * p.val + (2 + c.val)))
        (encode w (t.val + 1))) := by
  intro p' off' hoff'
  by_cases hsame : p' = p ∧ off' = 2 + c.val
  · obtain ⟨rfl, rfl⟩ := hsame
    rw [Function.update_self, fieldOf_setTransA_self_next]
  · rw [Function.update_of_ne]
    · by_cases hp : p' = p
      · rw [hp]
        have hoffne : off' ≠ 2 + c.val := fun h => hsame ⟨hp, h⟩
        rw [fieldOf_setTransA_self_other a p c t off' hoffne]
        exact hf p off' hoff'
      · rw [fieldOf_setTransA_ne a p p' c t hp off']
        exact hf p' off' hoff'
    · intro he
      have he' : base + rowStride * p'.val + off' =
          base + rowStride * p.val + (2 + c.val) := by
        have hv := congrArg Fin.val he
        rwa [encode_exact _ _ (row_addr_lt hfit p' off' hoff'),
          encode_exact _ _ (row_addr_lt hfit p (2 + c.val) (two_add_val_lt c))] at hv
      exact hsame (row_addr_inj hoff' (two_add_val_lt c) he')

omit [NeZero N] in
/-- The addressed store of a transition slot does not touch memory outside
the store region. -/
theorem update_outside {base : ℕ} (hfit : base + rowStride * N ≤ 2 ^ w)
    {m : Word w → Word w} (p : Fin N) (c : Fin 4) (t : Fin N)
    {addr : Word w} (hout : ¬ Region N base addr) :
    Function.update m (encode w (base + rowStride * p.val + (2 + c.val)))
        (encode w (t.val + 1)) addr = m addr := by
  apply Function.update_of_ne
  intro he
  exact hout (he ▸ region_row hfit p (2 + c.val) (two_add_val_lt c))

/-! ## The base-aware row read block -/

def readRow : List Instr :=
  [.bin .mul rAddr rP rStride,
   .bin .add rAddr rAddr rBase,
   .bin .add rTmp rC rTwo,
   .bin .add rTmp2 rAddr rTmp,
   .load rTmp rTmp2]

/-- The redirect test: one word equality of the loaded transition with `q+1`. -/
def readEq : List Instr := readRow ++ [.bin .eq rTmp rTmp rQ1]

theorem eq_frame (r : Reg) (hr : r ≠ rTmp) (s : CleanRAMMachine.State w) :
    regVal ((Instr.bin .eq rTmp rTmp rQ1).exec s) r = regVal s r := by
  simp only [Instr.exec]
  exact at_put_other _ _ _ _ hr

theorem optVal_eq_succ_iff (o : Option (Fin N)) (q : Fin N) :
    optVal o = q.val + 1 ↔ o = some q := by
  cases o with
  | none => simp [optVal]
  | some r => simp only [optVal, Fin.ext_iff, Option.some.injEq, Nat.add_right_cancel_iff]

theorem readRow_spec (s : CleanRAMMachine.State w) (base : ℕ) (a : Arr N)
    (p : Fin N) (c : Fin 4) (hfit : base + rowStride * N ≤ 2 ^ w)
    (hmem : MemFrame base a s.mem) (hp : regVal s rP = p.val)
    (hc : regVal s rC = c.val)
    (hbase : regVal s rBase = base) (hstride : regVal s rStride = rowStride)
    (htwo : regVal s rTwo = 2) :
    regVal (execBlock readRow s) rAddr = base + rowStride * p.val ∧
    regVal (execBlock readRow s) rTmp2 = base + rowStride * p.val + 2 + c.val ∧
    regVal (execBlock readRow s) rTmp = optVal ((a.get p).next c) ∧
    (execBlock readRow s).mem = s.mem ∧
    regVal (execBlock readRow s) rP = p.val ∧
    regVal (execBlock readRow s) rC = c.val ∧
    regVal (execBlock readRow s) rBase = base ∧
    regVal (execBlock readRow s) rStride = rowStride ∧
    regVal (execBlock readRow s) rTwo = 2 ∧
    regVal (execBlock readRow s) rOne = regVal s rOne ∧
    regVal (execBlock readRow s) rQ1 = regVal s rQ1 ∧
    regVal (execBlock readRow s) rCur = regVal s rCur ∧
    regVal (execBlock readRow s) rCur1 = regVal s rCur1 ∧
    regVal (execBlock readRow s) rCnt = regVal s rCnt ∧
    regVal (execBlock readRow s) rFuel = regVal s rFuel ∧
    regVal (execBlock readRow s) (31 : Reg) = regVal s (31 : Reg) := by
  have hN : rowStride * N ≤ 2 ^ w := by omega
  let u1 := (Instr.bin .mul rAddr rP rStride).exec s
  let u2 := (Instr.bin .add rAddr rAddr rBase).exec u1
  let u3 := (Instr.bin .add rTmp rC rTwo).exec u2
  let u4 := (Instr.bin .add rTmp2 rAddr rTmp).exec u3
  let u5 := (Instr.load rTmp rTmp2).exec u4
  have h5 : execBlock readRow s = u5 := rfl
  have hu1_addr : regVal u1 rAddr = rowStride * p.val := by
    change (CleanRAMArithmetic.mul (s.get rP) (s.get rStride)).val = _
    rw [mul_exact _ _ (by
      change regVal s rP * regVal s rStride < 2 ^ w
      rw [hp, hstride]
      simpa [Nat.mul_comm] using stride_mul_lt p hN)]
    change regVal s rP * regVal s rStride = _
    rw [hp, hstride, Nat.mul_comm]
  have hu1_p : regVal u1 rP = p.val := by
    simpa [u1, Instr.exec, at_put_other] using hp
  have hu1_c : regVal u1 rC = c.val := by
    have h : regVal u1 rC = regVal s rC := by
      simp only [u1, Instr.exec]
      rw [at_put_other _ _ _ _ (by decide)]
    rw [h, hc]
  have hu1_base : regVal u1 rBase = base := by
    simpa [u1, Instr.exec, at_put_other] using hbase
  have hu1_stride : regVal u1 rStride = rowStride := by
    simpa [u1, Instr.exec, at_put_other] using hstride
  have hu1_two : regVal u1 rTwo = 2 := by
    simpa [u1, Instr.exec, at_put_other] using htwo
  have hu2_addr : regVal u2 rAddr = base + rowStride * p.val := by
    change (CleanRAMArithmetic.add (u1.get rAddr) (u1.get rBase)).val = _
    rw [add_exact _ _ (by
      change regVal u1 rAddr + regVal u1 rBase < 2 ^ w
      rw [hu1_addr, hu1_base]
      have hp' := p.isLt
      unfold rowStride at *
      omega)]
    change regVal u1 rAddr + regVal u1 rBase = _
    rw [hu1_addr, hu1_base]
    omega
  have hu2_p : regVal u2 rP = p.val := by
    simpa [u2, Instr.exec, at_put_other] using hu1_p
  have hu2_c : regVal u2 rC = c.val := by
    have h : regVal u2 rC = regVal u1 rC := by
      simp only [u2, Instr.exec]
      rw [at_put_other _ _ _ _ (by decide)]
    rw [h, hu1_c]
  have hu2_base : regVal u2 rBase = base := by
    simpa [u2, Instr.exec, at_put_other] using hu1_base
  have hu2_stride : regVal u2 rStride = rowStride := by
    simpa [u2, Instr.exec, at_put_other] using hu1_stride
  have hu2_two : regVal u2 rTwo = 2 := by
    simpa [u2, Instr.exec, at_put_other] using hu1_two
  have hu3_tmp : regVal u3 rTmp = c.val + 2 := by
    change (CleanRAMArithmetic.add (u2.get rC) (u2.get rTwo)).val = _
    rw [add_exact _ _ (by
      change regVal u2 rC + regVal u2 rTwo < 2 ^ w
      rw [hu2_c, hu2_two]
      exact small_lt hN _ (by omega))]
    change regVal u2 rC + regVal u2 rTwo = _
    rw [hu2_c, hu2_two]
  have hu3_addr : regVal u3 rAddr = base + rowStride * p.val := by
    simpa [u3, Instr.exec, at_put_other] using hu2_addr
  have hu4_tmp2 : regVal u4 rTmp2 = base + rowStride * p.val + 2 + c.val := by
    change (CleanRAMArithmetic.add (u3.get rAddr) (u3.get rTmp)).val = _
    rw [add_exact _ _ (by
      change regVal u3 rAddr + regVal u3 rTmp < 2 ^ w
      rw [hu3_addr, hu3_tmp]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        row_addr_lt hfit p (2 + c.val) (two_add_val_lt c))]
    change regVal u3 rAddr + regVal u3 rTmp = _
    rw [hu3_addr, hu3_tmp]
    ring
  have hu4_mem : u4.mem = s.mem := by
    simp [u4, u3, u2, u1, Instr.exec, State.put]
  have hu4_tmp2_enc : u4.get rTmp2 =
      encode w (base + rowStride * p.val + (2 + c.val)) := by
    apply get_of_regVal u4 rTmp2 _ ?_ (row_addr_lt hfit p (2 + c.val) (two_add_val_lt c))
    rw [hu4_tmp2]
    omega
  have hu5_tmp : regVal u5 rTmp = optVal ((a.get p).next c) := by
    change (u4.mem (u4.get rTmp2)).val = _
    rw [hu4_tmp2_enc, hu4_mem]
    exact read_next hmem hfit p c
  rw [h5]
  refine ⟨?_, ?_, hu5_tmp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [u5, u4, u3, u2, u1, Instr.exec, at_put_other] using hu2_addr
  · simpa [u5, u4, u3, u2, u1, Instr.exec, at_put_other] using hu4_tmp2
  · simp [u5, u4, u3, u2, u1, Instr.exec, State.put]
  · simpa [u5, u4, u3, u2, u1, Instr.exec, at_put_other] using hu2_p
  · simpa [u5, u4, u3, u2, u1, Instr.exec, at_put_other] using hu2_c
  · simpa [u5, u4, u3, u2, u1, Instr.exec, at_put_other] using hu2_base
  · simpa [u5, u4, u3, u2, u1, Instr.exec, at_put_other] using hu2_stride
  · simpa [u5, u4, u3, u2, u1, Instr.exec, at_put_other] using hu2_two
  · simp only [u5, u4, u3, u2, u1, Instr.exec]
    repeat rw [at_put_other _ _ _ _ (by decide)]
  · simp only [u5, u4, u3, u2, u1, Instr.exec]
    repeat rw [at_put_other _ _ _ _ (by decide)]
  · simp only [u5, u4, u3, u2, u1, Instr.exec]
    repeat rw [at_put_other _ _ _ _ (by decide)]
  · simp only [u5, u4, u3, u2, u1, Instr.exec]
    repeat rw [at_put_other _ _ _ _ (by decide)]
  · simp only [u5, u4, u3, u2, u1, Instr.exec]
    repeat rw [at_put_other _ _ _ _ (by decide)]
  · simp only [u5, u4, u3, u2, u1, Instr.exec]
    repeat rw [at_put_other _ _ _ _ (by decide)]
  · simp only [u5, u4, u3, u2, u1, Instr.exec]
    repeat rw [at_put_other _ _ _ _ (by decide)]

/-! ## The redirect test block -/

theorem eq_val (x y : Word w) (hone : 1 < 2 ^ w) :
    (Bin.eq.eval x y).val = if x = y then 1 else 0 := by
  change (encode w (if x = y then 1 else 0)).val = _
  split
  · exact encode_exact _ _ hone
  · exact encode_exact _ _ (by positivity)

theorem optVal_bound (q : Option (Fin N)) (hN : rowStride * N ≤ 2 ^ w) :
    optVal q < 2^w := by
  cases q with
  | none => simp [optVal]
  | some q =>
    have := q.isLt
    have := N_lt (N := N) hN
    simp only [optVal]
    omega

theorem optVal_inj {q r : Option (Fin N)} (h : optVal q = optVal r) : q = r := by
  cases q with
  | none =>
    cases r with
    | none => rfl
    | some r => simp [optVal] at h
  | some q =>
    cases r with
    | none => simp [optVal] at h
    | some r =>
      apply congrArg some
      apply Fin.ext
      change q.val+1=r.val+1 at h
      omega

theorem readEq_spec (s : CleanRAMMachine.State w) (base : ℕ) (a : Arr N)
    (p : Fin N) (c : Fin 4) (q : Option (Fin N)) (hfit : base + rowStride * N ≤ 2 ^ w)
    (hmem : MemFrame base a s.mem) (hp : regVal s rP = p.val)
    (hc : regVal s rC = c.val) (hbase : regVal s rBase = base)
    (hq1 : regVal s rQ1 = optVal q) (hstride : regVal s rStride = rowStride)
    (htwo : regVal s rTwo = 2) :
    (execBlock readEq s).mem = s.mem ∧
    regVal (execBlock readEq s) rTmp =
      (if (a.get p).next c = q then 1 else 0) ∧
    regVal (execBlock readEq s) rTmp2 = base + rowStride * p.val + 2 + c.val ∧
    regVal (execBlock readEq s) rAddr = base + rowStride * p.val ∧
    regVal (execBlock readEq s) rP = p.val ∧
    regVal (execBlock readEq s) rC = c.val ∧
    regVal (execBlock readEq s) rBase = base ∧
    regVal (execBlock readEq s) rQ1 = optVal q ∧
    regVal (execBlock readEq s) rStride = rowStride ∧
    regVal (execBlock readEq s) rTwo = 2 ∧
    regVal (execBlock readEq s) rOne = regVal s rOne ∧
    regVal (execBlock readEq s) rCur = regVal s rCur ∧
    regVal (execBlock readEq s) rCur1 = regVal s rCur1 ∧
    regVal (execBlock readEq s) rCnt = regVal s rCnt ∧
    regVal (execBlock readEq s) rFuel = regVal s rFuel ∧
    regVal (execBlock readEq s) (31 : Reg) = regVal s (31 : Reg) := by
  have hN : rowStride * N ≤ 2 ^ w := by omega
  obtain ⟨haddr, htmp2, htmp, hmemrow, hP, hC, hBase, hStride, hTwo, hOne,
    hQ1, hCur, hCur1, hCnt, hFuel, h31⟩ :=
    readRow_spec s base a p c hfit hmem hp hc hbase hstride htwo
  have heq : execBlock readEq s =
      (Instr.bin .eq rTmp rTmp rQ1).exec (execBlock readRow s) := by
    simp [readEq, execBlock, List.foldl_append]
  rw [heq]
  have hx : (execBlock readRow s).get rTmp = encode w (optVal ((a.get p).next c)) :=
    get_of_regVal _ rTmp _ htmp (optVal_lt a p c hN)
  have hy : (execBlock readRow s).get rQ1 = encode w (optVal q) :=
    get_of_regVal _ rQ1 _ (hQ1.trans hq1)
      (optVal_bound q hN)
  have hflag : regVal ((Instr.bin .eq rTmp rTmp rQ1).exec (execBlock readRow s)) rTmp =
      (if (a.get p).next c = q then 1 else 0) := by
    change (Bin.eq.eval ((execBlock readRow s).get rTmp)
      ((execBlock readRow s).get rQ1)).val = _
    rw [hx, hy, eq_val _ _ (by have := eight_le (N := N) hN; omega)]
    by_cases h : (a.get p).next c = q
    · rw [ite_eq_left h, ite_eq_left]
      rw [h]
    · rw [ite_eq_right h, ite_eq_right]
      intro he
      apply h
      have hv := congrArg Fin.val he
      rw [encode_exact _ _ (optVal_lt a p c hN),
        encode_exact _ _ (optVal_bound q hN)] at hv
      exact optVal_inj hv
  refine ⟨rfl, hflag, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_frame _ (by decide)]; exact htmp2
  · rw [eq_frame _ (by decide)]; exact haddr
  · rw [eq_frame _ (by decide)]; exact hP
  · rw [eq_frame _ (by decide)]; exact hC
  · rw [eq_frame _ (by decide)]; exact hBase
  · rw [eq_frame _ (by decide)]; exact hQ1.trans hq1
  · rw [eq_frame _ (by decide)]; exact hStride
  · rw [eq_frame _ (by decide)]; exact hTwo
  · rw [eq_frame _ (by decide)]; exact hOne
  · rw [eq_frame _ (by decide)]; exact hCur
  · rw [eq_frame _ (by decide)]; exact hCur1
  · rw [eq_frame _ (by decide)]; exact hCnt
  · rw [eq_frame _ (by decide)]; exact hFuel
  · rw [eq_frame _ (by decide)]; exact h31

/-! ## The redirect body -/

def bodyR : Code :=
  .seq (block readEq) (.branch rTmp (.branch rP stepCase zeroCase) stopCase)

/-- One body iteration that stops: the transition is not `q`, so nothing is
written and the fuel is cleared. -/
theorem bodyR_stop (s : CleanRAMMachine.State w) (base : ℕ) (a : Arr N)
    (p _clone : Fin N) (q : Option (Fin N)) (c : Fin 4) (cnt : ℕ)
    (hfit : base + rowStride * N ≤ 2 ^ w)
    (hnext : (a.get p).next c ≠ q)
    (hmem : MemFrame base a s.mem) (hP : regVal s rP = p.val)
    (hc : regVal s rC = c.val) (hbase : regVal s rBase = base)
    (hq1 : regVal s rQ1 = optVal q) (hstride : regVal s rStride = rowStride)
    (htwo : regVal s rTwo = 2) (hcnt : regVal s rCnt = cnt) :
    ∃ t k, Runs bodyR s t k ∧ t.mem = s.mem ∧ regVal t rP = p.val ∧
      regVal t rCnt = cnt ∧ regVal t rFuel = 0 ∧ regVal t rBase = base ∧
      regVal t rQ1 = optVal q ∧
      regVal t (31 : Reg) = regVal s (31 : Reg) ∧ t.bits = s.bits ∧
      (∀ addr, ¬ Region N base addr → t.mem addr = s.mem addr) ∧ k = 16 := by
  let t1 := execBlock readEq s
  obtain ⟨hmem1, hflag, _, _, hP1, _, hBase1, hQ1_1, _, _, _, _, _, hCnt1, _, h31_1⟩ :=
    readEq_spec (q := q) s base a p c hfit hmem hP hc hbase hq1 hstride htwo
  have hflag0 : (t1.get rTmp).val = 0 := by
    change regVal t1 rTmp = 0
    rw [hflag, ite_eq_right hnext]
  let t2 := (Instr.imm rFuel 0).exec t1
  have hread : Runs (block readEq) s t1 13 := block_runs readEq s
  have hstop : Runs stopCase t1 t2 1 := Runs.prim (.imm rFuel 0) t1
  have hbr : Runs (.branch rTmp (.branch rP stepCase zeroCase) stopCase) t1 t2 2 :=
    Runs.no hflag0 hstop
  have hbody : Runs bodyR s t2 16 := by
    change Runs (.seq (block readEq)
      (.branch rTmp (.branch rP stepCase zeroCase) stopCase)) s t2 (1 + 13 + 2)
    exact Runs.seq hread hbr
  have hfuel2 : regVal t2 rFuel = 0 := by
    change (encode w 0).val = 0
    exact encode_exact _ _ (by positivity)
  refine ⟨t2, 16, hbody, ?_, ?_, ?_, hfuel2, ?_, ?_, ?_, rfl, ?_, rfl⟩
  · rw [show t2.mem = t1.mem from rfl, hmem1]
  · exact hP1
  · rw [show regVal t2 rCnt = regVal t1 rCnt from at_put_other _ _ _ _ (by decide), hCnt1, hcnt]
  · rw [show regVal t2 rBase = regVal t1 rBase from at_put_other _ _ _ _ (by decide), hBase1]
  · rw [show regVal t2 rQ1 = regVal t1 rQ1 from at_put_other _ _ _ _ (by decide), hQ1_1]
  · rw [show regVal t2 (31 : Reg) = regVal t1 (31 : Reg) from at_put_other _ _ _ _ (by decide), h31_1]
  · intro addr _
    rw [show t2.mem = t1.mem from rfl, hmem1]

/-- One body iteration at the root (`p = 0`) with transition `q`: write
`clone` and stop. -/
theorem bodyR_zero (s : CleanRAMMachine.State w) (base : ℕ) (a : Arr N)
    (p clone : Fin N) (q : Option (Fin N)) (c : Fin 4) (cnt : ℕ)
    (hfit : base + rowStride * N ≤ 2 ^ w)
    (hnext : (a.get p).next c = q) (hp : p = 0)
    (hmem : MemFrame base a s.mem) (hP : regVal s rP = p.val)
    (hbase : regVal s rBase = base)
    (hq1 : regVal s rQ1 = optVal q) (hc : regVal s rC = c.val)
    (hcur1 : regVal s rCur1 = clone.val + 1)
    (hcnt : regVal s rCnt = cnt) (hcnt_lt : cnt + 1 < 2 ^ w)
    (hone : regVal s rOne = 1) (htwo : regVal s rTwo = 2)
    (hstride : regVal s rStride = rowStride) :
    ∃ t k, Runs bodyR s t k ∧ MemFrame base (setTransA a p c clone) t.mem ∧
      regVal t rP = 0 ∧ regVal t rCnt = cnt + 1 ∧ regVal t rFuel = 0 ∧
      regVal t rBase = base ∧ regVal t rQ1 = optVal q ∧
      regVal t (31 : Reg) = regVal s (31 : Reg) ∧ t.bits = s.bits ∧
      (∀ addr, ¬ Region N base addr → t.mem addr = s.mem addr) ∧ k = 23 := by
  subst hp
  have hN : rowStride * N ≤ 2 ^ w := by omega
  let t1 := execBlock readEq s
  obtain ⟨hmem1, hflag, htmp2, _, hP1, _, hBase1, hQ1_1, _, _, hOne1, _, hCur1_1,
    hCnt1, _, h31_1⟩ :=
    readEq_spec (q := q) s base a 0 c hfit hmem hP hc hbase hq1 hstride htwo
  have hflag1 : (t1.get rTmp).val ≠ 0 := by
    change regVal t1 rTmp ≠ 0
    rw [hflag, ite_eq_left hnext]
    decide
  have hP10 : (t1.get rP).val = 0 := by
    change regVal t1 rP = 0
    rw [hP1]
    rfl
  let t2 := execBlock zeroL t1
  have hzero : Runs zeroCase t1 t2 7 := by
    have h := block_runs zeroL t1
    simpa [zeroCase_eq, zeroL, t2] using h
  have hbr : Runs (.branch rTmp (.branch rP stepCase zeroCase) stopCase) t1 t2 9 :=
    Runs.yes hflag1 (Runs.no hP10 hzero)
  have hread : Runs (block readEq) s t1 13 := block_runs readEq s
  have hbody : Runs bodyR s t2 23 := by
    change Runs (.seq (block readEq)
      (.branch rTmp (.branch rP stepCase zeroCase) stopCase)) s t2 (1 + 13 + 9)
    exact Runs.seq hread hbr
  have hmem2 : t2.mem = Function.update t1.mem (t1.get rTmp2) (t1.get rCur1) := rfl
  have htmp2_enc : t1.get rTmp2 =
      encode w (base + rowStride * (0 : Fin N).val + (2 + c.val)) :=
    get_of_regVal t1 rTmp2 _ (by rw [htmp2]; omega)
      (row_addr_lt hfit 0 (2 + c.val) (two_add_val_lt c))
  have hcur1_enc : t1.get rCur1 = encode w (clone.val + 1) :=
    get_of_regVal t1 rCur1 _ (hCur1_1.trans hcur1) (by
      have := clone.isLt
      have := N_lt (N := N) hN
      omega)
  have hadd : (CleanRAMArithmetic.add (t1.get rCnt) (t1.get rOne)).val = cnt + 1 := by
    rw [add_exact _ _ (by
      change regVal t1 rCnt + regVal t1 rOne < 2 ^ w
      rw [hCnt1, hOne1, hcnt, hone]
      exact hcnt_lt)]
    change regVal t1 rCnt + regVal t1 rOne = _
    rw [hCnt1, hOne1, hcnt, hone]
  have hcnt2 : regVal t2 rCnt = cnt + 1 := by
    have h : regVal t2 rCnt = (CleanRAMArithmetic.add (t1.get rCnt) (t1.get rOne)).val := by
      simp [t2, zeroL, execBlock, List.foldl, Instr.exec]
      rw [at_put_other _ _ _ _ (by decide), at_put_same]
      rfl
    rw [h, hadd]
  have hfuel2 : regVal t2 rFuel = 0 := by
    have h : regVal t2 rFuel = (encode w 0).val := by
      simp [t2, zeroL, execBlock, List.foldl, Instr.exec]
    rw [h]
    exact encode_exact _ _ (by positivity)
  have hP2 : regVal t2 rP = 0 := by
    have h : regVal t2 rP = regVal t1 rP := by
      simp only [t2, zeroL, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]
      rfl
    rw [h, hP1]
    rfl
  have hBase2 : regVal t2 rBase = base := by
    have h : regVal t2 rBase = regVal t1 rBase := by
      simp only [t2, zeroL, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]
      rfl
    rw [h, hBase1]
  have hQ12 : regVal t2 rQ1 = optVal q := by
    have h : regVal t2 rQ1 = regVal t1 rQ1 := by
      simp only [t2, zeroL, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]
      rfl
    rw [h, hQ1_1]
  have h312 : regVal t2 (31 : Reg) = regVal s (31 : Reg) := by
    rw [show regVal t2 (31 : Reg) = regVal t1 (31 : Reg) from zeroL_r31 t1, h31_1]
  have hmem_final : MemFrame base (setTransA a 0 c clone) t2.mem := by
    rw [hmem2, hmem1, htmp2_enc, hcur1_enc]
    exact memFrame_setTrans hmem hfit 0 c clone
  refine ⟨t2, 23, hbody, hmem_final, hP2, hcnt2, hfuel2, hBase2, hQ12, h312, rfl, ?_, rfl⟩
  intro addr hout
  rw [hmem2, hmem1, htmp2_enc, hcur1_enc]
  exact update_outside hfit 0 c clone hout

/-- One body iteration on a non-root state with transition `q`: write
`clone`, follow the suffix link, count the write and consume fuel. -/
theorem bodyR_write (s : CleanRAMMachine.State w) (base : ℕ) (a : Arr N)
    (p clone : Fin N) (q : Option (Fin N)) (c : Fin 4) (cnt f : ℕ)
    (hfit : base + rowStride * N ≤ 2 ^ w)
    (hnext : (a.get p).next c = q) (hp : p ≠ 0)
    (hmem : MemFrame base a s.mem) (hP : regVal s rP = p.val)
    (hbase : regVal s rBase = base)
    (hq1 : regVal s rQ1 = optVal q) (hc : regVal s rC = c.val)
    (hcur : regVal s rCur = clone.val) (hcur1 : regVal s rCur1 = clone.val + 1)
    (hcnt : regVal s rCnt = cnt) (hcnt_lt : cnt + 1 < 2 ^ w)
    (hfuel : regVal s rFuel = f + 1) (hone : regVal s rOne = 1)
    (htwo : regVal s rTwo = 2) (hstride : regVal s rStride = rowStride) :
    ∃ t k, Runs bodyR s t k ∧ MemFrame base (setTransA a p c clone) t.mem ∧
      regVal t rP = (a.get p).link.val ∧ regVal t rCnt = cnt + 1 ∧
      regVal t rFuel = f ∧ regVal t rCur = clone.val ∧
      regVal t rCur1 = clone.val + 1 ∧ regVal t rC = c.val ∧
      regVal t rBase = base ∧ regVal t rQ1 = optVal q ∧
      regVal t rOne = 1 ∧ regVal t rTwo = 2 ∧ regVal t rStride = rowStride ∧
      regVal t (31 : Reg) = regVal s (31 : Reg) ∧ t.bits = s.bits ∧
      (∀ addr, ¬ Region N base addr → t.mem addr = s.mem addr) ∧ k = 29 := by
  have hN : rowStride * N ≤ 2 ^ w := by omega
  have hpv : p.val ≠ 0 := fun h => hp (Fin.ext (by rw [h]; rfl))
  let t1 := execBlock readEq s
  obtain ⟨hmem1, hflag, htmp2, haddr, hP1, hC1, hBase1, hQ1_1, hStride1, hTwo1,
    hOne1, hCur, hCur1_1, hCnt1, hFuel1, h31_1⟩ :=
    readEq_spec (q := q) s base a p c hfit hmem hP hc hbase hq1 hstride htwo
  have hflag1 : (t1.get rTmp).val ≠ 0 := by
    change regVal t1 rTmp ≠ 0
    rw [hflag, ite_eq_left hnext]
    decide
  have hP1nz : (t1.get rP).val ≠ 0 := by
    change regVal t1 rP ≠ 0
    rw [hP1]
    exact hpv
  let t2 := execBlock stepL t1
  have hstep : Runs stepCase t1 t2 13 := by
    have h := block_runs stepL t1
    simpa [stepCase_eq, stepL, t2] using h
  have hbr : Runs (.branch rTmp (.branch rP stepCase zeroCase) stopCase) t1 t2 15 :=
    Runs.yes hflag1 (Runs.yes hP1nz hstep)
  have hread : Runs (block readEq) s t1 13 := block_runs readEq s
  have hbody : Runs bodyR s t2 29 := by
    change Runs (.seq (block readEq)
      (.branch rTmp (.branch rP stepCase zeroCase) stopCase)) s t2 (1 + 13 + 15)
    exact Runs.seq hread hbr
  have hmem2 : t2.mem = Function.update t1.mem (t1.get rTmp2) (t1.get rCur1) := rfl
  have htmp2_enc : t1.get rTmp2 =
      encode w (base + rowStride * p.val + (2 + c.val)) :=
    get_of_regVal t1 rTmp2 _ (by rw [htmp2]; omega)
      (row_addr_lt hfit p (2 + c.val) (two_add_val_lt c))
  have hcur1_enc : t1.get rCur1 = encode w (clone.val + 1) :=
    get_of_regVal t1 rCur1 _ (hCur1_1.trans hcur1) (by
      have := clone.isLt
      have := N_lt (N := N) hN
      omega)
  have haddr1 : (CleanRAMArithmetic.add (t1.get rAddr) (t1.get rOne)).val =
      base + rowStride * p.val + 1 := by
    rw [add_exact _ _ (by
      change regVal t1 rAddr + regVal t1 rOne < 2 ^ w
      rw [haddr, hOne1, hone]
      exact row_addr_lt hfit p 1 (by decide))]
    change regVal t1 rAddr + regVal t1 rOne = _
    rw [haddr, hOne1, hone]
  have hlink : (t1.mem (encode w (base + rowStride * p.val + 1))).val =
      (a.get p).link.val := by
    rw [hmem1]
    exact read_link hmem hfit p
  have hP2 : regVal t2 rP = (a.get p).link.val := by
    have h : regVal t2 rP =
        (t1.mem (CleanRAMArithmetic.add (t1.get rAddr) (t1.get rOne))).val := by
      simp [t2, stepL, execBlock, List.foldl, Instr.exec, regVal, State.get, State.put, State.write]
      rfl
    rw [h, show CleanRAMArithmetic.add (t1.get rAddr) (t1.get rOne) =
        encode w (base + rowStride * p.val + 1) from
          Fin.ext (by rw [haddr1, encode_exact _ _ (row_addr_lt hfit p 1 (by decide))]), hlink]
  have hadd : (CleanRAMArithmetic.add (t1.get rCnt) (t1.get rOne)).val = cnt + 1 := by
    rw [add_exact _ _ (by
      change regVal t1 rCnt + regVal t1 rOne < 2 ^ w
      rw [hCnt1, hOne1, hcnt, hone]
      exact hcnt_lt)]
    change regVal t1 rCnt + regVal t1 rOne = _
    rw [hCnt1, hOne1, hcnt, hone]
  have hcnt2 : regVal t2 rCnt = cnt + 1 := by
    have h : regVal t2 rCnt = (CleanRAMArithmetic.add (t1.get rCnt) (t1.get rOne)).val := by
      simp [t2, stepL, execBlock, List.foldl, Instr.exec, regVal, State.get, State.put, State.write]
      rfl
    rw [h, hadd]
  have hfuel2 : regVal t2 rFuel = f := by
    have h : regVal t2 rFuel = (CleanRAMArithmetic.sub (t1.get rFuel) (t1.get rOne)).val := by
      simp [t2, stepL, execBlock, List.foldl, Instr.exec, regVal, State.get, State.put, State.write]
      rfl
    rw [h, sub_exact, show (t1.get rFuel).val = f + 1 from hFuel1.trans hfuel,
      show (t1.get rOne).val = 1 from hOne1.trans hone]
    omega
  have hcur2 : regVal t2 rCur = clone.val := by
    have h : regVal t2 rCur = regVal t1 rCur := by
      simp only [t2, stepL, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]
      rfl
    rw [h, hCur, hcur]
  have hcur12 : regVal t2 rCur1 = clone.val + 1 := by
    have h : regVal t2 rCur1 = regVal t1 rCur1 := by
      simp only [t2, stepL, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]
      rfl
    rw [h, hCur1_1, hcur1]
  have hc2 : regVal t2 rC = c.val := by
    have h : regVal t2 rC = regVal t1 rC := by
      simp only [t2, stepL, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]
      rfl
    rw [h, hC1]
  have hBase2 : regVal t2 rBase = base := by
    have h : regVal t2 rBase = regVal t1 rBase := by
      simp only [t2, stepL, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]
      rfl
    rw [h, hBase1]
  have hQ12 : regVal t2 rQ1 = optVal q := by
    have h : regVal t2 rQ1 = regVal t1 rQ1 := by
      simp only [t2, stepL, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]
      rfl
    rw [h, hQ1_1]
  have hOne2 : regVal t2 rOne = 1 := by
    have h : regVal t2 rOne = regVal t1 rOne := by
      simp only [t2, stepL, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]
      rfl
    rw [h, hOne1, hone]
  have hTwo2 : regVal t2 rTwo = 2 := by
    have h : regVal t2 rTwo = regVal t1 rTwo := by
      simp only [t2, stepL, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]
      rfl
    rw [h, hTwo1]
  have hStride2 : regVal t2 rStride = rowStride := by
    have h : regVal t2 rStride = regVal t1 rStride := by
      simp only [t2, stepL, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]
      rfl
    rw [h, hStride1]
  have h31_2 : regVal t2 (31 : Reg) = regVal s (31 : Reg) := by
    rw [show regVal t2 (31 : Reg) = regVal t1 (31 : Reg) from stepL_r31 t1, h31_1]
  have hmem_final : MemFrame base (setTransA a p c clone) t2.mem := by
    rw [hmem2, hmem1, htmp2_enc, hcur1_enc]
    exact memFrame_setTrans hmem hfit p c clone
  refine ⟨t2, 29, hbody, hmem_final, hP2, hcnt2, hfuel2, hcur2, hcur12, hc2, hBase2, hQ12,
    hOne2, hTwo2, hStride2, h31_2, rfl, ?_, rfl⟩
  intro addr hout
  rw [hmem2, hmem1, htmp2_enc, hcur1_enc]
  exact update_outside hfit p c clone hout

/-! The same fixed equality-test loop handles both missing transitions and
clone redirects. Its only difference is the encoded match word (zero for
missing, q+1 for redirect). -/
def replaceA (a : Arr N) (clone : Fin N) (q : Option (Fin N)) (c : Fin 4) :
    ℕ → Fin N → Arr N × Fin N × ℕ
  | 0,p => (a,p,0)
  | f+1,p =>
    if (a.get p).next c=q then
      if p=0 then (setTransA a p c clone,0,1)
      else
        let r := replaceA (setTransA a p c clone) clone q c f (a.get p).link
        (r.1,r.2.1,r.2.2+1)
    else (a,p,0)

theorem replaceA_none (a : Arr N) (cur : Fin N) (c : Fin 4) (f : ℕ) (p : Fin N) :
    replaceA a cur none c f p=walkA a cur c f p := by
  induction f generalizing a p with
  | zero => rfl
  | succ f ih =>
    simp only [replaceA,walkA]
    split_ifs <;> simp [ih]

theorem replaceA_some (a : Arr N) (clone q : Fin N) (c : Fin 4) (f : ℕ) (p : Fin N) :
    replaceA a clone (some q) c f p=redirectA a clone q c f p := by
  induction f generalizing a p with
  | zero => rfl
  | succ f ih =>
    simp only [replaceA,redirectA]
    split_ifs <;> simp [ih]

/-! ## The redirect recursion -/

theorem replaceA_succ_of (a : Arr N) (clone : Fin N) (q : Option (Fin N)) (p : Fin N) (c : Fin 4) (f : ℕ)
    (hnext : (a.get p).next c = q) (hp : p ≠ 0) :
    replaceA a clone q c (f + 1) p =
      (let r := replaceA (setTransA a p c clone) clone q c f (a.get p).link
       (r.1, r.2.1, r.2.2 + 1)) := by
  simp only [replaceA]
  simp [hnext, hp]

theorem replaceA_succ_zero (a : Arr N) (clone : Fin N) (q : Option (Fin N)) (p : Fin N) (c : Fin 4) (f : ℕ)
    (hnext : (a.get p).next c = q) (hp : p = 0) :
    replaceA a clone q c (f + 1) p = (setTransA a p c clone, 0, 1) := by
  subst hp
  simp [replaceA, hnext]

theorem replaceA_succ_stop (a : Arr N) (clone : Fin N) (q : Option (Fin N)) (p : Fin N) (c : Fin 4) (f : ℕ)
    (hnext : (a.get p).next c ≠ q) :
    replaceA a clone q c (f + 1) p = (a, p, 0) := by
  simp only [replaceA]
  simp [hnext]

/-! ## Fuel-indexed redirect loop -/

/-- From a state satisfying the redirect invariant, the fixed loop reaches a
state whose memory is framed over the final array, whose `p` and write count
agree with `replaceA`, with the fuel cleared.  The charged time is bounded
by `30*(K-cnt+1)+1` (writes remaining plus one), not by the fuel.  Memory
outside the store region is preserved, the row base and redirect target
registers are preserved, and so is the bit tape. -/
theorem replace_loop_runs (base : ℕ) (a : Arr N) (clone : Fin N) (q : Option (Fin N)) (p : Fin N) (c : Fin 4)
    (f K cnt : ℕ) (s : CleanRAMMachine.State w) (aF : Arr N) (pF : Fin N)
    (hfit : base + rowStride * N ≤ 2 ^ w)
    (hmem : MemFrame base a s.mem) (hp : regVal s rP = p.val)
    (hbase : regVal s rBase = base) (hq1 : regVal s rQ1 = optVal q)
    (hc : regVal s rC = c.val) (hcur : regVal s rCur = clone.val)
    (hcur1 : regVal s rCur1 = clone.val + 1)
    (hfuel : regVal s rFuel = f) (hcnt : regVal s rCnt = cnt)
    (hone : regVal s rOne = 1) (htwo : regVal s rTwo = 2)
    (hstride : regVal s rStride = rowStride)
    (hcntw : K < 2 ^ w) (hcle : cnt ≤ K)
    (hred : replaceA a clone q c f p = (aF, pF, K - cnt)) :
    ∃ t k, Runs (.loop rFuel bodyR) s t k ∧ MemFrame base aF t.mem ∧
      regVal t rP = pF.val ∧ regVal t rCnt = K ∧ regVal t rFuel = 0 ∧
      regVal t rBase = base ∧ regVal t rQ1 = optVal q ∧
      regVal t (31 : Reg) = regVal s (31 : Reg) ∧ t.bits = s.bits ∧
      (∀ addr, ¬ Region N base addr → t.mem addr = s.mem addr) ∧
      k ≤ 30 * (K - cnt + 1) + 1 := by
  induction f generalizing a p cnt s with
  | zero =>
    simp only [replaceA] at hred
    have h1 : a = aF := congrArg (fun x : Arr N × Fin N × ℕ => x.1) hred
    have h2 : p = pF := congrArg (fun x : Arr N × Fin N × ℕ => x.2.1) hred
    have h3 : 0 = K - cnt := congrArg (fun x : Arr N × Fin N × ℕ => x.2.2) hred
    have hcntK : cnt = K := by omega
    refine ⟨s, 1, Runs.done hfuel, ?_, ?_, ?_, hfuel, hbase, hq1, rfl, rfl, ?_, by omega⟩
    · rw [← h1]; exact hmem
    · rw [← h2]; exact hp
    · rw [hcnt, hcntK]
    · intro addr _; rfl
  | succ f ih =>
    change replaceA a clone q c (f + 1) p = (aF, pF, K - cnt) at hred
    have hfuelne : (s.get rFuel).val ≠ 0 := by
      have h : (s.get rFuel).val = f + 1 := hfuel
      omega
    by_cases hnext : (a.get p).next c = q
    · by_cases hp0 : p = 0
      · rw [replaceA_succ_zero a clone q p c f hnext hp0] at hred
        have h1 : setTransA a p c clone = aF :=
          congrArg (fun x : Arr N × Fin N × ℕ => x.1) hred
        have h2 : (0 : Fin N) = pF :=
          congrArg (fun x : Arr N × Fin N × ℕ => x.2.1) hred
        have h3 : 1 = K - cnt :=
          congrArg (fun x : Arr N × Fin N × ℕ => x.2.2) hred
        have hcntK : cnt + 1 = K := by omega
        have hcnt_lt : cnt + 1 < 2 ^ w := by omega
        obtain ⟨t, k, hruns, hmemt, hPt, hcntt, hfuelt, hBaset, hQ1t, h31t, hbitst,
          houtt, hk⟩ :=
          bodyR_zero s base a p clone q c cnt hfit hnext hp0 hmem hp hbase hq1 hc hcur1
            hcnt hcnt_lt hone htwo hstride
        refine ⟨t, 1 + k + 1, Runs.more hfuelne hruns (Runs.done hfuelt),
          ?_, ?_, ?_, hfuelt, hBaset, hQ1t, h31t, hbitst, houtt, by omega⟩
        · rw [← h1]; exact hmemt
        · rw [← h2]; exact hPt
        · rw [hcntt, hcntK]
      · rw [replaceA_succ_of a clone q p c f hnext hp0] at hred
        set r := replaceA (setTransA a p c clone) clone q c f (a.get p).link with hr
        have hredr : (r.1, r.2.1, r.2.2 + 1) = (aF, pF, K - cnt) := by
          simpa [hr] using hred
        have hthird : r.2.2 + 1 = K - cnt := by
          have := congrArg (fun x : Arr N × Fin N × ℕ => x.2.2) hredr
          simpa using this
        have hlt : cnt < K := by omega
        have hcnt_lt : cnt + 1 < 2 ^ w := by omega
        obtain ⟨t2, k2, hruns2, hmem2, hP2, hcnt2, hfuel2, hcur2, hcur12, hc2,
          hBase2, hQ12, hOne2, hTwo2, hStride2, h31_2, hbits2, hout2, hk2⟩ :=
          bodyR_write s base a p clone q c cnt f hfit hnext hp0 hmem hp hbase hq1 hc
            hcur hcur1 hcnt hcnt_lt hfuel hone htwo hstride
        have htail : r = (aF, pF, K - cnt - 1) := walkA_tail r hredr
        have hred2 : replaceA (setTransA a p c clone) clone q c f (a.get p).link =
            (aF, pF, K - (cnt + 1)) := by
          rw [← hr, htail]
          rw [show K - cnt - 1 = K - (cnt + 1) from by omega]
        obtain ⟨t, k, hloop, hmemt, hPt, hcntt, hfuelt, hBaset, hQ1t, h31t, hbitst,
          houtt, hkt⟩ :=
          ih (setTransA a p c clone) (a.get p).link (cnt + 1) t2 hmem2 hP2 hBase2 hQ12
            hc2 hcur2 hcur12 hfuel2 hcnt2 hOne2 hTwo2 hStride2 (by omega) hred2
        have hsub : K - (cnt + 1) + 1 = K - cnt := by omega
        rw [hsub] at hkt
        refine ⟨t, 1 + k2 + k, Runs.more hfuelne hruns2 hloop, hmemt, hPt, hcntt,
          hfuelt, hBaset, hQ1t, h31t.trans h31_2, hbitst.trans hbits2, ?_, by omega⟩
        intro addr hout
        rw [houtt addr hout, hout2 addr hout]
    · rw [replaceA_succ_stop a clone q p c f hnext] at hred
      have h1 : a = aF := congrArg (fun x : Arr N × Fin N × ℕ => x.1) hred
      have h2 : p = pF := congrArg (fun x : Arr N × Fin N × ℕ => x.2.1) hred
      have h3 : 0 = K - cnt := congrArg (fun x : Arr N × Fin N × ℕ => x.2.2) hred
      have hcntK : cnt = K := by omega
      obtain ⟨t, k, hruns, hmemt, hPt, hcntt, hfuelt, hBaset, hQ1t, h31t, hbitst,
        houtt, hk⟩ :=
        bodyR_stop s base a p clone q c cnt hfit hnext hmem hp hc hbase hq1 hstride htwo hcnt
      refine ⟨t, 1 + k + 1, Runs.more hfuelne hruns (Runs.done hfuelt),
        ?_, ?_, ?_, hfuelt, hBaset, hQ1t, h31t, hbitst, ?_, by omega⟩
      · rw [← h1, hmemt]; exact hmem
      · rw [← h2]; exact hPt
      · rw [hcntt, hcntK]
      · intro addr hout
        rw [houtt addr hout]

#print axioms readRow_spec
#print axioms memFrame_setTrans
theorem redirect_loop_runs (base : ℕ) (a : Arr N) (clone q p : Fin N) (c : Fin 4)
    (f K cnt : ℕ) (s : CleanRAMMachine.State w) (aF : Arr N) (pF : Fin N)
    (hfit : base + rowStride * N ≤ 2 ^ w)
    (hmem : MemFrame base a s.mem) (hp : regVal s rP = p.val)
    (hbase : regVal s rBase = base) (hq1 : regVal s rQ1 = q.val + 1)
    (hc : regVal s rC = c.val) (hcur : regVal s rCur = clone.val)
    (hcur1 : regVal s rCur1 = clone.val + 1)
    (hfuel : regVal s rFuel = f) (hcnt : regVal s rCnt = cnt)
    (hone : regVal s rOne = 1) (htwo : regVal s rTwo = 2)
    (hstride : regVal s rStride = rowStride)
    (hcntw : K < 2 ^ w) (hcle : cnt ≤ K)
    (hred : redirectA a clone q c f p = (aF, pF, K - cnt)) :
    ∃ t k, Runs (.loop rFuel bodyR) s t k ∧ MemFrame base aF t.mem ∧
      regVal t rP = pF.val ∧ regVal t rCnt = K ∧ regVal t rFuel = 0 ∧
      regVal t rBase = base ∧ regVal t rQ1 = q.val + 1 ∧
      regVal t (31 : Reg) = regVal s (31 : Reg) ∧ t.bits = s.bits ∧
      (∀ addr, ¬ Region N base addr → t.mem addr = s.mem addr) ∧
      k ≤ 30 * (K - cnt + 1) + 1 := by
  exact replace_loop_runs base a clone (some q) p c f K cnt s aF pF hfit hmem hp hbase hq1
    hc hcur hcur1 hfuel hcnt hone htwo hstride hcntw hcle (by rwa [replaceA_some])

theorem walk_region_runs (base : ℕ) (a : Arr N) (clone p : Fin N) (c : Fin 4)
    (f K cnt : ℕ) (s : CleanRAMMachine.State w) (aF : Arr N) (pF : Fin N)
    (hfit : base + rowStride * N ≤ 2 ^ w)
    (hmem : MemFrame base a s.mem) (hp : regVal s rP = p.val)
    (hbase : regVal s rBase = base) (hq1 : regVal s rQ1 = 0)
    (hc : regVal s rC = c.val) (hcur : regVal s rCur = clone.val)
    (hcur1 : regVal s rCur1 = clone.val + 1)
    (hfuel : regVal s rFuel = f) (hcnt : regVal s rCnt = cnt)
    (hone : regVal s rOne = 1) (htwo : regVal s rTwo = 2)
    (hstride : regVal s rStride = rowStride)
    (hcntw : K < 2 ^ w) (hcle : cnt ≤ K)
    (hred : walkA a clone c f p = (aF, pF, K - cnt)) :
    ∃ t k, Runs (.loop rFuel bodyR) s t k ∧ MemFrame base aF t.mem ∧
      regVal t rP = pF.val ∧ regVal t rCnt = K ∧ regVal t rFuel = 0 ∧
      regVal t rBase = base ∧ regVal t rQ1 = 0 ∧
      regVal t (31 : Reg) = regVal s (31 : Reg) ∧ t.bits = s.bits ∧
      (∀ addr, ¬ Region N base addr → t.mem addr = s.mem addr) ∧
      k ≤ 30 * (K - cnt + 1) + 1 := by
  exact replace_loop_runs base a clone none p c f K cnt s aF pF hfit hmem hp hbase hq1
    hc hcur hcur1 hfuel hcnt hone htwo hstride hcntw hcle (by rwa [replaceA_none])

#print axioms readEq_spec
#print axioms bodyR_stop
#print axioms bodyR_zero
#print axioms bodyR_write
#print axioms redirect_loop_runs
#print axioms walk_region_runs

end AssemblyP1.CleanSuffixRAMRedirect

