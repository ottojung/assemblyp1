import AssemblyP1.CleanSuffixRAMWalk

/-! Fixed suffix-walk code, with checked row read and existing-transition
stop branch. The missing-transition writes are checked in
`CleanSuffixRAMWalkRoot`/`CleanSuffixRAMWalkStep`, which also prove the
fuel-indexed loop refinement `walk_loop_runs`.
-/

set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMWalkLoop

open CleanRAMArithmetic CleanRAMMachine
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayWalk CleanSuffixRuntime
open AssemblyP1.CleanSuffixRAMWalk

variable {N : ℕ} [NeZero N] {w : ℕ}

/-- The encoded transition target `cur.val + 1`. -/
def rCur1 : Reg := 12

attribute [local simp] rP rC rCur rFuel rCnt rAddr rTmp rTmp2 rZero rOne rStride rTwo rCur1

/-! ## Register values -/

def regVal {w : ℕ} (s : CleanRAMMachine.State w) (r : Reg) : ℕ := (s.get r).val

@[simp] theorem at_put_same {w : ℕ} (s : CleanRAMMachine.State w) (r : Reg) (v : Word w) :
    regVal (s.put r v) r = v.val := by simp [regVal]

theorem at_put_other {w : ℕ} (s : CleanRAMMachine.State w) (r q : Reg) (v : Word w)
    (h : q ≠ r) : regVal (s.put r v) q = regVal s q := by
  rw [regVal, get_put_other _ _ _ _ h]
  rfl

@[simp] theorem regVal_write {w : ℕ} (s : CleanRAMMachine.State w) (a v : Word w) (r : Reg) :
    regVal (s.write a v) r = regVal s r := rfl

theorem get_of_regVal {w : ℕ} (s : CleanRAMMachine.State w) (r : Reg) (x : ℕ)
    (h : regVal s r = x) (hx : x < 2 ^ w) : s.get r = encode w x := by
  apply Fin.ext
  exact h.trans (encode_exact _ _ hx).symm

/-! ## Word and row bounds -/

theorem eight_le (hN : rowStride * N ≤ 2 ^ w) : 8 ≤ 2 ^ w := by
  have hp : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold rowStride at hN
  nlinarith

theorem N_lt (hN : rowStride * N ≤ 2 ^ w) : N < 2 ^ w := by
  have hp : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold rowStride at hN
  nlinarith

omit [NeZero N] in
theorem stride_mul_lt (p : Fin N) (hN : rowStride * N ≤ 2 ^ w) :
    rowStride * p.val < 2 ^ w := by
  have hp := p.isLt
  unfold rowStride at *
  nlinarith

omit [NeZero N] in
theorem next_addr_lt (p : Fin N) (c : Fin 4) (hN : rowStride * N ≤ 2 ^ w) :
    rowStride * p.val + 2 + c.val < 2 ^ w := by
  have hp := p.isLt
  have hc := c.isLt
  unfold rowStride at *
  nlinarith

omit [NeZero N] in
theorem link_addr_lt (p : Fin N) (hN : rowStride * N ≤ 2 ^ w) :
    rowStride * p.val + 1 < 2 ^ w := by
  have hp := p.isLt
  unfold rowStride at *
  nlinarith

theorem small_lt (hN : rowStride * N ≤ 2 ^ w) : ∀ x < 8, x < 2 ^ w := by
  intro x hx
  have := eight_le hN
  omega

theorem optVal_lt (a : Arr N) (p : Fin N) (c : Fin 4) (hN : rowStride * N ≤ 2 ^ w) :
    optVal ((a.get p).next c) < 2 ^ w := by
  have hNlt := N_lt hN
  cases h : (a.get p).next c with
  | none =>
    simp only [optVal]
    omega
  | some q =>
    simp only [optVal]
    have := q.isLt
    omega

theorem optVal_eq_zero_iff (o : Option (Fin N)) : optVal o = 0 ↔ o = none := by
  cases o with
  | none => simp [optVal]
  | some q => simp [optVal]

omit [NeZero N] in
theorem fieldOf_next (st : CleanSuffixAutomaton.State N) (c : Fin 4) :
    fieldOf st (2 + c.val) = optVal (st.next c) := by
  fin_cases c <;> rfl

/-! ## Fixed instruction blocks -/

def readNext : List Instr :=
  [.bin .mul rAddr rP rStride,
   .bin .add rTmp rC rTwo,
   .bin .add rTmp2 rAddr rTmp,
   .load rTmp rTmp2]

def stopCase : Code := .prim (.imm rFuel 0)

def zeroCase : Code :=
  block [.store rTmp2 rCur1, .bin .add rCnt rCnt rOne, .imm rFuel 0]

def stepCase : Code :=
  block [.bin .add rTmp rAddr rOne, .load rTmp rTmp, .store rTmp2 rCur1,
         .mov rP rTmp, .bin .add rCnt rCnt rOne, .bin .sub rFuel rFuel rOne]

def body : Code :=
  .seq (block readNext) (.branch rTmp stopCase (.branch rP stepCase zeroCase))

def init : List Instr :=
  [.imm rOne 1, .imm rTwo 2, .imm rStride rowStride, .imm rCnt 0,
   .bin .add rCur1 rCur rOne]

def code : Code := .seq (block init) (.loop rFuel body)

/-! ## The row-read block -/

theorem readNext_spec (s : CleanRAMMachine.State w) (a : Arr N) (p : Fin N) (c : Fin 4)
    (hN : rowStride * N ≤ 2 ^ w) (hmem : s.mem = memOf a)
    (hp : regVal s rP = p.val) (hc : regVal s rC = c.val)
    (hstride : regVal s rStride = rowStride) (htwo : regVal s rTwo = 2) :
    regVal (execBlock readNext s) rAddr = rowStride * p.val ∧
    regVal (execBlock readNext s) rTmp2 = rowStride * p.val + 2 + c.val ∧
    regVal (execBlock readNext s) rTmp = optVal ((a.get p).next c) ∧
    (execBlock readNext s).mem = s.mem ∧
    regVal (execBlock readNext s) rP = p.val ∧
    regVal (execBlock readNext s) rC = c.val ∧
    regVal (execBlock readNext s) rStride = rowStride ∧
    regVal (execBlock readNext s) rTwo = 2 ∧
    regVal (execBlock readNext s) rCur1 = regVal s rCur1 ∧
    regVal (execBlock readNext s) rCnt = regVal s rCnt ∧
    regVal (execBlock readNext s) rFuel = regVal s rFuel := by
  let u1 := (Instr.bin .mul rAddr rP rStride).exec s
  let u2 := (Instr.bin .add rTmp rC rTwo).exec u1
  let u3 := (Instr.bin .add rTmp2 rAddr rTmp).exec u2
  let u4 := (Instr.load rTmp rTmp2).exec u3
  have h4 : execBlock readNext s = u4 := rfl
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
    simpa [u1, Instr.exec, at_put_other] using hc
  have hu1_stride : regVal u1 rStride = rowStride := by
    simpa [u1, Instr.exec, at_put_other] using hstride
  have hu1_two : regVal u1 rTwo = 2 := by
    simpa [u1, Instr.exec, at_put_other] using htwo
  have hu2_tmp : regVal u2 rTmp = c.val + 2 := by
    change (CleanRAMArithmetic.add (u1.get rC) (u1.get rTwo)).val = _
    rw [add_exact _ _ (by
      change regVal u1 rC + regVal u1 rTwo < 2 ^ w
      rw [hu1_c, hu1_two]
      exact small_lt hN _ (by omega))]
    change regVal u1 rC + regVal u1 rTwo = _
    rw [hu1_c, hu1_two]
  have hu2_addr : regVal u2 rAddr = rowStride * p.val := by
    simpa [u2, Instr.exec, at_put_other] using hu1_addr
  have hu3_tmp2 : regVal u3 rTmp2 = rowStride * p.val + 2 + c.val := by
    change (CleanRAMArithmetic.add (u2.get rAddr) (u2.get rTmp)).val = _
    rw [add_exact _ _ (by
      change regVal u2 rAddr + regVal u2 rTmp < 2 ^ w
      rw [hu2_addr, hu2_tmp]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using next_addr_lt p c hN)]
    change regVal u2 rAddr + regVal u2 rTmp = _
    rw [hu2_addr, hu2_tmp]
    ring
  have hu3_tmp2_enc : u3.get rTmp2 = encode w (rowStride * p.val + 2 + c.val) :=
    get_of_regVal u3 rTmp2 _ hu3_tmp2 (next_addr_lt p c hN)
  have hu3_mem : u3.mem = memOf a := by
    simp [u3, u2, u1, Instr.exec, State.put, hmem]
  have hu4_tmp : regVal u4 rTmp = optVal ((a.get p).next c) := by
    change (u3.mem (u3.get rTmp2)).val = _
    have he : rowStride * p.val + 2 + c.val = rowStride * p.val + (2 + c.val) := by
      ring
    rw [hu3_tmp2_enc, he, hu3_mem, memOf_cell a p (2 + c.val) hN (by unfold rowStride; omega), fieldOf_next]
    exact encode_exact _ _ (optVal_lt a p c hN)
  rw [h4]
  refine ⟨?_, ?_, hu4_tmp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [u4, u3, u2, u1, Instr.exec, at_put_other] using hu1_addr
  · simpa [u4, u3, u2, u1, Instr.exec, at_put_other] using hu3_tmp2
  · simp [u4, u3, u2, u1, Instr.exec, State.put, hmem]
  · simpa [u4, u3, u2, u1, Instr.exec, at_put_other] using hu1_p
  · simpa [u4, u3, u2, u1, Instr.exec, at_put_other] using hu1_c
  · simpa [u4, u3, u2, u1, Instr.exec, at_put_other] using hu1_stride
  · simpa [u4, u3, u2, u1, Instr.exec, at_put_other] using hu1_two
  · simp only [u4, u3, u2, u1, Instr.exec]
    repeat rw [at_put_other _ _ _ _ (by decide)]
  · simp only [u4, u3, u2, u1, Instr.exec]
    repeat rw [at_put_other _ _ _ _ (by decide)]
  · simp only [u4, u3, u2, u1, Instr.exec]
    repeat rw [at_put_other _ _ _ _ (by decide)]

/-! ## Loop invariant -/

structure Inv (s : CleanRAMMachine.State w) (a : Arr N) (p cur : Fin N) (c : Fin 4)
    (aF : Arr N) (pF : Fin N) (K f cnt : ℕ) : Prop where
  mem : s.mem = memOf a
  rp : regVal s rP = p.val
  rc : regVal s rC = c.val
  rcur : regVal s rCur = cur.val
  rcur1 : regVal s rCur1 = cur.val + 1
  rfuel : regVal s rFuel = f
  rcnt : regVal s rCnt = cnt
  rone : regVal s rOne = 1
  rtwo : regVal s rTwo = 2
  rstride : regVal s rStride = rowStride
  walk : walkA a cur c f p = (aF, pF, K - cnt)
  cle : cnt ≤ K

/-- A one-step recursive unfolding of `walkA` at a positive fuel. -/
theorem walkA_succ_of (a : Arr N) (cur p : Fin N) (c : Fin 4) (f : ℕ)
    (hnext : (a.get p).next c = none) (hp : p ≠ 0) :
    walkA a cur c (f + 1) p =
      (let r := walkA (setTransA a p c cur) cur c f (a.get p).link
       (r.1, r.2.1, r.2.2 + 1)) := by
  simp only [walkA]
  simp [hnext, hp]

theorem walkA_succ_zero (a : Arr N) (cur p : Fin N) (c : Fin 4) (f : ℕ)
    (hnext : (a.get p).next c = none) (hp : p = 0) :
    walkA a cur c (f + 1) p = (setTransA a p c cur, 0, 1) := by
  subst hp
  simp [walkA, hnext]

theorem walkA_succ_stop (a : Arr N) (cur p : Fin N) (c : Fin 4) (f : ℕ)
    (hnext : (a.get p).next c ≠ none) :
    walkA a cur c (f + 1) p = (a, p, 0) := by
  simp only [walkA]
  simp [hnext]

omit [NeZero N] in
/-- Extract the tail of a recursive `walkA` result from its count offset. -/
theorem walkA_tail {aF : Arr N} {pF : Fin N} {K cnt : ℕ}
    (r : Arr N × Fin N × ℕ) (h : (r.1, r.2.1, r.2.2 + 1) = (aF, pF, K - cnt)) :
    r = (aF, pF, K - cnt - 1) := by
  rcases r with ⟨x, y, z⟩
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, hz⟩ := h
  rw [show z = K - cnt - 1 by omega]


/-! ## One loop-body step -/

theorem body_stop (s : CleanRAMMachine.State w) (a : Arr N) (p _cur : Fin N) (c : Fin 4)
    (cnt : ℕ) (hN : rowStride * N ≤ 2 ^ w) (hnext : (a.get p).next c ≠ none)
    (hmem : s.mem = memOf a) (hp : regVal s rP = p.val) (hc : regVal s rC = c.val)
    (hcnt : regVal s rCnt = cnt) (hstride : regVal s rStride = rowStride)
    (htwo : regVal s rTwo = 2) :
    ∃ t k, Runs body s t k ∧ t.mem = memOf a ∧ regVal t rP = p.val ∧
      regVal t rCnt = cnt ∧ regVal t rFuel = 0 ∧
      regVal t (31 : Reg) = regVal s (31 : Reg) ∧ t.bits = s.bits ∧ k ≤ 14 := by
  let t1 := execBlock readNext s
  have hspec := readNext_spec (w:=w) (N:=N) s a p c hN hmem hp hc hstride htwo
  have htmp : regVal t1 rTmp = optVal ((a.get p).next c) := hspec.2.2.1
  have hmem1 : t1.mem = s.mem := hspec.2.2.2.1
  have hp1 : regVal t1 rP = p.val := hspec.2.2.2.2.1
  have hcnt1 : regVal t1 rCnt = regVal s rCnt := hspec.2.2.2.2.2.2.2.2.2.1
  have hstride1 : regVal t1 rStride = rowStride := hspec.2.2.2.2.2.2.1
  have htwo1 : regVal t1 rTwo = 2 := hspec.2.2.2.2.2.2.2.1
  have hg : (t1.get rTmp).val ≠ 0 := by
    change regVal t1 rTmp ≠ 0
    rw [htmp]
    exact fun h0 => hnext ((optVal_eq_zero_iff _).mp h0)
  let t2 := (Instr.imm rFuel 0).exec t1
  have hread : Runs (block readNext) s t1 9 := block_runs readNext s
  have hstop : Runs stopCase t1 t2 1 := Runs.prim (.imm rFuel 0) t1
  have hbranch : Runs (.branch rTmp stopCase (.branch rP stepCase zeroCase)) t1 t2 2 :=
    Runs.yes hg hstop
  have hbody : Runs body s t2 12 := by
    change Runs (.seq (block readNext) (.branch rTmp stopCase (.branch rP stepCase zeroCase))) s t2 (1 + 9 + 2)
    exact Runs.seq hread hbranch
  refine ⟨t2, 12, hbody, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · rw [show t2.mem = t1.mem from rfl, hmem1, hmem]
  · simpa [t2, Instr.exec, at_put_other] using hp1
  · rw [show regVal t2 rCnt = regVal t1 rCnt from at_put_other _ _ _ _ (by decide)]
    rw [hcnt1, hcnt]
  · change (encode w 0).val = 0
    apply encode_exact
    have := eight_le hN
    omega
  · rw [show regVal t2 (31 : Reg) = regVal t1 (31 : Reg) from
      at_put_other _ _ _ _ (by decide)]
    rw [show regVal t1 (31 : Reg) = regVal s (31 : Reg) from by
      simp only [t1, readNext, execBlock, List.foldl, Instr.exec]
      repeat rw [at_put_other _ _ _ _ (by decide)]]
  · exact rfl


/-! ## What is checked / what remains

Checked here (no `sorryAx`):
* `readNext_spec`: the fixed 4-instruction row-read block computes the
  actual encoded next-slot address `rowStride*p + 2+c` and loads
  `optVal ((a.get p).next c)`, preserving all control registers.
* `body_stop`: the fixed walk `body` takes the stop branch when the loaded
  transition is nonzero, clearing fuel, preserving memory/p/count.
* `memOf_write_next` (imported from CleanSuffixRAMWalk.lean): one RAM
  store at the encoded transition slot equals `memOf (setTransA a p c cur)`.

Remaining for the full suffix-walk family (not claimed here): redirect is
the same shape with an equality test on the loaded next slot, and the
relocation/frame, clone, append/threshold and circular-indexing steps are
separate obligations. The driver composition around `code` (the `init`
block) is also not yet combined with `walk_loop_runs`.
-/

#print axioms readNext_spec
#print axioms body_stop

end AssemblyP1.CleanSuffixRAMWalkLoop
