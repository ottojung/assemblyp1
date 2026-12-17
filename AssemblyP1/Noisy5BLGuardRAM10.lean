import AssemblyP1.Noisy5BLGuardRAM9

/-!
# Operational word-RAM refinement of the guard's `(BND)` stage, coordinate driver
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM8.lean` refined the `xiSum` word of one `(BND)`
coordinate and `AssemblyP1/Noisy5BLGuardRAM9.lean` refined its `lagCount`
word.  This module runs both for every coordinate `j : Fin (GB L)`
(`GB L = 16 (L-1)`), writes the two words at `base + 2j` and `base + 2j + 1`,
proves that the resulting memory satisfies `BTabMem`, and composes the walk
of `AssemblyP1/Noisy5BLGuardRAM7.lean` (`bndLoop`) into one `(BND)` stage
derivation whose output bit is the `(BND)` conjunct of `psiOK`.

The driver keeps the coordinate index in `rS` and derives `s = i/16`,
`a = (i%16)/4`, `b = i%4` by word division and remainder.  Because q18's
`rI` is q17's `rT` (register 5), the xi loop destroys the lag `t`; the
driver therefore recomputes `rT = s+1` from `rS` before the lag scan.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM10

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  bin_lt_val bin_eq_val AgreeExcept regVal_execBlock_of_preserves memSafe)
open AssemblyP1.Noisy5BLGuardRAM4 (bin_div_val mov_val)
open AssemblyP1.Noisy5BLGuardRAM5 (regVal_carry')
open AssemblyP1.Noisy5BLGuardRAM6 (agree_trans memSafeCode_block memSafeCode)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (regVal_of_preserves take_succ_eq ReadsFlat regVal_put regVal_write
  encode_ne encode_inj)
open AssemblyP1.Noisy5BLGuardRAM7 (rT GB bX bY bOff bT bDen coordAt coordOK BTabMem BLoopInv bndLoop neg_natAbs_le
  bndLoop_runs bndLoop_conj bndConjOK_eq_coordOK)
open AssemblyP1.Noisy5BLGuardRAM8
open AssemblyP1.Noisy5BLGuardRAM9
open AssemblyP1.ResearchQuestions
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.CleanScoreWidth

/-! ## 1. The `(BND)` walk registers of q17, under local names -/

/-- q17's `rU` (register 2). -/
abbrev wU : Reg := AssemblyP1.Noisy5BLGuardRAM7.rU
/-- q17's `rT` (register 5, the same as q18's `rI`). -/
abbrev wT : Reg := AssemblyP1.Noisy5BLGuardRAM7.rT
/-- q17's `rDen` (register 6). -/
abbrev wDen : Reg := AssemblyP1.Noisy5BLGuardRAM7.rDen
/-- q17's `rPtr` (register 15). -/
abbrev wPtr : Reg := AssemblyP1.Noisy5BLGuardRAM7.rPtr
/-- q17's `rRem` (register 16). -/
abbrev wRem : Reg := AssemblyP1.Noisy5BLGuardRAM7.rRem
/-- q17's `rOK` (register 17). -/
abbrev wOK : Reg := AssemblyP1.Noisy5BLGuardRAM7.rOK
/-- q17's `rOne` (register 20). -/
abbrev wOne : Reg := AssemblyP1.Noisy5BLGuardRAM7.rOne
/-- q17's `rC` (register 21). -/
abbrev wC : Reg := AssemblyP1.Noisy5BLGuardRAM7.rC

attribute [local simp] rN rL rOne rZero rPtr rI rAcc rOff rC0 rL59 rA rB rTmp rTmp2 rT1 rT2
  rC rPm rAdr rP rQ rJ rCnt rBase rRb rGb rOut rRem rS rAi rBi rTwo rT

/-! ## 2. The coordinate slice `s = i/16`, `a = (i%16)/4`, `b = i%4` -/

/-- Split the coordinate index `i` into `(s, a, b)`. -/
def coordSlice : List Instr :=
  [.imm rTmp 16,
   .bin .div rJ rS rTmp,
   .bin .mod rTmp2 rS rTmp,
   .imm rTmp 4,
   .bin .div rP rTmp2 rTmp,
   .bin .mod rQ rTmp2 rTmp]

theorem coordSlice_length : coordSlice.length = 6 := rfl

theorem coordSlice_runs {w : ℕ} (st : State w) (i : ℕ)
    (hS : regVal st rS = i) (h16 : 16 < 2 ^ w) (h4 : 4 < 2 ^ w) :
    Runs (block coordSlice) st (execBlock coordSlice st) 13 ∧
      regVal (execBlock coordSlice st) rJ = i / 16 ∧
      regVal (execBlock coordSlice st) rP = i % 16 / 4 ∧
      regVal (execBlock coordSlice st) rQ = i % 16 % 4 ∧
      AgreeExcept st (execBlock coordSlice st) [rTmp, rJ, rTmp2, rP, rQ] := by
  let a0 := (Instr.imm rTmp 16).exec st
  let a1 := (Instr.bin .div rJ rS rTmp).exec a0
  let a2 := (Instr.bin .mod rTmp2 rS rTmp).exec a1
  let a3 := (Instr.imm rTmp 4).exec a2
  let a4 := (Instr.bin .div rP rTmp2 rTmp).exec a3
  let a5 := (Instr.bin .mod rQ rTmp2 rTmp).exec a4
  have hrun : Runs (block coordSlice) st a5 13 := by
    have h := block_runs coordSlice st
    have he : execBlock coordSlice st = a5 := rfl
    rw [he] at h
    rwa [coordSlice_length] at h
  have p0T : regVal a0 rTmp = 16 := imm_val st rTmp 16 h16
  have p0S : regVal a0 rS = i := by
    simpa [a0, Instr.exec, at_put_other] using hS
  have p1J : regVal a1 rJ = i / 16 := bin_div_val a0 rJ rS rTmp i 16 p0S p0T
  have p1T : regVal a1 rTmp = 16 := by
    simpa [a1, Instr.exec, at_put_other] using p0T
  have p1S : regVal a1 rS = i := by
    simpa [a1, Instr.exec, at_put_other] using p0S
  have p2T2 : regVal a2 rTmp2 = i % 16 :=
    AssemblyP1.Noisy5BLGuardRAM9.bin_mod_val a1 rTmp2 rS rTmp i 16 p1S p1T
  have p2T : regVal a2 rTmp = 16 := by
    simpa [a2, Instr.exec, at_put_other] using p1T
  have p2J : regVal a2 rJ = i / 16 := by
    simpa [a2, Instr.exec, at_put_other] using p1J
  have p3T : regVal a3 rTmp = 4 := imm_val a2 rTmp 4 h4
  have p3T2 : regVal a3 rTmp2 = i % 16 := by
    simpa [a3, Instr.exec, at_put_other] using p2T2
  have p4P : regVal a4 rP = i % 16 / 4 := bin_div_val a3 rP rTmp2 rTmp (i % 16) 4 p3T2 p3T
  have p4T : regVal a4 rTmp = 4 := by
    simpa [a4, Instr.exec, at_put_other] using p3T
  have p4T2 : regVal a4 rTmp2 = i % 16 := by
    simpa [a4, Instr.exec, at_put_other] using p3T2
  have p5Q : regVal a5 rQ = i % 16 % 4 :=
    AssemblyP1.Noisy5BLGuardRAM9.bin_mod_val a4 rQ rTmp2 rTmp (i % 16) 4 p4T2 p4T
  refine ⟨hrun, ?_, ?_, ?_, ?_⟩
  · exact carry (is := coordSlice) (j := 2) (k := 6) p1J (by omega) (by decide)
  · exact carry (is := coordSlice) (j := 5) (k := 6) p4P (by omega) (by decide)
  · exact p5Q
  · exact agreeExcept_block (by
      intro ii hii rr hrr
      simp only [coordSlice, List.mem_cons, List.mem_nil_iff, or_false] at hii
      rcases hii with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro h; subst h; exact absurd (by decide) hrr))

/-! ## 3. The xi prelude: `off = L-(s+1)`, `a`, `b`, `i = n`, `ptr = rb`, `acc = 0` -/

/-- Prepare the xi loop registers of the current coordinate. -/
def xiPre : List Instr :=
  [.bin .add rTmp2 rJ rOne,
   .bin .sub rOff rL rTmp2,
   .mov rA rP,
   .mov rB rQ,
   .mov rI rN,
   .mov rPtr rRb,
   .imm rAcc 0]

theorem xiPre_length : xiPre.length = 7 := rfl

theorem xiPre_runs {w : ℕ} (st : State w) (n L s a b rb : ℕ)
    (hN : regVal st rN = n) (hL : regVal st rL = L) (hOne : regVal st rOne = 1)
    (hJ : regVal st rJ = s) (hP : regVal st rP = a) (hQ : regVal st rQ = b)
    (hRb : regVal st rRb = rb) (hAdd : s + 1 < 2 ^ w) (h0 : 0 < 2 ^ w) :
    Runs (block xiPre) st (execBlock xiPre st) 15 ∧
      regVal (execBlock xiPre st) rOff = L - (s + 1) ∧
      regVal (execBlock xiPre st) rA = a ∧
      regVal (execBlock xiPre st) rB = b ∧
      regVal (execBlock xiPre st) rI = n ∧
      regVal (execBlock xiPre st) rPtr = rb ∧
      regVal (execBlock xiPre st) rAcc = 0 ∧
      AgreeExcept st (execBlock xiPre st) [rTmp2, rOff, rA, rB, rI, rPtr, rAcc] := by
  let a0 := (Instr.bin .add rTmp2 rJ rOne).exec st
  let a1 := (Instr.bin .sub rOff rL rTmp2).exec a0
  let a2 := (Instr.mov rA rP).exec a1
  let a3 := (Instr.mov rB rQ).exec a2
  let a4 := (Instr.mov rI rN).exec a3
  let a5 := (Instr.mov rPtr rRb).exec a4
  let a6 := (Instr.imm rAcc 0).exec a5
  have hrun : Runs (block xiPre) st a6 15 := by
    have h := block_runs xiPre st
    have he : execBlock xiPre st = a6 := rfl
    rw [he] at h
    rwa [xiPre_length] at h
  have p0 : regVal a0 rTmp2 = s + 1 := bin_add_val st rTmp2 rJ rOne s 1 hJ hOne hAdd
  have p1 : regVal a1 rOff = L - (s + 1) := bin_sub_val a0 rOff rL rTmp2 L (s + 1) hL p0
  have p2 : regVal a2 rA = a := by
    rw [show regVal a2 rA = regVal a1 rP from mov_val a1 rA rP]
    exact (carry (is := xiPre) (j := 0) (k := 2) hP (by omega) (by decide))
  have p3 : regVal a3 rB = b := by
    rw [show regVal a3 rB = regVal a2 rQ from mov_val a2 rB rQ]
    exact (carry (is := xiPre) (j := 0) (k := 3) hQ (by omega) (by decide))
  have p4 : regVal a4 rI = n := by
    rw [show regVal a4 rI = regVal a3 rN from mov_val a3 rI rN]
    exact (carry (is := xiPre) (j := 0) (k := 4) hN (by omega) (by decide))
  have p5 : regVal a5 rPtr = rb := by
    rw [show regVal a5 rPtr = regVal a4 rRb from mov_val a4 rPtr rRb]
    exact (carry (is := xiPre) (j := 0) (k := 5) hRb (by omega) (by decide))
  have p6 : regVal a6 rAcc = 0 := imm_val a5 rAcc 0 h0
  refine ⟨hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact carry (is := xiPre) (j := 2) (k := 7) p1 (by omega) (by decide)
  · exact carry (is := xiPre) (j := 3) (k := 7) p2 (by omega) (by decide)
  · exact carry (is := xiPre) (j := 4) (k := 7) p3 (by omega) (by decide)
  · exact carry (is := xiPre) (j := 5) (k := 7) p4 (by omega) (by decide)
  · exact carry (is := xiPre) (j := 6) (k := 7) p5 (by omega) (by decide)
  · exact p6
  · exact agreeExcept_block (by
      intro ii hii rr hrr
      simp only [xiPre, List.mem_cons, List.mem_nil_iff, or_false] at hii
      rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro h; subst h; exact absurd (by decide) hrr))

/-! ## 4. The lag prelude: `t = s+1`, `aa = b`, `bb = a`, `p = 0`, `q = t%L`,
`j = L`, `cnt = 0` -/

/-- Prepare the lag scan registers of the current coordinate.  This is the
block that re-establishes `rT` after the xi loop destroyed it. -/
def lagPre : List Instr :=
  [.bin .add rT rJ rOne,
   .mov rA rQ,
   .mov rB rP,
   .imm rP 0,
   .mov rQ rT,
   .bin .mod rQ rQ rL,
   .mov rJ rL,
   .imm rCnt 0]

theorem lagPre_length : lagPre.length = 8 := rfl

theorem lagPre_runs {w : ℕ} (st : State w) (L s a b : ℕ)
    (hL : regVal st rL = L) (hOne : regVal st rOne = 1)
    (hJ : regVal st rJ = s) (hP : regVal st rP = a) (hQ : regVal st rQ = b)
    (hAdd : s + 1 < 2 ^ w) (h0 : 0 < 2 ^ w) :
    Runs (block lagPre) st (execBlock lagPre st) 17 ∧
      regVal (execBlock lagPre st) rT = s + 1 ∧
      regVal (execBlock lagPre st) rA = b ∧
      regVal (execBlock lagPre st) rB = a ∧
      regVal (execBlock lagPre st) rP = 0 ∧
      regVal (execBlock lagPre st) rQ = (s + 1) % L ∧
      regVal (execBlock lagPre st) rJ = L ∧
      regVal (execBlock lagPre st) rCnt = 0 ∧
      AgreeExcept st (execBlock lagPre st) [rT, rA, rB, rP, rQ, rJ, rCnt] := by
  let a0 := (Instr.bin .add rT rJ rOne).exec st
  let a1 := (Instr.mov rA rQ).exec a0
  let a2 := (Instr.mov rB rP).exec a1
  let a3 := (Instr.imm rP 0).exec a2
  let a4 := (Instr.mov rQ rT).exec a3
  let a5 := (Instr.bin .mod rQ rQ rL).exec a4
  let a6 := (Instr.mov rJ rL).exec a5
  let a7 := (Instr.imm rCnt 0).exec a6
  have hrun : Runs (block lagPre) st a7 17 := by
    have h := block_runs lagPre st
    have he : execBlock lagPre st = a7 := rfl
    rw [he] at h
    rwa [lagPre_length] at h
  have p0 : regVal a0 rT = s + 1 := bin_add_val st rT rJ rOne s 1 hJ hOne hAdd
  have p1 : regVal a1 rA = b := by
    rw [show regVal a1 rA = regVal a0 rQ from mov_val a0 rA rQ]
    exact carry (is := lagPre) (j := 0) (k := 1) hQ (by omega) (by decide)
  have p2 : regVal a2 rB = a := by
    rw [show regVal a2 rB = regVal a1 rP from mov_val a1 rB rP]
    exact carry (is := lagPre) (j := 0) (k := 2) hP (by omega) (by decide)
  have p3 : regVal a3 rP = 0 := imm_val a2 rP 0 h0
  have p4 : regVal a4 rQ = s + 1 := by
    rw [show regVal a4 rQ = regVal a3 rT from mov_val a3 rQ rT]
    exact carry (is := lagPre) (j := 1) (k := 4) p0 (by omega) (by decide)
  have p5 : regVal a5 rQ = (s + 1) % L := by
    have h := AssemblyP1.Noisy5BLGuardRAM9.bin_mod_val a4 rQ rQ rL (s + 1) L p4
      (carry (is := lagPre) (j := 0) (k := 4) hL (by omega) (by decide))
    simpa [a5] using h
  have p6 : regVal a6 rJ = L := by
    rw [show regVal a6 rJ = regVal a5 rL from mov_val a5 rJ rL]
    exact carry (is := lagPre) (j := 0) (k := 6) hL (by omega) (by decide)
  have p7 : regVal a7 rCnt = 0 := imm_val a6 rCnt 0 h0
  refine ⟨hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact carry (is := lagPre) (j := 1) (k := 8) p0 (by omega) (by decide)
  · exact carry (is := lagPre) (j := 2) (k := 8) p1 (by omega) (by decide)
  · exact carry (is := lagPre) (j := 3) (k := 8) p2 (by omega) (by decide)
  · exact carry (is := lagPre) (j := 4) (k := 8) p3 (by omega) (by decide)
  · exact carry (is := lagPre) (j := 6) (k := 8) p5 (by omega) (by decide)
  · exact carry (is := lagPre) (j := 7) (k := 8) p6 (by omega) (by decide)
  · exact p7
  · exact agreeExcept_block (by
      intro ii hii rr hrr
      simp only [lagPre, List.mem_cons, List.mem_nil_iff, or_false] at hii
      rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro h; subst h; exact absurd (by decide) hrr))

/-! ## 5. The table write: store the two words and advance -/

/-- Store `acc` and `cnt` at the current table pointer and advance it by two;
advance the coordinate index and decrement the remaining counter. -/
def storeAdv : List Instr :=
  [.store rOut rAcc,
   .bin .add rOut rOut rOne,
   .store rOut rCnt,
   .bin .add rOut rOut rOne,
   .bin .add rS rS rOne,
   .bin .sub rRem rRem rOne]

theorem storeAdv_length : storeAdv.length = 6 := rfl

theorem storeAdv_runs {w : ℕ} (st : State w) (out acc cnt i rem : ℕ)
    (hOut : regVal st rOut = out) (hAcc : regVal st rAcc = acc)
    (hCnt : regVal st rCnt = cnt) (hS : regVal st rS = i)
    (hRem : regVal st rRem = rem) (hOne : regVal st rOne = 1)
    (hOut1 : out + 1 < 2 ^ w) (hOut2 : out + 2 < 2 ^ w)
    (hAccW : acc < 2 ^ w) (hCntW : cnt < 2 ^ w) (hI1 : i + 1 < 2 ^ w) :
    Runs (block storeAdv) st (execBlock storeAdv st) 13 ∧
      (execBlock storeAdv st).mem (encode w out) = encode w acc ∧
      (execBlock storeAdv st).mem (encode w (out + 1)) = encode w cnt ∧
      (∀ x : Word w, x ≠ encode w out → x ≠ encode w (out + 1) →
        (execBlock storeAdv st).mem x = st.mem x) ∧
      regVal (execBlock storeAdv st) rOut = out + 2 ∧
      regVal (execBlock storeAdv st) rS = i + 1 ∧
      regVal (execBlock storeAdv st) rRem = rem - 1 ∧
      AgreeExcept st (execBlock storeAdv st) [rOut, rS, rRem] := by
  let a0 := (Instr.store rOut rAcc).exec st
  let a1 := (Instr.bin .add rOut rOut rOne).exec a0
  let a2 := (Instr.store rOut rCnt).exec a1
  let a3 := (Instr.bin .add rOut rOut rOne).exec a2
  let a4 := (Instr.bin .add rS rS rOne).exec a3
  let a5 := (Instr.bin .sub rRem rRem rOne).exec a4
  have hrun : Runs (block storeAdv) st a5 13 := by
    have h := block_runs storeAdv st
    have he : execBlock storeAdv st = a5 := rfl
    rw [he] at h
    rwa [storeAdv_length] at h
  have hOutW : out < 2 ^ w := by omega
  have p0Out : regVal a0 rOut = out := hOut
  have p0Acc : regVal a0 rAcc = acc := hAcc
  have p0Cnt : regVal a0 rCnt = cnt := hCnt
  have p0One : regVal a0 rOne = 1 := hOne
  have p0Mem : a0.mem (encode w out) = encode w acc := by
    have h1 : a0.mem (encode w out) = st.get rAcc := by
      show (st.write (st.get rOut) (st.get rAcc)).mem (encode w out) = _
      rw [show st.get rOut = encode w out from get_of_regVal st rOut out hOut hOutW]
      exact mem_write_same st _ _
    rw [h1]
    exact get_of_regVal st rAcc acc hAcc hAccW
  have p0Other : ∀ x : Word w, x ≠ encode w out → a0.mem x = st.mem x := by
    intro x hx
    show (st.write (st.get rOut) (st.get rAcc)).mem x = st.mem x
    exact mem_write_other st (st.get rOut) x (st.get rAcc)
      (by rw [get_of_regVal st rOut out hOut hOutW]; exact hx)
  have p1Out : regVal a1 rOut = out + 1 := bin_add_val a0 rOut rOut rOne out 1 p0Out p0One hOut1
  have p1Cnt : regVal a1 rCnt = cnt := by
    simpa [a1, Instr.exec, at_put_other] using p0Cnt
  have p1Acc : regVal a1 rAcc = acc := by
    simpa [a1, Instr.exec, at_put_other] using p0Acc
  have p1One : regVal a1 rOne = 1 := by
    simpa [a1, Instr.exec, at_put_other] using p0One
  have h1mem : a1.mem = a0.mem := rfl
  have p2Mem : a2.mem (encode w (out + 1)) = encode w cnt := by
    have h1out : a1.get rOut = encode w (out + 1) := get_of_regVal a1 rOut (out + 1) p1Out hOut1
    have h2 : a2.mem (encode w (out + 1)) = a1.get rCnt := by
      show (a1.write (a1.get rOut) (a1.get rCnt)).mem (encode w (out + 1)) = _
      rw [h1out]
      exact mem_write_same a1 _ _
    rw [h2]
    exact get_of_regVal a1 rCnt cnt p1Cnt hCntW
  have p2Other : ∀ x : Word w, x ≠ encode w (out + 1) → a2.mem x = a1.mem x := by
    intro x hx
    exact mem_write_other a1 (a1.get rOut) x (a1.get rCnt)
      (by rw [get_of_regVal a1 rOut (out + 1) p1Out hOut1]; exact hx)
  have p2Out : regVal a2 rOut = out + 1 := p1Out
  have p2One : regVal a2 rOne = 1 := p1One
  have p3Out : regVal a3 rOut = out + 2 := bin_add_val a2 rOut rOut rOne (out + 1) 1 p2Out
    p2One hOut2
  have p4S : regVal a4 rS = i + 1 :=
    bin_add_val a3 rS rS rOne i 1 (carry (is := storeAdv) (j := 0) (k := 4) hS (by omega) (by decide))
      (carry (is := storeAdv) (j := 0) (k := 4) hOne (by omega) (by decide)) hI1
  have p5Rem : regVal a5 rRem = rem - 1 :=
    bin_sub_val a4 rRem rRem rOne rem 1 (carry (is := storeAdv) (j := 0) (k := 5) hRem (by omega) (by decide))
      (carry (is := storeAdv) (j := 0) (k := 5) hOne (by omega) (by decide))
  have hne1 : encode w out ≠ encode w (out + 1) := by
    intro h
    have hv := congrArg Fin.val h
    rw [encode_exact w out hOutW, encode_exact w (out + 1) hOut1] at hv
    omega
  refine ⟨hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show a5.mem (encode w out) = encode w acc
    rw [show a5.mem = a2.mem from rfl, p2Other _ hne1, h1mem]
    exact p0Mem
  · exact p2Mem
  · intro x hx0 hx1
    show a5.mem x = st.mem x
    rw [show a5.mem = a2.mem from rfl, p2Other x hx1, h1mem]
    exact p0Other x hx0
  · exact carry (is := storeAdv) (j := 4) (k := 6) p3Out (by omega) (by decide)
  · exact carry (is := storeAdv) (j := 5) (k := 6) p4S (by omega) (by decide)
  · exact p5Rem
  · exact agreeExcept_block (by
      intro ii hii rr hrr
      simp only [storeAdv, List.mem_cons, List.mem_nil_iff, or_false] at hii
      rcases hii with rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · intro h; subst h; exact absurd (by decide) hrr
      · trivial
      · intro h; subst h; exact absurd (by decide) hrr
      · intro h; subst h; exact absurd (by decide) hrr
      · intro h; subst h; exact absurd (by decide) hrr)

/-! ## 6. The driver body, the word-fit bundle and the invariant -/

/-- `GB L = 16 (L-1)` is at most `16 L`. -/
theorem GB_le_mul (L : ℕ) : GB L ≤ 16 * L := by
  unfold GB
  have := Nat.sub_le L 1
  nlinarith

/-- Word fits and layout facts of the driver. -/
structure DrvFits {w : ℕ} (n L u base rb gb : ℕ) (hL0 : 0 < L) (g : DNARead L)
    (r : Fin n → DNARead L) : Prop where
  hL2 : 2 ≤ L
  hn : 0 < n
  hw : 256 ≤ 2 ^ w
  hRbW : rb + n * L + L < 2 ^ w
  hGbW : gb + L ≤ 2 ^ w
  hLw : L < 2 ^ w
  h2w : 2 * L < 2 ^ w
  hL59 : 59 * L < 2 ^ w
  hC0 : 3481 * L < 2 ^ w
  hBig : 14000 * n * L < 2 ^ w
  hBaseW : base + 2 * GB L < 2 ^ w
  hDisjR : base + 2 * GB L ≤ rb
  hDisjG : rb + n * L ≤ gb

theorem DrvFits.hw4 {w n L u base rb gb : ℕ} {hL0 : 0 < L} {g : DNARead L}
    {r : Fin n → DNARead L} (f : DrvFits (w := w) n L u base rb gb hL0 g r) : 4 ≤ 2 ^ w := by
  have := f.hw; omega

theorem DrvFits.hw16 {w n L u base rb gb : ℕ} {hL0 : 0 < L} {g : DNARead L}
    {r : Fin n → DNARead L} (f : DrvFits (w := w) n L u base rb gb hL0 g r) : 16 < 2 ^ w := by
  have := f.hw; omega

theorem DrvFits.hw4lt {w n L u base rb gb : ℕ} {hL0 : 0 < L} {g : DNARead L}
    {r : Fin n → DNARead L} (f : DrvFits (w := w) n L u base rb gb hL0 g r) : 4 < 2 ^ w := by
  have := f.hw; omega

theorem DrvFits.hw0 {w n L u base rb gb : ℕ} {hL0 : 0 < L} {g : DNARead L}
    {r : Fin n → DNARead L} (f : DrvFits (w := w) n L u base rb gb hL0 g r) : 0 < 2 ^ w := by
  have := f.hw; omega

theorem DrvFits.hw1 {w n L u base rb gb : ℕ} {hL0 : 0 < L} {g : DNARead L}
    {r : Fin n → DNARead L} (f : DrvFits (w := w) n L u base rb gb hL0 g r) : 1 < 2 ^ w := by
  have := f.hw; omega

/-- The driver invariant after `i` coordinates: the persistent registers, the
table prefix, and the two flat input regions. -/
structure DrvInv {w : ℕ} (st : State w) (n L u base rb gb : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (hL0 : 0 < L) (i : ℕ) : Prop where
  hN : regVal st rN = n
  hLr : regVal st rL = L
  hOne : regVal st rOne = 1
  hZero : regVal st rZero = 0
  hC0 : regVal st rC0 = 3481 * L
  hL59 : regVal st rL59 = 59 * L
  hBase : regVal st rBase = base
  hRb : regVal st rRb = rb
  hGb : regVal st rGb = gb
  hAi : regVal st rAi = bT L u
  hBi : regVal st rBi = bDen n L
  hTwo : regVal st rTwo = u
  hS : regVal st rS = i
  hOut : regVal st rOut = base + 2 * i
  hRem : regVal st rRem = GB L - i
  hi : i ≤ GB L
  hReads : ReadsFlat st rb r
  hGenome : GenomeFlat st gb g
  hTab : ∀ j : Fin (GB L), j.val < i →
    st.mem (encode w (base + 2 * j.val)) =
      encode w (bX n L (xiSum hL0 r (coordAt L j).1 (coordAt L j).2.1 (coordAt L j).2.2)) ∧
    st.mem (encode w (base + 2 * j.val + 1)) =
      encode w (lagCount hL0 g ((coordAt L j).1.val + 1) (coordAt L j).2.2 (coordAt L j).2.1)

/-- At `i = GB` the invariant is exactly the table `BTabMem` of q17. -/
theorem DrvInv.btab {w n L u base rb gb : ℕ} {st : State w} {g : DNARead L}
    {r : Fin n → DNARead L} {hL0 : 0 < L} {i : ℕ}
    (inv : DrvInv st n L u base rb gb g r hL0 i) (hi : i = GB L) :
    BTabMem st base hL0 g r := by
  intro j
  exact inv.hTab j (by omega)

/-! ## 7. Register preservation through the two loops -/

theorem xiLoop_preserves {q : Reg}
    (h1 : q ∉ [rTmp, rT1, rAdr, rTmp2, rT2, rC, rPm])
    (h2 : q ∉ [rAcc, rTmp, rPm]) (h3 : q ∉ [rPtr, rI]) :
    preserves q xiLoop := by
  unfold xiLoop xiCoord
  refine ⟨?_, ?_, ?_⟩
  · apply preserves_block
    intro ii hii
    simp only [xiInd, List.mem_cons, List.mem_nil_iff, or_false] at hii
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h1
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1.1
    · exact h1.2.1
    · exact h1.2.2.1
    · exact h1.2.2.2.1
    · exact h1.2.2.2.2.1
    · exact h1.2.2.2.2.2.1
    · exact h1.2.2.2.2.2.2
  · apply preserves_block
    intro ii hii
    simp only [xiAcc, List.mem_cons, List.mem_nil_iff, or_false] at hii
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h2
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2.1
    · exact h2.2.1
    · exact h2.2.1
    · exact h2.1
    · exact h2.2.1
    · exact h2.2.1
    · exact h2.1
    · exact h2.2.2
    · exact h2.1
  · apply preserves_block
    intro ii hii
    simp only [xiTail, List.mem_cons, List.mem_nil_iff, or_false] at hii
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h3
    rcases hii with rfl | rfl
    · exact h3.1
    · exact h3.2

theorem lagLoop_preserves {q : Reg}
    (h1 : q ∉ [rAdr, rTmp, rT1, rTmp2, rT2, rC])
    (h2 : q ∉ [rCnt, rP, rTmp, rQ, rJ]) :
    preserves q lagLoop := by
  unfold lagLoop lagBody
  refine ⟨?_, ?_⟩
  · apply preserves_block
    intro ii hii
    simp only [lagInd, List.mem_cons, List.mem_nil_iff, or_false] at hii
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h1
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1.1
    · exact h1.2.1
    · exact h1.2.2.1
    · exact h1.1
    · exact h1.2.2.2.1
    · exact h1.2.2.2.2.1
    · exact h1.2.2.2.2.2
  · apply preserves_block
    intro ii hii
    simp only [lagInc, List.mem_cons, List.mem_nil_iff, or_false] at hii
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h2
    rcases hii with rfl | rfl | rfl | rfl | rfl
    · exact h2.1
    · exact h2.2.1
    · exact h2.2.2.1
    · exact h2.2.2.2.1
    · exact h2.2.2.2.2

/-- The part of the body before the two table stores. -/
def preLag : Code :=
  .seq (block coordSlice) (.seq (block xiPre) (.seq xiLoop
    (.seq (block lagPre) lagLoop)))

/-- Every invariant register is untouched by `preLag`. -/
theorem preLag_preserves {q : Reg}
    (h : q ∉ [rTmp, rJ, rTmp2, rP, rQ, rOff, rA, rB, rI, rPtr, rAcc, rT1, rAdr, rT2, rC, rPm,
      rT, rCnt]) :
    preserves q preLag := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  refine ⟨preserves_block _ _ ?_, preserves_block _ _ ?_, ?_, ?_, ?_⟩
  · intro ii hii
    simp only [coordSlice, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h0
    · exact h3
    · exact h4
  · intro ii hii
    simp only [xiPre, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
  · exact xiLoop_preserves (by simp [h11, h0, h12, h2, h13, h14, h15])
      (by simp [h10, h0, h15]) (by simp [h9, h8])
  · apply preserves_block
    intro ii hii
    simp only [lagPre, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h16
    · exact h6
    · exact h7
    · exact h3
    · exact h4
    · exact h4
    · exact h1
    · exact h17
  · exact lagLoop_preserves (by simp [h12, h0, h11, h2, h13, h14])
      (by simp [h17, h3, h0, h4, h1])

theorem xiLoop_memSafe : memSafeCode xiLoop := by
  unfold xiLoop xiCoord
  exact ⟨memSafeCode_block (by decide), memSafeCode_block (by decide), memSafeCode_block (by decide)⟩

theorem lagLoop_memSafe : memSafeCode lagLoop := by
  unfold lagLoop lagBody
  exact ⟨memSafeCode_block (by decide), memSafeCode_block (by decide)⟩

theorem preLag_memSafe : memSafeCode preLag := by
  unfold preLag
  exact ⟨memSafeCode_block (by decide), memSafeCode_block (by decide), xiLoop_memSafe,
    memSafeCode_block (by decide), lagLoop_memSafe⟩

/-- The coordinate index `i` splits as `s = i/16 < L-1`. -/
theorem coordSlice_div_lt {L i : ℕ} (hi : i < GB L) : i / 16 < L - 1 := by
  unfold GB at hi
  exact Nat.div_lt_of_lt_mul hi

/-- The registers carried by `DrvInv`. -/
def invRegList : List Reg :=
  [rN, rL, rOne, rZero, rC0, rL59, rBase, rRb, rGb, rAi, rBi, rTwo, rS, rOut, rRem]

/-- **The mem-safe prefix of one coordinate.**  From the driver invariant at
`i`, the slice, the xi prelude, the xi loop, the lag prelude and the lag scan
run in `42 n + 28 L + 51` steps, leaving the two table words in `rAcc`/`rCnt`,
the invariant register values unchanged, and the memory untouched. -/
theorem preLag_runs {w n L u base rb gb : ℕ} (st : State w) (g : DNARead L)
    (r : Fin n → DNARead L) (hL0 : 0 < L) (fits : DrvFits (w := w) n L u base rb gb hL0 g r)
    (i : ℕ) (hi : i < GB L) (inv : DrvInv st n L u base rb gb g r hL0 i) :
    ∃ t, Runs preLag st t (42 * n + 28 * L + 51) ∧
      DrvInv t n L u base rb gb g r hL0 i ∧
      t.mem = st.mem ∧
      regVal t rAcc =
        bX n L (xiSum hL0 r (coordAt L ⟨i, hi⟩).1 (coordAt L ⟨i, hi⟩).2.1 (coordAt L ⟨i, hi⟩).2.2) ∧
      regVal t rCnt =
        lagCount hL0 g ((coordAt L ⟨i, hi⟩).1.val + 1) (coordAt L ⟨i, hi⟩).2.2 (coordAt L ⟨i, hi⟩).2.1 := by
  set j : Fin (GB L) := ⟨i, hi⟩ with hj
  set s : Fin (L - 1) := (coordAt L j).1 with hs
  set a : DNA := (coordAt L j).2.1 with ha
  set b : DNA := (coordAt L j).2.2 with hb
  have hsv : s.val = i / 16 := rfl
  have hav : a.val = i % 16 / 4 := rfl
  have hbv : b.val = i % 4 := rfl
  have h16mod : i % 16 % 4 = i % 4 := by
    have h := Nat.mod_mul_right_mod i 4 4
    exact h
  have hsl : i / 16 < L - 1 := coordSlice_div_lt hi
  have hsvL : s.val < L := by omega
  have hLpos : 0 < L := hL0
  -- the slice
  set t1 : State w := execBlock coordSlice st with ht1
  obtain ⟨hR1, hJ1, hP1, hQ1, hA1⟩ :=
    coordSlice_runs st i inv.hS fits.hw16 fits.hw4lt
  -- the xi prelude
  have hJ1' : regVal t1 rJ = s.val := by rw [hJ1, hsv]
  have hP1' : regVal t1 rP = a.val := by rw [hP1, hav]
  have hQ1' : regVal t1 rQ = b.val := by rw [hQ1, hbv, h16mod]
  have hAdd : s.val + 1 < 2 ^ w := by
    have := fits.hLw
    omega
  set t2 : State w := execBlock xiPre t1 with ht2
  obtain ⟨hR2, hOff2, hA2, hB2, hI2, hPtr2, hAcc2, hA2agr⟩ :=
    xiPre_runs t1 n L s.val a.val b.val rb
      (hA1 rN (by decide) |>.trans inv.hN) (hA1 rL (by decide) |>.trans inv.hLr)
      (hA1 rOne (by decide) |>.trans inv.hOne) hJ1' hP1' hQ1'
      (hA1 rRb (by decide) |>.trans inv.hRb) hAdd fits.hw0
  -- the reads region is untouched by the two blocks
  have hm1 : t1.mem = st.mem :=
    AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hR1 (memSafeCode_block (by decide))
  have hm2 : t2.mem = t1.mem :=
    AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hR2 (memSafeCode_block (by decide))
  have hreads2 : ReadsFlat t2 rb r := by
    intro ii jj
    rw [hm2, hm1]
    exact inv.hReads ii jj
  -- the xi loop
  have hAcc0 : ((regVal t2 rAcc : ℕ) : ℤ) =
      3481 * (L : ℤ) * ((n - n : ℕ) : ℤ) +
        (L : ℤ) * xiLSum hL0 s a b ((List.ofFn r).take (n - n)) := by
    rw [hAcc2, Nat.sub_self]
    simp [xiLSum]
  obtain ⟨t3, K3, hR3, hK3, hAcc3⟩ :=
    xiLoop_runs t2 n L hL0 r s a b rb fits.hRbW fits.hw4 fits.hLw fits.hL59 fits.hC0 fits.hBig n
      ⟨le_rfl, hA2agr rN (by decide) |>.trans (hA1 rN (by decide) |>.trans inv.hN),
       hA2agr rL (by decide) |>.trans (hA1 rL (by decide) |>.trans inv.hLr),
       hA2agr rOne (by decide) |>.trans (hA1 rOne (by decide) |>.trans inv.hOne),
       hA2agr rZero (by decide) |>.trans (hA1 rZero (by decide) |>.trans inv.hZero),
       hOff2, hA2agr rC0 (by decide) |>.trans (hA1 rC0 (by decide) |>.trans inv.hC0),
       hA2agr rL59 (by decide) |>.trans (hA1 rL59 (by decide) |>.trans inv.hL59),
       hA2, hB2, hI2, by rw [hPtr2, Nat.sub_self, Nat.zero_mul, Nat.add_zero],
       hAcc0, hreads2⟩
  -- the lag prelude
  have hJ3 : regVal t3 rJ = s.val :=
    (regVal_of_preserves hR3 (xiLoop_preserves (q := rJ) (by decide) (by decide) (by decide))).trans hJ1'
  have hP3 : regVal t3 rP = a.val :=
    (regVal_of_preserves hR3 (xiLoop_preserves (q := rP) (by decide) (by decide) (by decide))).trans hP1'
  have hQ3 : regVal t3 rQ = b.val :=
    (regVal_of_preserves hR3 (xiLoop_preserves (q := rQ) (by decide) (by decide) (by decide))).trans hQ1'
  set t4 : State w := execBlock lagPre t3 with ht4
  obtain ⟨hR4, hT4, hA4, hB4, hP4, hQ4, hJ4, hCnt4, hA4agr⟩ :=
    lagPre_runs t3 L s.val a.val b.val
      (regVal_of_preserves hR3 (xiLoop_preserves (q := rL) (by decide) (by decide) (by decide)) |>.trans
        (hA2agr rL (by decide) |>.trans (hA1 rL (by decide) |>.trans inv.hLr)))
      (regVal_of_preserves hR3 (xiLoop_preserves (q := rOne) (by decide) (by decide) (by decide)) |>.trans
        (hA2agr rOne (by decide) |>.trans (hA1 rOne (by decide) |>.trans inv.hOne)))
      hJ3 hP3 hQ3 hAdd fits.hw0
  -- the genome region is untouched
  have hm3 : t3.mem = t2.mem :=
    AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hR3 xiLoop_memSafe
  have hm4 : t4.mem = t3.mem :=
    AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hR4 (memSafeCode_block (by decide))
  have hgenome4 : GenomeFlat t4 gb g := by
    intro ii
    rw [hm4, hm3, hm2, hm1]
    exact inv.hGenome ii
  -- the lag scan
  obtain ⟨t5, K5, hR5, hK5, hCnt5⟩ :=
    lagScan_runs t4 L hL0 g gb b a (s.val + 1)
      fits.hGbW fits.hw4 fits.hLw fits.h2w (by omega)
      (hA4agr rL (by decide) |>.trans
        (regVal_of_preserves hR3 (xiLoop_preserves (q := rL) (by decide) (by decide) (by decide)) |>.trans
          (hA2agr rL (by decide) |>.trans (hA1 rL (by decide) |>.trans inv.hLr))))
      (hA4agr rGb (by decide) |>.trans
        (regVal_of_preserves hR3 (xiLoop_preserves (q := rGb) (by decide) (by decide) (by decide)) |>.trans
          (hA2agr rGb (by decide) |>.trans (hA1 rGb (by decide) |>.trans inv.hGb))))
      hA4 hB4
      (hA4agr rOne (by decide) |>.trans
        (regVal_of_preserves hR3 (xiLoop_preserves (q := rOne) (by decide) (by decide) (by decide)) |>.trans
          (hA2agr rOne (by decide) |>.trans (hA1 rOne (by decide) |>.trans inv.hOne))))
      hT4 hP4 hQ4 hJ4 hCnt4 hgenome4
  -- assemble
  have hR3' : Runs xiLoop t2 t3 (42 * n + 1) := by rw [← hK3]; exact hR3
  have hR5' : Runs lagLoop t4 t5 (28 * L + 1) := by rw [← hK5]; exact hR5
  have hRun : Runs preLag st t5 (42 * n + 28 * L + 51) := by
    have hKc : 1 + 13 + (1 + 15 + (1 + (42 * n + 1) + (1 + 17 + (28 * L + 1)))) =
        42 * n + 28 * L + 51 := by ring
    exact hKc ▸ Runs.seq hR1 (Runs.seq hR2 (Runs.seq hR3' (Runs.seq hR4 hR5')))
  have hmem5 : t5.mem = t4.mem := AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hR5 lagLoop_memSafe
  have hmem : t5.mem = st.mem := by rw [hmem5, hm4, hm3, hm2, hm1]
  have hAcc5 : regVal t5 rAcc = bX n L (xiSum hL0 r s a b) := by
    have h4 : regVal t4 rAcc = regVal t3 rAcc := hA4agr rAcc (by decide)
    have h5 : regVal t5 rAcc = regVal t4 rAcc :=
      regVal_of_preserves hR5 (lagLoop_preserves (q := rAcc) (by decide) (by decide))
    rw [h5, h4]
    exact hAcc3
  have hnot : ∀ q ∈ invRegList, q ∉ [rTmp, rJ, rTmp2, rP, rQ, rOff, rA, rB, rI, rPtr, rAcc,
      rT1, rAdr, rT2, rC, rPm, rT, rCnt] := by decide
  have hcarry : ∀ q ∈ invRegList, regVal t5 q = regVal st q := fun q hq =>
    regVal_of_preserves hRun (preLag_preserves (hnot q hq))
  refine ⟨t5, hRun, ?_, hmem, hAcc5, hCnt5⟩
  exact
    ⟨(hcarry rN (by decide)).trans inv.hN,
     (hcarry rL (by decide)).trans inv.hLr,
     (hcarry rOne (by decide)).trans inv.hOne,
     (hcarry rZero (by decide)).trans inv.hZero,
     (hcarry rC0 (by decide)).trans inv.hC0,
     (hcarry rL59 (by decide)).trans inv.hL59,
     (hcarry rBase (by decide)).trans inv.hBase,
     (hcarry rRb (by decide)).trans inv.hRb,
     (hcarry rGb (by decide)).trans inv.hGb,
     (hcarry rAi (by decide)).trans inv.hAi,
     (hcarry rBi (by decide)).trans inv.hBi,
     (hcarry rTwo (by decide)).trans inv.hTwo,
     (hcarry rS (by decide)).trans inv.hS,
     (hcarry rOut (by decide)).trans inv.hOut,
     (hcarry rRem (by decide)).trans inv.hRem,
     inv.hi,
     (by intro ii jj; rw [hmem]; exact inv.hReads ii jj),
     (by intro ii; rw [hmem]; exact inv.hGenome ii),
     fun j' hj' => by rw [hmem]; exact inv.hTab j' hj'⟩

/-- The offset word `bX` is at most `6962 n L`. -/
theorem bX_le {n L : ℕ} (hL : 0 < L) (r : Fin n → DNARead L) (s : Fin (L - 1)) (a b : DNA) :
    bX n L (xiSum hL r s a b) ≤ 6962 * n * L := by
  set xi := xiSum hL r s a b with hxi
  clear_value xi
  have hxib : (xi.natAbs : ℤ) ≤ (3481 * n : ℕ) := by
    have h := xiSum_abs hL r s a b
    rw [← hxi] at h
    exact_mod_cast h
  have hxi_hi : xi ≤ 3481 * (n : ℤ) := by
    have h1 := Int.le_natAbs (a := xi)
    have h2 : ((3481 * n : ℕ) : ℤ) = 3481 * (n : ℤ) := by push_cast; ring
    linarith
  have hxi_lo : -(3481 * (n : ℤ)) ≤ xi := by
    have h1 := neg_natAbs_le xi
    have h2 : ((3481 * n : ℕ) : ℤ) = 3481 * (n : ℤ) := by push_cast; ring
    linarith
  have hoff : (bOff n L : ℤ) = 3481 * (n : ℤ) * (L : ℤ) := by simp [bOff]
  have hLz : (0 : ℤ) ≤ (L : ℤ) := by positivity
  have hC : (0 : ℤ) ≤ (bOff n L : ℤ) + (L : ℤ) * xi := by
    have hmul : (L : ℤ) * (-(3481 * (n : ℤ))) ≤ (L : ℤ) * xi :=
      mul_le_mul_of_nonneg_left hxi_lo hLz
    nlinarith
  have hA : ((bX n L xi : ℕ) : ℤ) = (bOff n L : ℤ) + (L : ℤ) * xi :=
    Int.toNat_of_nonneg hC
  have hle : ((bX n L xi : ℕ) : ℤ) ≤ ((6962 * n * L : ℕ) : ℤ) := by
    rw [hA]
    push_cast
    nlinarith
  exact_mod_cast hle

/-- **The table write.**  From the driver invariant at `i < GB` and the two
computed words, the write block stores them at `base + 2i` and `base + 2i + 1`
and re-establishes the invariant at `i+1`. -/
theorem storeStep {w n L u base rb gb : ℕ} (st : State w) (g : DNARead L)
    (r : Fin n → DNARead L) (hL0 : 0 < L) (fits : DrvFits (w := w) n L u base rb gb hL0 g r)
    (i : ℕ) (hi : i < GB L) (inv : DrvInv st n L u base rb gb g r hL0 i)
    (hAcc : regVal st rAcc =
      bX n L (xiSum hL0 r (coordAt L ⟨i, hi⟩).1 (coordAt L ⟨i, hi⟩).2.1 (coordAt L ⟨i, hi⟩).2.2))
    (hCnt : regVal st rCnt =
      lagCount hL0 g ((coordAt L ⟨i, hi⟩).1.val + 1) (coordAt L ⟨i, hi⟩).2.2 (coordAt L ⟨i, hi⟩).2.1) :
    ∃ t, Runs (block storeAdv) st t 13 ∧ DrvInv t n L u base rb gb g r hL0 (i + 1) := by
  set j : Fin (GB L) := ⟨i, hi⟩ with hj
  set s : Fin (L - 1) := (coordAt L j).1 with hs
  set a : DNA := (coordAt L j).2.1 with ha
  set b : DNA := (coordAt L j).2.2 with hb
  have hOut : regVal st rOut = base + 2 * i := inv.hOut
  have hOut0 : base + 2 * i < 2 ^ w := by
    have := fits.hBaseW
    omega
  have hOut1 : base + 2 * i + 1 < 2 ^ w := by
    have := fits.hBaseW
    have h2 : 2 * i + 1 < 2 * GB L := by omega
    omega
  have hOut2 : base + 2 * i + 2 < 2 ^ w := by
    have := fits.hBaseW
    have h2 : 2 * i + 2 ≤ 2 * GB L := by omega
    omega
  have hAccW : regVal st rAcc < 2 ^ w := by
    rw [hAcc]
    have hBig' : 6962 * n * L ≤ 14000 * n * L :=
      Nat.mul_le_mul_right L (Nat.mul_le_mul_right n (by norm_num))
    exact lt_of_le_of_lt (bX_le hL0 r s a b) (lt_of_le_of_lt hBig' fits.hBig)
  have hCntW : regVal st rCnt < 2 ^ w := by
    rw [hCnt]
    exact lt_of_le_of_lt (lagCount_le hL0 g _ b a) fits.hLw
  have hGBw : GB L < 2 ^ w := by
    have := fits.hBaseW
    omega
  have hI1 : i + 1 < 2 ^ w := by omega
  set t : State w := execBlock storeAdv st with ht
  obtain ⟨hR, hM0, hM1, hOther, hOutT, hST, hRemT, hAgr⟩ :=
    storeAdv_runs st (base + 2 * i) (regVal st rAcc) (regVal st rCnt) i (GB L - i)
      hOut rfl rfl inv.hS inv.hRem inv.hOne hOut1 hOut2 hAccW hCntW hI1
  refine ⟨t, hR, ?_⟩
  have hS' : regVal t rS = i + 1 := hST
  have hRem' : regVal t rRem = GB L - (i + 1) := by
    rw [hRemT]
    omega
  have hOut' : regVal t rOut = base + 2 * (i + 1) := by
    rw [hOutT]
    ring
  have hmemReads : ReadsFlat t rb r := by
    intro ii jj
    have hlt : rb + ii.val * L + jj.val < 2 ^ w := by
      have h1 : ii.val * L + jj.val < n * L := by
        have := ii.isLt; have := jj.isLt; have := fits.hn
        nlinarith
      have := fits.hRbW
      omega
    have hne0 : encode w (rb + ii.val * L + jj.val) ≠ encode w (base + 2 * i) := by
      apply encode_ne hlt hOut0
      have := fits.hDisjR
      omega
    have hne1 : encode w (rb + ii.val * L + jj.val) ≠ encode w (base + 2 * i + 1) := by
      apply encode_ne hlt hOut1
      have := fits.hDisjR
      omega
    rw [hOther _ hne0 hne1]
    exact inv.hReads ii jj
  have hmemGenome : GenomeFlat t gb g := by
    intro ii
    have hlt : gb + ii.val < 2 ^ w := by
      have h1 := ii.isLt
      have h2 := fits.hGbW
      omega
    have hne0 : encode w (gb + ii.val) ≠ encode w (base + 2 * i) := by
      apply encode_ne hlt hOut0
      have := fits.hDisjG
      have := fits.hDisjR
      omega
    have hne1 : encode w (gb + ii.val) ≠ encode w (base + 2 * i + 1) := by
      apply encode_ne hlt hOut1
      have := fits.hDisjG
      have := fits.hDisjR
      omega
    rw [hOther _ hne0 hne1]
    exact inv.hGenome ii
  have hTab' : ∀ j' : Fin (GB L), j'.val < i + 1 →
      t.mem (encode w (base + 2 * j'.val)) =
        encode w (bX n L (xiSum hL0 r (coordAt L j').1 (coordAt L j').2.1 (coordAt L j').2.2)) ∧
      t.mem (encode w (base + 2 * j'.val + 1)) =
        encode w (lagCount hL0 g ((coordAt L j').1.val + 1) (coordAt L j').2.2 (coordAt L j').2.1) := by
    intro j' hj'
    by_cases hlt : j'.val < i
    · have h1 := inv.hTab j' hlt
      have hb0 : base + 2 * j'.val < 2 ^ w := by
        have := fits.hBaseW; omega
      have hb1 : base + 2 * j'.val + 1 < 2 ^ w := by
        have := fits.hBaseW; omega
      have hne0 : encode w (base + 2 * j'.val) ≠ encode w (base + 2 * i) := by
        apply encode_ne hb0 hOut0; omega
      have hne0' : encode w (base + 2 * j'.val) ≠ encode w (base + 2 * i + 1) := by
        apply encode_ne hb0 hOut1; omega
      have hne1 : encode w (base + 2 * j'.val + 1) ≠ encode w (base + 2 * i) := by
        apply encode_ne hb1 hOut0; omega
      have hne1' : encode w (base + 2 * j'.val + 1) ≠ encode w (base + 2 * i + 1) := by
        apply encode_ne hb1 hOut1; omega
      exact ⟨by rw [hOther _ hne0 hne0']; exact h1.1,
        by rw [hOther _ hne1 hne1']; exact h1.2⟩
    · have he : j'.val = i := by omega
      have hje : j' = j := Fin.ext (by rw [hj]; exact he)
      subst hje
      refine ⟨?_, ?_⟩
      · rw [show base + 2 * j.val = base + 2 * i from by rw [show j.val = i from rfl]]
        rw [hAcc] at hM0
        exact hM0
      · rw [show base + 2 * j.val + 1 = base + 2 * i + 1 from by rw [show j.val = i from rfl]]
        rw [hCnt] at hM1
        exact hM1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS', hOut', hRem', by omega,
    hmemReads, hmemGenome, hTab'⟩
  · exact (hAgr rN (by decide)).trans inv.hN
  · exact (hAgr rL (by decide)).trans inv.hLr
  · exact (hAgr rOne (by decide)).trans inv.hOne
  · exact (hAgr rZero (by decide)).trans inv.hZero
  · exact (hAgr rC0 (by decide)).trans inv.hC0
  · exact (hAgr rL59 (by decide)).trans inv.hL59
  · exact (hAgr rBase (by decide)).trans inv.hBase
  · exact (hAgr rRb (by decide)).trans inv.hRb
  · exact (hAgr rGb (by decide)).trans inv.hGb
  · exact (hAgr rAi (by decide)).trans inv.hAi
  · exact (hAgr rBi (by decide)).trans inv.hBi
  · exact (hAgr rTwo (by decide)).trans inv.hTwo

/-- The per-coordinate body: the mem-safe prefix, then the table write. -/
def drvBody : Code := .seq preLag (block storeAdv)

/-- The coordinate loop. -/
def drvLoop : Code := .loop rRem drvBody

/-- **One coordinate of the driver.**  From the invariant at `i < GB` the body
runs in `42 n + 28 L + 65` steps and re-establishes it at `i+1`. -/
theorem drvStep {w n L u base rb gb : ℕ} (st : State w) (g : DNARead L)
    (r : Fin n → DNARead L) (hL0 : 0 < L) (fits : DrvFits (w := w) n L u base rb gb hL0 g r)
    (i : ℕ) (hi : i < GB L) (inv : DrvInv st n L u base rb gb g r hL0 i) :
    ∃ t, Runs drvBody st t (42 * n + 28 * L + 65) ∧
      DrvInv t n L u base rb gb g r hL0 (i + 1) := by
  obtain ⟨t1, hR1, inv1, hmem1, hAcc1, hCnt1⟩ := preLag_runs st g r hL0 fits i hi inv
  obtain ⟨t2, hR2, inv2⟩ := storeStep t1 g r hL0 fits i hi inv1 hAcc1 hCnt1
  refine ⟨t2, ?_, inv2⟩
  have hKc : 1 + (42 * n + 28 * L + 51) + 13 = 42 * n + 28 * L + 65 := by ring
  exact hKc ▸ Runs.seq hR1 hR2

/-- **The coordinate driver.**  From the invariant at `i` the loop runs
`(42 n + 28 L + 66) (GB - i) + 1` steps and leaves the invariant at `GB`,
i.e. the full table `BTabMem`. -/
theorem drvLoop_runs {w n L u base rb gb : ℕ} (st : State w) (g : DNARead L)
    (r : Fin n → DNARead L) (hL0 : 0 < L) (fits : DrvFits (w := w) n L u base rb gb hL0 g r)
    (i : ℕ) (inv : DrvInv st n L u base rb gb g r hL0 i) :
    ∃ t K, Runs drvLoop st t K ∧
      K = (42 * n + 28 * L + 66) * (GB L - i) + 1 ∧
      DrvInv t n L u base rb gb g r hL0 (GB L) := by
  have aux : ∀ k, k ≤ GB L → ∀ (s : State w), DrvInv s n L u base rb gb g r hL0 (GB L - k) →
      ∃ t K, Runs drvLoop s t K ∧ K = (42 * n + 28 * L + 66) * k + 1 ∧
        DrvInv t n L u base rb gb g r hL0 (GB L) := by
    intro k
    induction k with
    | zero =>
        intro hk s invs
        have hz : regVal s rRem = 0 := by rw [invs.hRem]; omega
        exact ⟨s, 1, Runs.done hz, by ring, by rwa [Nat.sub_zero] at invs⟩
    | succ k ih =>
        intro hk s invs
        have hk' : k ≤ GB L := by omega
        have hpos : 0 < GB L := by
          have := fits.hL2
          unfold GB
          omega
        have hi : GB L - (k + 1) < GB L := by omega
        obtain ⟨t, hR, invt⟩ := drvStep s g r hL0 fits (GB L - (k + 1)) hi invs
        have hinvt : DrvInv t n L u base rb gb g r hL0 (GB L - k) := by
          have he : GB L - (k + 1) + 1 = GB L - k := by omega
          rwa [he] at invt
        obtain ⟨t', K', hR', hK', inv'⟩ := ih hk' t hinvt
        refine ⟨t', 1 + (42 * n + 28 * L + 65) + K', Runs.more ?_ hR hR', ?_, inv'⟩
        · change regVal s rRem ≠ 0
          rw [invs.hRem]
          omega
        · rw [hK']
          ring
  have hk : GB L - (GB L - i) = i := Nat.sub_sub_self inv.hi
  obtain ⟨t, K, hR, hK, inv'⟩ := aux (GB L - i) (by omega : GB L - i ≤ GB L) st (by rwa [hk])
  exact ⟨t, K, hR, hK, inv'⟩

/-! ## 8. Transfer to the `(BND)` walk registers -/

/-- Move the prepared constants into the registers q17's `bndLoop` reads. -/
def bndSetup : List Instr :=
  [.mov wT rAi,
   .mov wDen rBi,
   .bin .sub rTmp rL rOne,
   .imm rTmp2 16,
   .bin .mul wRem rTmp rTmp2,
   .mov wPtr rBase,
   .bin .mul wC rC0 rN,
   .mov wU rTwo,
   .imm wOK 1,
   .imm wOne 1]

theorem bndSetup_length : bndSetup.length = 10 := rfl

theorem bndSetup_runs {w : ℕ} (st : State w) (n L u base : ℕ)
    (hAi : regVal st rAi = bT L u) (hBi : regVal st rBi = bDen n L)
    (hTwo : regVal st rTwo = u) (hC0 : regVal st rC0 = 3481 * L)
    (hN : regVal st rN = n) (hBase : regVal st rBase = base)
    (hL : regVal st rL = L) (hOne : regVal st rOne = 1)
    (h16 : 16 < 2 ^ w) (hMul1 : (L - 1) * 16 < 2 ^ w)
    (hMul2 : 3481 * L * n < 2 ^ w) (h1 : 1 < 2 ^ w) :
    Runs (block bndSetup) st (execBlock bndSetup st) 21 ∧
      regVal (execBlock bndSetup st) wT = bT L u ∧
      regVal (execBlock bndSetup st) wDen = bDen n L ∧
      regVal (execBlock bndSetup st) wU = u ∧
      regVal (execBlock bndSetup st) wC = bOff n L ∧
      regVal (execBlock bndSetup st) wPtr = base ∧
      regVal (execBlock bndSetup st) wRem = GB L ∧
      regVal (execBlock bndSetup st) wOK = 1 ∧
      regVal (execBlock bndSetup st) wOne = 1 ∧
      AgreeExcept st (execBlock bndSetup st)
        [wT, wDen, rTmp, rTmp2, wRem, wPtr, wC, wU, wOK, wOne] := by
  let c0 := (Instr.mov wT rAi).exec st
  let c1 := (Instr.mov wDen rBi).exec c0
  let c2 := (Instr.bin .sub rTmp rL rOne).exec c1
  let c3 := (Instr.imm rTmp2 16).exec c2
  let c4 := (Instr.bin .mul wRem rTmp rTmp2).exec c3
  let c5 := (Instr.mov wPtr rBase).exec c4
  let c6 := (Instr.bin .mul wC rC0 rN).exec c5
  let c7 := (Instr.mov wU rTwo).exec c6
  let c8 := (Instr.imm wOK 1).exec c7
  let c9 := (Instr.imm wOne 1).exec c8
  have hrun : Runs (block bndSetup) st c9 21 := by
    have h := block_runs bndSetup st
    have he : execBlock bndSetup st = c9 := rfl
    rw [he] at h
    rwa [bndSetup_length] at h
  have q0 : regVal c0 wT = bT L u := mov_val st wT rAi |>.trans hAi
  have q1 : regVal c1 wDen = bDen n L :=
    (mov_val c0 wDen rBi).trans (regVal_carry' bndSetup st (r := rBi) (j := 0) (k := 2) (x := bDen n L) (by decide) hBi (by decide))
  have q2 : regVal c2 rTmp = L - 1 := bin_sub_val c1 rTmp rL rOne L 1
    (regVal_carry' bndSetup st (r := rL) (j := 0) (k := 2) (x := L) (by decide) hL (by decide))
    (regVal_carry' bndSetup st (r := rOne) (j := 0) (k := 2) (x := 1) (by decide) hOne (by decide))
  have q3 : regVal c3 rTmp2 = 16 := imm_val c2 rTmp2 16 h16
  have q4 : regVal c4 wRem = GB L := by
    have h := bin_mul_val c3 wRem rTmp rTmp2 (L - 1) 16
      (regVal_carry' bndSetup st (r := rTmp) (j := 3) (k := 4) (x := L - 1) (by decide) q2 (by decide))
      (regVal_carry' bndSetup st (r := rTmp2) (j := 4) (k := 5) (x := 16) (by decide) q3 (by decide)) hMul1
    rw [h]
    unfold GB
    ring
  have q5 : regVal c5 wPtr = base := mov_val c4 wPtr rBase |>.trans (regVal_carry' bndSetup st (r := rBase) (j := 0) (k := 6) (x := base) (by decide) hBase (by decide))
  have q6 : regVal c6 wC = bOff n L := by
    have h := bin_mul_val c5 wC rC0 rN (3481 * L) n
      (regVal_carry' bndSetup st (r := rC0) (j := 0) (k := 6) (x := 3481 * L) (by decide) hC0 (by decide))
      (regVal_carry' bndSetup st (r := rN) (j := 0) (k := 6) (x := n) (by decide) hN (by decide)) hMul2
    rw [h]
    unfold bOff
    ring
  have q7 : regVal c7 wU = u := mov_val c6 wU rTwo |>.trans (regVal_carry' bndSetup st (r := rTwo) (j := 0) (k := 7) (x := u) (by decide) hTwo (by decide))
  have q8 : regVal c8 wOK = 1 := imm_val c7 wOK 1 h1
  have q9 : regVal c9 wOne = 1 := imm_val c8 wOne 1 h1
  refine ⟨hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, agreeExcept_block (by
    intro ii hii rr hrr
    simp only [bndSetup, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro h; subst h; exact absurd (by decide) hrr))⟩
  · exact regVal_carry' bndSetup st (r := wT) (j := 1) (k := 10) (x := bT L u) (by decide) q0 (by decide)
  · exact regVal_carry' bndSetup st (r := wDen) (j := 2) (k := 10) (x := bDen n L) (by decide) q1 (by decide)
  · exact regVal_carry' bndSetup st (r := wU) (j := 8) (k := 10) (x := u) (by decide) q7 (by decide)
  · exact regVal_carry' bndSetup st (r := wC) (j := 7) (k := 10) (x := bOff n L) (by decide) q6 (by decide)
  · exact regVal_carry' bndSetup st (r := wPtr) (j := 6) (k := 10) (x := base) (by decide) q5 (by decide)
  · exact regVal_carry' bndSetup st (r := wRem) (j := 5) (k := 10) (x := GB L) (by decide) q4 (by decide)
  · exact regVal_carry' bndSetup st (r := wOK) (j := 9) (k := 10) (x := 1) (by decide) q8 (by decide)
  · exact q9

/-! ## 9. Word fits from the gate -/

/-- Under the gate and the layout assumptions, the driver's word-fit bundle. -/
theorem drvFits_of_gate {n L u base rb gb : ℕ} (hgate : gate L u n = true)
    (hL : 2 ≤ L) (hu : 3 ≤ u) (g : DNARead L) (r : Fin n → DNARead L) (hL0 : 0 < L)
    (hRbW : rb + n * L + L < 2 ^ width n L)
    (hGbW : gb + L ≤ 2 ^ width n L)
    (hBaseW : base + 2 * GB L < 2 ^ width n L)
    (hDisjR : base + 2 * GB L ≤ rb) (hDisjG : rb + n * L ≤ gb) :
    DrvFits (w := width n L) n L u base rb gb hL0 g r := by
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h35⟩ := gate_facts hgate hL hu
  have hPw2 : 2 ≤ Pw n L := le_trans (by norm_num) h35
  have hPwlt : Pw n L < 2 ^ width n L := by
    have := pw_pow_lt_width (n := n) (L := L) (a := 1) (by norm_num) (by omega)
    simpa using this
  have hsq := pw_pow_lt_width (n := n) (L := L) (a := 2) (by norm_num) (by omega)
  rw [pow_two] at hsq
  refine ⟨hL, hn0, ?_, hRbW, hGbW, ?_, ?_, ?_, ?_, ?_, hBaseW, hDisjR, hDisjG⟩
  · have : (256 : ℕ) ≤ Pw n L := le_trans (by norm_num) h35
    exact le_trans this (le_of_lt hPwlt)
  · exact lt_of_le_of_lt hLP hPwlt
  · have hle : 2 * L ≤ Pw n L * Pw n L :=
      calc 2 * L ≤ 2 * Pw n L := Nat.mul_le_mul_left 2 hLP
        _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_right (Pw n L) hPw2
    exact lt_of_le_of_lt hle hsq
  · have h59 : 59 ≤ Pw n L := le_trans (by norm_num) h35
    have hle : 59 * L ≤ Pw n L * Pw n L :=
      calc 59 * L ≤ 59 * Pw n L := Nat.mul_le_mul_left 59 hLP
        _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_right (Pw n L) h59
    exact lt_of_le_of_lt hle hsq
  · have h3481 : 3481 ≤ Pw n L := le_trans (by norm_num) h35
    have hle : 3481 * L ≤ Pw n L * Pw n L :=
      calc 3481 * L ≤ 3481 * Pw n L := Nat.mul_le_mul_left 3481 hLP
        _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_right (Pw n L) h3481
    exact lt_of_le_of_lt hle hsq
  · have h14000 : 14000 ≤ Pw n L := le_trans (by norm_num) h35
    have hle : 14000 * n * L ≤ Pw n L * Pw n L := by
      calc 14000 * n * L = 14000 * (n * L) := by ring
        _ ≤ Pw n L * Pw n L := Nat.mul_le_mul h14000 hnLP
    exact lt_of_le_of_lt hle hsq

/-! ## 10. The `(BND)` stage: build the table, then walk it -/

/-- The `(BND)` stage: the coordinate driver followed by q17's table walk. -/
def bndStage : Code := .seq drvLoop (.seq (block bndSetup) bndLoop)

/-- **The `(BND)` stage.**  From the flat input regions, the register inputs
and the layout, the stage runs in `(42 n + 28 L + 114) (16 (L-1)) + 25` steps,
builds the table itself (`BTabMem` is no longer a prepared input), walks it,
and leaves in `wOK` the `(BND)` conjunct bit of `psiOK`. -/
theorem bndStage_runs {n L u base rb gb : ℕ} (hgate : gate L u n = true)
    (hL : 2 ≤ L) (hu : 3 ≤ u) (hn : 0 < n) (hL0 : 0 < L)
    (g : DNARead L) (r : Fin n → DNARead L) (st : State (width n L))
    (hN : regVal st rN = n) (hLr : regVal st rL = L) (hOne : regVal st rOne = 1)
    (hZero : regVal st rZero = 0) (hC0 : regVal st rC0 = 3481 * L)
    (hL59 : regVal st rL59 = 59 * L) (hBase : regVal st rBase = base)
    (hRb : regVal st rRb = rb) (hGb : regVal st rGb = gb)
    (hAi : regVal st rAi = bT L u) (hBi : regVal st rBi = bDen n L)
    (hTwo : regVal st rTwo = u) (hS0 : regVal st rS = 0)
    (hOut0 : regVal st rOut = base) (hRem0 : regVal st rRem = GB L)
    (hRbW : rb + n * L + L < 2 ^ width n L)
    (hGbW : gb + L ≤ 2 ^ width n L)
    (hBaseW : base + 2 * GB L < 2 ^ width n L)
    (hDisjR : base + 2 * GB L ≤ rb) (hDisjG : rb + n * L ≤ gb)
    (hReads : ReadsFlat st rb r) (hGenome : GenomeFlat st gb g) :
    ∃ t K, Runs bndStage st t K ∧ K = (42 * n + 28 * L + 114) * GB L + 25 ∧
      (regVal t wOK = 1 ↔ bndConjOK hn hL0 u g r = true) := by
  have fits := drvFits_of_gate hgate hL hu g r hL0 hRbW hGbW hBaseW hDisjR hDisjG
  have inv0 : DrvInv st n L u base rb gb g r hL0 0 :=
    ⟨hN, hLr, hOne, hZero, hC0, hL59, hBase, hRb, hGb, hAi, hBi, hTwo, hS0,
     by rw [hOut0]; ring, by rw [hRem0]; omega, by omega, hReads, hGenome,
     fun j hj => by omega⟩
  obtain ⟨t1, K1, hR1, hK1, inv1⟩ := drvLoop_runs st g r hL0 fits 0 inv0
  set t2 : State (width n L) := execBlock bndSetup t1 with ht2
  obtain ⟨hR2, hT2, hDen2, hU2, hC2, hPtr2, hRem2, hOK2, hOne2, hAgr2⟩ :=
    bndSetup_runs t1 n L u base inv1.hAi inv1.hBi inv1.hTwo inv1.hC0 inv1.hN inv1.hBase
      inv1.hLr inv1.hOne fits.hw16
      (by
        have h1 : GB L ≤ 2 * GB L := by omega
        have h2 : 2 * GB L ≤ base + 2 * GB L := Nat.le_add_left _ _
        have h3 : (L - 1) * 16 = GB L := by unfold GB; ring
        rw [h3]
        exact lt_of_le_of_lt (le_trans h1 h2) fits.hBaseW)
      (by
        have h : 3481 * L * n ≤ 14000 * n * L := by
          rw [show 3481 * L * n = 3481 * (n * L) by ring,
            show 14000 * n * L = 14000 * (n * L) by ring]
          exact Nat.mul_le_mul_right _ (by norm_num)
        exact lt_of_le_of_lt h fits.hBig)
      fits.hw1
  have htab2 : BTabMem t2 base hL0 g r := by
    have hm2 : t2.mem = t1.mem :=
      AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hR2 (memSafeCode_block (by decide))
    intro j
    rw [hm2]
    exact (inv1.btab rfl) j
  have invB : BLoopInv t2 n L u base g r hL0 0 1 :=
    ⟨inv1.hN, inv1.hLr, hU2, hC2, hT2, hDen2, hOne2, hPtr2, hRem2, hOK2,
     by
      rw [ite_eq_left (by intro j hj; omega)],
     htab2, by omega⟩
  obtain ⟨t3, K3, hR3, hK3, hiff, hRem3, hPtr3⟩ :=
    bndLoop_conj t2 g r hgate hL hu hn hL0 hBaseW 0 1 invB
  have hRun : Runs bndStage st t3 ((42 * n + 28 * L + 114) * GB L + 25) := by
    have h := Runs.seq hR1 (Runs.seq hR2 hR3)
    have hK : 1 + K1 + (1 + 21 + K3) = (42 * n + 28 * L + 114) * GB L + 25 := by
      rw [hK1, hK3, Nat.sub_zero]
      ring
    exact hK ▸ h
  exact ⟨t3, _, hRun, rfl, hiff⟩

/-- The `(BND)` stage cost is `O(nL)`: under `L ≤ n` it is at most
`2944 nL + 25`. -/
theorem bndStage_cost_le {n L : ℕ} (hL : 2 ≤ L) (hLn : L ≤ n) :
    (42 * n + 28 * L + 114) * GB L + 25 ≤ 2944 * n * L + 25 := by
  have hGB : GB L ≤ 16 * L := GB_le_mul L
  have h1 : (42 * n + 28 * L + 114) * GB L ≤ (42 * n + 28 * n + 114) * (16 * L) :=
    Nat.mul_le_mul (by omega) hGB
  have h3' : 1824 * L ≤ 1824 * n * L := by
    have h1' : 1824 * L ≤ 1824 * n := Nat.mul_le_mul_left 1824 hLn
    have h2' : 1824 * n ≤ 1824 * n * L := by
      calc 1824 * n = 1824 * n * 1 := by ring
        _ ≤ 1824 * n * L := Nat.mul_le_mul_left _ (by omega)
    exact le_trans h1' h2'
  have hmain : (42 * n + 28 * L + 114) * GB L ≤ 2944 * n * L := by
    calc (42 * n + 28 * L + 114) * GB L
        ≤ (42 * n + 28 * n + 114) * (16 * L) := h1
      _ = 1120 * n * L + 1824 * L := by ring
      _ ≤ 1120 * n * L + 1824 * n * L := Nat.add_le_add_left h3' _
      _ = 2944 * n * L := by ring
  exact Nat.add_le_add_right hmain 25
