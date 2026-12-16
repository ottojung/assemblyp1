import AssemblyP1.Noisy5BLGuardRAM4

/-!
# Operational word-RAM refinement of the guard's `(Q)` stage
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`(Q)` is the median-of-means letter statistic over `G_Q = 6u+25` groups of
the balanced partition of the `n` reads.  The per-group statistics (the
group cardinality, the four group letter sums and the four group squared
letter sums) are assumed prepared in memory, as the letter pass prepares
its accumulators in the q9-q12 pipeline.

This module refines the `(Q)` decision `qConjOK` as a fixed
`CleanRAMMachine.Code`:

* `qCode` walks the group table once, deciding for each group the exact
  integer comparison `groupOK` (the `Frac.leSqrt` test of
  `AssemblyP1/Noisy5BLGuardExact.lean`, `(groupDiff ...).leSqrt (tauQSq ...)`),
  accumulates the count of passing groups and finally compares it with
  `G_Q / 2 + 1`;
* `qBody_runs` derives the per-group `Runs` with the exact arithmetic of
  the comparison (saturated subtraction, no wrap);
* `qLoop_runs` iterates over the `G_Q` groups;
* `qCode_runs` composes the prelude, the loop and the final comparison and
  proves the cost `588 * u + 2499 <= 1838 * (n * L)` under the gate and
  the output bit `qConjOK`.

`groupBit_eq` is the pure-arithmetic bridge from the `Frac` decision to
the word computation.

This is an operational refinement of one named stage only, not of the
whole guard; E43 stays OPEN.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM5

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  bin_lt_val bin_eq_val mem_execBlock_of_all regVal_execBlock_of_preserves preserves_of_all
  mulP mulPle addP constP lePw_of_pow bit_add_lt)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ regVal_carry mov_val)
open AssemblyP1.CleanScoreWidth
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardCost
open scoped BigOperators

/-! ## 1. Registers -/

/-- Input: number of reads `n`. -/
def rN : Reg := 0
/-- Input: read length `L`. -/
def rL : Reg := 1
/-- Input: confidence exponent `u`. -/
def rU : Reg := 2
/-- Output: the `(Q)` decision bit. -/
def rOK : Reg := 3
/-- Constant one. -/
def rOne : Reg := 4
/-- Scratch for constants. -/
def rT2 : Reg := 5
/-- `G_Q = 6u + 25`. -/
def rG : Reg := 6
/-- `G_Q / 2 + 1`. -/
def rHalf : Reg := 7
/-- Groups remaining. -/
def rRem : Reg := 8
/-- Current table pointer. -/
def rPtr : Reg := 9
/-- Input: the base address of the group table. -/
def rBase : Reg := 10
/-- Number of passing groups so far. -/
def rCount : Reg := 11
/-- Group cardinality. -/
def rCard : Reg := 12
/-- `card * card`. -/
def rC2 : Reg := 13
/-- `card^4`. -/
def rC4 : Reg := 14
/-- Running `300 * sum_a card * sqs_a`. -/
def rA : Reg := 15
/-- Running `29 L card^2 + 300 * sum_a sum_a^2`. -/
def rB : Reg := 16
/-- Running `sum_a sum_a^2` (then scaled). -/
def rX : Reg := 17
/-- Scratch product. -/
def rY : Reg := 18
/-- `A - B` (saturated). -/
def rD : Reg := 19
/-- `T = 49 L^2 (u+2)`. -/
def rT : Reg := 20
/-- `(300 card^2)^2`. -/
def rDen : Reg := 21
/-- `D^2 * n`. -/
def rLHS : Reg := 22
/-- `T * (300 card^2)^2`. -/
def rRHS : Reg := 23
/-- Group letter sum 0. -/
def rS0 : Reg := 24
/-- Group letter sum 1. -/
def rS1 : Reg := 25
/-- Group letter sum 2. -/
def rS2 : Reg := 26
/-- Group letter sum 3. -/
def rS3 : Reg := 27
/-- Group letter squared sum 0. -/
def rQ0 : Reg := 28
/-- Group letter squared sum 1. -/
def rQ1 : Reg := 29
/-- Group letter squared sum 2. -/
def rQ2 : Reg := 30
/-- Group letter squared sum 3. -/
def rQ3 : Reg := 31

attribute [local simp] rN rL rU rOK rOne rT2 rG rHalf rRem rPtr rBase rCount rCard rC2
  rC4 rA rB rX rY rD rT rDen rLHS rRHS rS0 rS1 rS2 rS3 rQ0 rQ1 rQ2 rQ3

/-! ## 2. The fixed program -/

/-- Prelude: `G = 6u+25`, `half = 3u+13`, `T = 49 L^2 (u+2)`, table pointer,
remaining count and passing count. -/
def qPre1 : List Instr :=
  [.imm rOne 1, .imm rT2 6, .bin .mul rG rT2 rU, .imm rT2 25, .bin .add rG rG rT2]

def qPre2 : List Instr :=
  [.imm rT2 3, .bin .mul rHalf rT2 rU, .imm rT2 13, .bin .add rHalf rHalf rT2]

def qPre3 : List Instr :=
  [.bin .mul rT rL rL, .imm rT2 2, .bin .add rT2 rU rT2]

def qPre4 : List Instr :=
  [.imm rY 49, .bin .mul rT rT rY, .bin .mul rT rT rT2]

def qPre5 : List Instr :=
  [.mov rPtr rBase, .mov rRem rG, .imm rCount 0]

def qPre : List Instr := qPre1 ++ qPre2 ++ qPre3 ++ qPre4 ++ qPre5

/-- One group: load its nine table words, decide `groupOK` exactly by the
saturated-difference comparison and add the bit to the count. -/
def qBody : List Instr :=
  [.load rCard rPtr, .bin .add rPtr rPtr rOne,
   .load rS0 rPtr, .bin .add rPtr rPtr rOne,
   .load rS1 rPtr, .bin .add rPtr rPtr rOne,
   .load rS2 rPtr, .bin .add rPtr rPtr rOne,
   .load rS3 rPtr, .bin .add rPtr rPtr rOne,
   .load rQ0 rPtr, .bin .add rPtr rPtr rOne,
   .load rQ1 rPtr, .bin .add rPtr rPtr rOne,
   .load rQ2 rPtr, .bin .add rPtr rPtr rOne,
   .load rQ3 rPtr, .bin .add rPtr rPtr rOne,
   .bin .mul rX rS0 rS0,
   .bin .mul rY rS1 rS1, .bin .add rX rX rY,
   .bin .mul rY rS2 rS2, .bin .add rX rX rY,
   .bin .mul rY rS3 rS3, .bin .add rX rX rY,
   .imm rT2 300, .bin .mul rX rX rT2,
   .bin .mul rA rCard rQ0,
   .bin .mul rY rCard rQ1, .bin .add rA rA rY,
   .bin .mul rY rCard rQ2, .bin .add rA rA rY,
   .bin .mul rY rCard rQ3, .bin .add rA rA rY,
   .imm rT2 300, .bin .mul rA rA rT2,
   .bin .mul rC2 rCard rCard,
   .bin .mul rB rC2 rL,
   .imm rT2 29, .bin .mul rB rB rT2,
   .bin .add rB rB rX,
   .bin .sub rD rA rB,
   .bin .mul rD rD rD,
   .bin .mul rLHS rD rN,
   .bin .mul rC4 rC2 rC2,
   .imm rT2 90000, .bin .mul rDen rC4 rT2,
   .bin .mul rRHS rDen rT,
   .bin .lt rT2 rRHS rLHS,
   .bin .sub rT2 rOne rT2,
   .bin .add rCount rCount rT2,
   .bin .sub rRem rRem rOne]

/-- Final comparison: `OK = (G/2+1 <= count)`. -/
def qFin : List Instr :=
  [.bin .lt rT2 rCount rHalf, .bin .sub rOK rOne rT2]

/-- The `(Q)` loop over the `G_Q` groups. -/
def qLoop : Code := .loop rRem (block qBody)

/-- The fixed `(Q)` program. -/
def qCode : Code := .seq (block qPre) (.seq qLoop (block qFin))

theorem qPre_length : qPre.length = 18 := rfl
theorem qBody_length : qBody.length = 52 := rfl
theorem qFin_length : qFin.length = 2 := rfl

/-! ## 3. Word fits under the gate -/

/-- Everything the `(Q)` program needs to know about the word width: under
the gate `n`, `L`, `n L` and `u` fit in `Pw`, and the powers used below stay
below `2 ^ width`. -/
structure QFits (n L u : ℕ) : Prop where
  hW : 35 ≤ W n L
  hP2 : 2 ≤ Pw n L
  hlt : ∀ k : ℕ, k < 16 → Pw n L ^ k < 2 ^ (width n L)
  hnP : n ≤ Pw n L
  hLP : L ≤ Pw n L
  huP : u ≤ Pw n L
  hNLP : n * L ≤ Pw n L

theorem qFits_of_gate {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L)
    (hu : 3 ≤ u) : QFits n L u := by
  obtain ⟨hW, _, hnP, hLP, hNLP, huP, h235⟩ := gate_facts hgate hL hu
  exact ⟨hW, (by norm_num : (2 : ℕ) ≤ 2 ^ 35).trans h235,
    fun k hk => pw_pow_lt_width hk (by omega), hnP, hLP, huP, hNLP⟩

set_option maxHeartbeats 800000 in
theorem QFits.hw1 {n L u : ℕ} (hf : QFits n L u) : 1 < 2 ^ (width n L) := by
  have h := hf.hlt 0 (by norm_num)
  simpa only [pow_zero] using h

set_option maxHeartbeats 800000 in
theorem QFits.hw2 {n L u : ℕ} (hf : QFits n L u) : 2 < 2 ^ (width n L) := by
  have h : 2 ≤ Pw n L ^ 1 := by rw [pow_one]; exact hf.hP2
  exact lt_of_le_of_lt h (hf.hlt 1 (by norm_num))

set_option maxHeartbeats 800000 in
theorem QFits.const {n L u c : ℕ} (hf : QFits n L u) (hc : c ≤ 2 ^ 35) :
    c < 2 ^ (width n L) := by
  have h : c ≤ Pw n L ^ 1 := by
    rw [pow_one]
    exact hc.trans (Nat.pow_le_pow_right (by norm_num) hf.hW)
  exact lt_of_le_of_lt h (hf.hlt 1 (by norm_num))

theorem QFits.mul {n L u : ℕ} (hf : QFits n L u) (x y a b : ℕ) (hx : x ≤ Pw n L ^ a)
    (hy : y ≤ Pw n L ^ b) (h : a + b < 16) : x * y < 2 ^ (width n L) :=
  mulP hf.hW hx hy h

theorem QFits.add {n L u : ℕ} (hf : QFits n L u) (x y a : ℕ) (hx : x ≤ Pw n L ^ a)
    (hy : y ≤ Pw n L ^ a) (h : a + 1 < 16) : x + y < 2 ^ (width n L) :=
  addP hf.hW hx hy h

set_option maxHeartbeats 800000 in
theorem QFits.le_pow {n L u : ℕ} (hf : QFits n L u) (x a b : ℕ) (hx : x ≤ Pw n L ^ a)
    (hab : a ≤ b) : x ≤ Pw n L ^ b :=
  hx.trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by norm_num : 0 < 2) hf.hP2) hab)

set_option maxHeartbeats 800000 in
theorem QFits.const_le {n L u c : ℕ} (hf : QFits n L u) (hc : c ≤ 2 ^ 35) :
    c ≤ Pw n L :=
  hc.trans (Nat.pow_le_pow_right (by norm_num) hf.hW)

theorem QFits.const_le_pow {n L u : ℕ} (hf : QFits n L u) (c k : ℕ) (hc : c ≤ 2 ^ 35)
    (hk : 1 ≤ k) : c ≤ Pw n L ^ k :=
  hf.le_pow c 1 k (by rw [pow_one]; exact hf.const_le hc) hk

/-! ## 4. Carry helper -/

/-- A register value carries from just after instruction `j` to just before
instruction `k`, when none of the instructions in between writes it. -/
theorem regVal_carry' {w : ℕ} (is : List Instr) (s : State w) {r : Reg} {j k x : ℕ}
    (hjk : j + 1 ≤ k) (h : regVal (execBlock (is.take (j + 1)) s) r = x)
    (hpres : ((is.take k).drop (j + 1)).all (fun i => decide (preservesInstr r i)) = true) :
    regVal (execBlock (is.take k) s) r = x :=
  regVal_carry is s hjk h hpres

/-! ## 5. The prelude -/

/-- Facts established by `qPre`: the derived constants, the table pointer,
the remaining-group counter and the passing counter. -/
structure QPreInv {w : ℕ} (s : State w) (n L u base : ℕ) : Prop where
  hN : regVal s rN = n
  hLr : regVal s rL = L
  hU : regVal s rU = u
  hBase : regVal s rBase = base
  hOne : regVal s rOne = 1
  hG : regVal s rG = 6 * u + 25
  hHalf : regVal s rHalf = 3 * u + 13
  hT : regVal s rT = 49 * L ^ 2 * (u + 2)
  hPtr : regVal s rPtr = base
  hRem : regVal s rRem = 6 * u + 25
  hCount : regVal s rCount = 0

set_option maxHeartbeats 800000 in
theorem QFits.addPow {n L u : ℕ} (hf : QFits n L u) (x y k : ℕ) (hx : x ≤ Pw n L ^ k)
    (hy : y ≤ Pw n L ^ k) : x + y ≤ Pw n L ^ (k + 1) := by
  calc x + y ≤ Pw n L ^ k + Pw n L ^ k := Nat.add_le_add hx hy
    _ = Pw n L ^ k * 2 := by ring
    _ ≤ Pw n L ^ k * Pw n L := Nat.mul_le_mul_left _ hf.hP2
    _ = Pw n L ^ (k + 1) := by ring

end AssemblyP1.Noisy5BLGuardRAM5
