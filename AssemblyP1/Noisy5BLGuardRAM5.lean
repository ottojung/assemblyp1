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
  mulP mulPle addP constP lePw_of_pow bit_add_lt AgreeExcept)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ regVal_carry mov_val)
open AssemblyP1.Noisy5BLGuardRAM (regVal_of_preserves)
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

def qPre3a : List Instr :=
  [.bin .mul rT rL rL, .imm rT2 2, .bin .add rT2 rU rT2]

def qPre3b : List Instr :=
  [.imm rY 49, .bin .mul rT rT rY, .bin .mul rT rT rT2]

def qPre4 : List Instr :=
  [.mov rPtr rBase, .mov rRem rG, .imm rCount 0]

def qPre : List Instr := qPre1 ++ qPre2 ++ qPre3a ++ qPre3b ++ qPre4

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

/-- The width and size facts consumed by the `(S)` chain, defined in
`Noisy5BLGuardCost`: `gate_facts`' seven facts plus the arithmetic
consequences the chain uses. -/
theorem qFits_of_gateFacts {n L u : ℕ} (h : GateFacts n L u) : QFits n L u := by
  obtain ⟨hW, _, hnP, hLP, hNLP, huP, h235⟩ := h.toTuple
  exact ⟨hW, (by norm_num : (2 : ℕ) ≤ 2 ^ 35).trans h235,
    fun k hk => pw_pow_lt_width hk (by omega), hnP, hLP, huP, hNLP⟩

theorem qFits_of_gate {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L)
    (hu : 3 ≤ u) : QFits n L u :=
  qFits_of_gateFacts (GateFacts.of_gate hgate hL hu)

set_option maxHeartbeats 800000 in
theorem QFits.hw1 {n L u : ℕ} (hf : QFits n L u) : 1 < 2 ^ (width n L) := by
  have h := hf.hlt 0 (by norm_num)
  simpa only [pow_zero] using h

set_option maxHeartbeats 800000 in
theorem QFits.hw2 {n L u : ℕ} (hf : QFits n L u) : 2 < 2 ^ (width n L) := by
  have h : 2 ≤ Pw n L ^ 1 := by rw [pow_one]; exact hf.hP2
  exact lt_of_le_of_lt h (hf.hlt 1 (by norm_num))

set_option maxHeartbeats 800000 in
theorem QFits.const {n L u : ℕ} (hf : QFits n L u) (c : ℕ) (hc : c ≤ 2 ^ 35) :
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
theorem QFits.const_le {n L u : ℕ} (hf : QFits n L u) (c : ℕ) (hc : c ≤ 2 ^ 35) :
    c ≤ Pw n L :=
  hc.trans (Nat.pow_le_pow_right (by norm_num) hf.hW)

theorem QFits.const_le_pow {n L u : ℕ} (hf : QFits n L u) (c k : ℕ) (hc : c ≤ 2 ^ 35)
    (hk : 1 ≤ k) : c ≤ Pw n L ^ k :=
  hf.le_pow c 1 k (by rw [pow_one]; exact hf.const_le c hc) hk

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
theorem QFits.hPpos {n L u : ℕ} (hf : QFits n L u) : 0 < Pw n L :=
  lt_of_lt_of_le (by norm_num) hf.hP2

theorem QFits.hPone {n L u : ℕ} (hf : QFits n L u) : 1 ≤ Pw n L := by
  have := hf.hP2; omega

theorem QFits.sqPw {n L u : ℕ} (_hf : QFits n L u) {x : ℕ} (h : x ≤ Pw n L) :
    x * x ≤ Pw n L ^ 2 := by
  rw [pow_two]
  exact Nat.mul_le_mul h h

theorem QFits.sqLt {n L u : ℕ} (hf : QFits n L u) {x : ℕ} (h : x ≤ Pw n L) :
    x * x < 2 ^ (width n L) :=
  lt_of_le_of_lt (hf.sqPw h) (hf.hlt 2 (by norm_num))

theorem QFits.sum2Le {n L u : ℕ} (hf : QFits n L u) {a b : ℕ} (ha : a ≤ Pw n L)
    (hb : b ≤ Pw n L) : a * a + b * b ≤ Pw n L ^ 3 := by
  calc a * a + b * b ≤ Pw n L ^ 2 + Pw n L ^ 2 := Nat.add_le_add (hf.sqPw ha) (hf.sqPw hb)
    _ = Pw n L ^ 2 * 2 := by ring
    _ ≤ Pw n L ^ 2 * Pw n L := Nat.mul_le_mul_left _ hf.hP2
    _ = Pw n L ^ 3 := by ring

theorem QFits.sum4Le {n L u : ℕ} (hf : QFits n L u) {a b c d : ℕ} (ha : a ≤ Pw n L)
    (hb : b ≤ Pw n L) (hc : c ≤ Pw n L) (hd : d ≤ Pw n L) :
    ((a * a + b * b) + c * c) + d * d ≤ Pw n L ^ 4 := by
  have h3 : ((a * a + b * b) + c * c) + d * d ≤
      ((Pw n L ^ 2 + Pw n L ^ 2) + Pw n L ^ 2) + Pw n L ^ 2 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hf.sqPw ha) (hf.sqPw hb)) (hf.sqPw hc))
      (hf.sqPw hd)
  have e : ((Pw n L ^ 2 + Pw n L ^ 2) + Pw n L ^ 2) + Pw n L ^ 2 = Pw n L ^ 2 * 4 := by ring
  have h4 : Pw n L ^ 2 * 4 ≤ Pw n L ^ 4 := by
    have h4p : 4 ≤ Pw n L := hf.const_le 4 (by norm_num)
    calc Pw n L ^ 2 * 4 ≤ Pw n L ^ 2 * Pw n L := Nat.mul_le_mul_left _ h4p
      _ = Pw n L ^ 3 := by ring
      _ ≤ Pw n L ^ 4 := Nat.pow_le_pow_right hf.hPpos (by norm_num)
  calc ((a * a + b * b) + c * c) + d * d
      ≤ ((Pw n L ^ 2 + Pw n L ^ 2) + Pw n L ^ 2) + Pw n L ^ 2 := h3
    _ = Pw n L ^ 2 * 4 := e
    _ ≤ Pw n L ^ 4 := h4

set_option maxHeartbeats 800000 in
theorem QFits.addPow {n L u : ℕ} (hf : QFits n L u) (x y k : ℕ) (hx : x ≤ Pw n L ^ k)
    (hy : y ≤ Pw n L ^ k) : x + y ≤ Pw n L ^ (k + 1) := by
  calc x + y ≤ Pw n L ^ k + Pw n L ^ k := Nat.add_le_add hx hy
    _ = Pw n L ^ k * 2 := by ring
    _ ≤ Pw n L ^ k * Pw n L := Nat.mul_le_mul_left _ hf.hP2
    _ = Pw n L ^ (k + 1) := by ring


/-- The prelude as a nested `Code` (the flat list `qPre` holds the same instructions). -/
def qPreCode : Code := .seq (block qPre1) (.seq (block qPre2) (.seq (block qPre3a) (.seq (block qPre3b) (block qPre4))))

theorem qPre1_length : qPre1.length = 5 := rfl
theorem qPre2_length : qPre2.length = 4 := rfl
theorem qPre3a_length : qPre3a.length = 3 := rfl
theorem qPre3b_length : qPre3b.length = 3 := rfl
theorem qPre4_length : qPre4.length = 3 := rfl

/-- A block preserves a register when no instruction writes it. -/
theorem preserves_of_dests {r : Reg} {is : List Instr}
    (h : is.all (fun i => decide (preservesInstr r i)) = true) : preserves r (block is) :=
  preserves_block r is (fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi))

theorem lePw1 {n L u : ℕ} (hf : QFits n L u) : u ≤ Pw n L ^ 1 := by
  rw [pow_one]; exact hf.huP

set_option maxHeartbeats 400000 in
theorem qPre1_runs {n L u : ℕ} (s : State (width n L)) (hf : QFits n L u)
    (hU : regVal s rU = u) :
    ∃ t, Runs (block qPre1) s t 11 ∧ regVal t rOne = 1 ∧ regVal t rG = 6 * u + 25 := by
  let a0 := (Instr.imm rOne 1).exec s
  let a1 := (Instr.imm rT2 6).exec a0
  let a2 := (Instr.bin .mul rG rT2 rU).exec a1
  let a3 := (Instr.imm rT2 25).exec a2
  let a4 := (Instr.bin .add rG rG rT2).exec a3
  have hbody : Runs (block qPre1) s a4 11 := by
    have h := block_runs qPre1 s
    have he : execBlock qPre1 s = a4 := rfl
    rw [he] at h
    rwa [qPre1_length] at h
  have p0 : regVal a0 rOne = 1 := imm_val s rOne 1 hf.hw1
  have p0U : regVal a0 rU = u := by simpa [a0, Instr.exec, at_put_other] using hU
  have p1 : regVal a1 rT2 = 6 := imm_val a0 rT2 6 (hf.const 6 (by norm_num))
  have p1U : regVal a1 rU = u := by simpa [a1, Instr.exec, at_put_other] using p0U
  have h6u : 6 * u < 2 ^ (width n L) := by
    have h : 6 * u ≤ Pw n L ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (hf.const_le 6 (by norm_num)) hf.huP
    exact lt_of_le_of_lt h (hf.hlt 2 (by norm_num))
  have p2 : regVal a2 rG = 6 * u := bin_mul_val a1 rG rT2 rU 6 u p1 p1U h6u
  have p2T2 : regVal a2 rT2 = 6 := by simpa [a2, Instr.exec, at_put_other] using p1
  have p3 : regVal a3 rT2 = 25 := imm_val a2 rT2 25 (hf.const 25 (by norm_num))
  have p3G : regVal a3 rG = 6 * u := by simpa [a3, Instr.exec, at_put_other] using p2
  have hG : 6 * u + 25 < 2 ^ (width n L) := by
    have h1 : 6 * u ≤ Pw n L ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (hf.const_le 6 (by norm_num)) hf.huP
    have h2 : 25 ≤ Pw n L ^ 2 := hf.const_le_pow 25 2 (by norm_num) (by norm_num)
    exact lt_of_le_of_lt (hf.addPow (6 * u) 25 2 h1 h2) (hf.hlt 3 (by norm_num))
  have p4 : regVal a4 rG = 6 * u + 25 := bin_add_val a3 rG rG rT2 (6 * u) 25 p3G p3 hG
  have p4one : regVal a4 rOne = 1 := by
    have q2 : regVal a2 rOne = 1 := by simpa [a2, a1, Instr.exec, at_put_other] using p0
    have q3 : regVal a3 rOne = 1 := by simpa [a3, Instr.exec, at_put_other] using q2
    simpa [a4, Instr.exec, at_put_other] using q3
  exact ⟨a4, hbody, p4one, p4⟩

set_option maxHeartbeats 400000 in
theorem qPre2_runs {n L u : ℕ} (s : State (width n L)) (hf : QFits n L u)
    (hU : regVal s rU = u) :
    ∃ t, Runs (block qPre2) s t 9 ∧ regVal t rHalf = 3 * u + 13 := by
  let a0 := (Instr.imm rT2 3).exec s
  let a1 := (Instr.bin .mul rHalf rT2 rU).exec a0
  let a2 := (Instr.imm rT2 13).exec a1
  let a3 := (Instr.bin .add rHalf rHalf rT2).exec a2
  have hbody : Runs (block qPre2) s a3 9 := by
    have h := block_runs qPre2 s
    have he : execBlock qPre2 s = a3 := rfl
    rw [he] at h
    rwa [qPre2_length] at h
  have p0 : regVal a0 rT2 = 3 := imm_val s rT2 3 (hf.const 3 (by norm_num))
  have p0U : regVal a0 rU = u := by simpa [a0, Instr.exec, at_put_other] using hU
  have h3u : 3 * u < 2 ^ (width n L) := by
    have h : 3 * u ≤ Pw n L ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (hf.const_le 3 (by norm_num)) hf.huP
    exact lt_of_le_of_lt h (hf.hlt 2 (by norm_num))
  have p1 : regVal a1 rHalf = 3 * u := bin_mul_val a0 rHalf rT2 rU 3 u p0 p0U h3u
  have p2 : regVal a2 rT2 = 13 := imm_val a1 rT2 13 (hf.const 13 (by norm_num))
  have p2H : regVal a2 rHalf = 3 * u := by simpa [a2, Instr.exec, at_put_other] using p1
  have hH : 3 * u + 13 < 2 ^ (width n L) := by
    have h1 : 3 * u ≤ Pw n L ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (hf.const_le 3 (by norm_num)) hf.huP
    have h2 : 13 ≤ Pw n L ^ 2 := hf.const_le_pow 13 2 (by norm_num) (by norm_num)
    exact lt_of_le_of_lt (hf.addPow (3 * u) 13 2 h1 h2) (hf.hlt 3 (by norm_num))
  exact ⟨a3, hbody, bin_add_val a2 rHalf rHalf rT2 (3 * u) 13 p2H p2 hH⟩

set_option maxHeartbeats 400000 in
theorem qPre3a_runs {n L u : ℕ} (s : State (width n L)) (hf : QFits n L u)
    (hU : regVal s rU = u) (hL : regVal s rL = L) :
    ∃ t, Runs (block qPre3a) s t 7 ∧ regVal t rT = L * L ∧ regVal t rT2 = u + 2 := by
  let a0 := (Instr.bin .mul rT rL rL).exec s
  let a1 := (Instr.imm rT2 2).exec a0
  let a2 := (Instr.bin .add rT2 rU rT2).exec a1
  have hbody : Runs (block qPre3a) s a2 7 := by
    have h := block_runs qPre3a s
    have he : execBlock qPre3a s = a2 := rfl
    rw [he] at h
    rwa [qPre3a_length] at h
  have hL2 : L * L ≤ Pw n L ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hf.hLP hf.hLP
  have p0 : regVal a0 rT = L * L :=
    bin_mul_val s rT rL rL L L hL hL (lt_of_le_of_lt hL2 (hf.hlt 2 (by norm_num)))
  have p0U : regVal a0 rU = u := by simpa [a0, Instr.exec, at_put_other] using hU
  have p1 : regVal a1 rT2 = 2 := imm_val a0 rT2 2 (hf.const 2 (by norm_num))
  have p1U : regVal a1 rU = u := by simpa [a1, Instr.exec, at_put_other] using p0U
  have hu2 : u + 2 < 2 ^ (width n L) := by
    have h := hf.addPow u 2 1 (lePw1 hf) (hf.const_le_pow 2 1 (by norm_num) (by norm_num))
    exact lt_of_le_of_lt (by simpa using h) (hf.hlt 2 (by norm_num))
  exact ⟨a2, hbody, by simpa [a2, a1, Instr.exec, at_put_other] using p0,
    bin_add_val a1 rT2 rU rT2 u 2 p1U p1 hu2⟩

set_option maxHeartbeats 400000 in
theorem qPre3b_runs {n L u : ℕ} (s : State (width n L)) (hf : QFits n L u)
    (hT : regVal s rT = L * L) (hT2 : regVal s rT2 = u + 2) :
    ∃ t, Runs (block qPre3b) s t 7 ∧ regVal t rT = 49 * L ^ 2 * (u + 2) := by
  let a0 := (Instr.imm rY 49).exec s
  let a1 := (Instr.bin .mul rT rT rY).exec a0
  let a2 := (Instr.bin .mul rT rT rT2).exec a1
  have hbody : Runs (block qPre3b) s a2 7 := by
    have h := block_runs qPre3b s
    have he : execBlock qPre3b s = a2 := rfl
    rw [he] at h
    rwa [qPre3b_length] at h
  have p0 : regVal a0 rY = 49 := imm_val s rY 49 (hf.const 49 (by norm_num))
  have p0T : regVal a0 rT = L * L := by simpa [a0, Instr.exec, at_put_other] using hT
  have p0T2 : regVal a0 rT2 = u + 2 := by simpa [a0, Instr.exec, at_put_other] using hT2
  have hL49 : (L * L) * 49 < 2 ^ (width n L) := by
    have h : (L * L) * 49 ≤ Pw n L ^ 3 := by
      have h1 : L * L ≤ Pw n L ^ 2 := by
        rw [pow_two]; exact Nat.mul_le_mul hf.hLP hf.hLP
      have h2 : 49 ≤ Pw n L := hf.const_le 49 (by norm_num)
      calc (L * L) * 49 ≤ Pw n L ^ 2 * Pw n L := Nat.mul_le_mul h1 h2
        _ = Pw n L ^ 3 := by ring
    exact lt_of_le_of_lt h (hf.hlt 3 (by norm_num))
  have p1 : regVal a1 rT = (L * L) * 49 := bin_mul_val a0 rT rT rY (L * L) 49 p0T p0 hL49
  have p1T2 : regVal a1 rT2 = u + 2 := by simpa [a1, Instr.exec, at_put_other] using p0T2
  have hT5 : ((L * L) * 49) * (u + 2) < 2 ^ (width n L) := by
    have hu2 : u + 2 ≤ Pw n L ^ 2 := by
      have h := hf.addPow u 2 1 (lePw1 hf) (hf.const_le_pow 2 1 (by norm_num) (by norm_num))
      simpa using h
    have h : ((L * L) * 49) * (u + 2) ≤ Pw n L ^ 5 := by
      have h1 : (L * L) * 49 ≤ Pw n L ^ 3 := by
        have h1' : L * L ≤ Pw n L ^ 2 := by
          rw [pow_two]; exact Nat.mul_le_mul hf.hLP hf.hLP
        have h2 : 49 ≤ Pw n L := hf.const_le 49 (by norm_num)
        calc (L * L) * 49 ≤ Pw n L ^ 2 * Pw n L := Nat.mul_le_mul h1' h2
          _ = Pw n L ^ 3 := by ring
      calc ((L * L) * 49) * (u + 2) ≤ Pw n L ^ 3 * Pw n L ^ 2 := Nat.mul_le_mul h1 hu2
        _ = Pw n L ^ 5 := by ring
    exact lt_of_le_of_lt h (hf.hlt 5 (by norm_num))
  have p2 : regVal a2 rT = ((L * L) * 49) * (u + 2) :=
    bin_mul_val a1 rT rT rT2 ((L * L) * 49) (u + 2) p1 p1T2 hT5
  refine ⟨a2, hbody, ?_⟩
  rw [p2]
  ring

theorem qPre4_runs {n L u base : ℕ} (s : State (width n L)) (_hf : QFits n L u)
    (hG : regVal s rG = 6 * u + 25) (hB : regVal s rBase = base) :
    ∃ t, Runs (block qPre4) s t 7 ∧ regVal t rPtr = base ∧
      regVal t rRem = 6 * u + 25 ∧ regVal t rCount = 0 := by
  let a0 := (Instr.mov rPtr rBase).exec s
  let a1 := (Instr.mov rRem rG).exec a0
  let a2 := (Instr.imm rCount 0).exec a1
  have hbody : Runs (block qPre4) s a2 7 := by
    have h := block_runs qPre4 s
    have he : execBlock qPre4 s = a2 := rfl
    rw [he] at h
    rwa [qPre4_length] at h
  have p0 : regVal a0 rPtr = base := by rw [mov_val]; exact hB
  have p1 : regVal a1 rRem = 6 * u + 25 := by rw [mov_val]; exact hG
  have p2 : regVal a2 rCount = 0 := imm_val a1 rCount 0 (by positivity)
  exact ⟨a2, hbody, p0, p1, p2⟩

set_option maxHeartbeats 400000 in
theorem qPre_runs {n L u base : ℕ} (s : State (width n L)) (hf : QFits n L u)
    (hN : regVal s rN = n) (hLr : regVal s rL = L) (hU : regVal s rU = u)
    (hBase : regVal s rBase = base) :
    ∃ t, Runs qPreCode s t 45 ∧ QPreInv t n L u base := by
  obtain ⟨t1, h1, hOne1, hG1⟩ := qPre1_runs s hf hU
  have hU1 : regVal t1 rU = u :=
    (regVal_of_preserves h1 (preserves_of_dests (r := rU) (is := qPre1) (by decide))).trans hU
  have hL1 : regVal t1 rL = L :=
    (regVal_of_preserves h1 (preserves_of_dests (r := rL) (is := qPre1) (by decide))).trans hLr
  obtain ⟨t2, h2, hHalf2⟩ := qPre2_runs t1 hf hU1
  have hU2 : regVal t2 rU = u :=
    (regVal_of_preserves h2 (preserves_of_dests (r := rU) (is := qPre2) (by decide))).trans hU1
  have hL2 : regVal t2 rL = L :=
    (regVal_of_preserves h2 (preserves_of_dests (r := rL) (is := qPre2) (by decide))).trans hL1
  obtain ⟨t3, h3, hT3, hT23⟩ := qPre3a_runs t2 hf hU2 hL2
  obtain ⟨t4, h4, hT4⟩ := qPre3b_runs t3 hf hT3 hT23
  have hG4 : regVal t4 rG = 6 * u + 25 :=
    ((regVal_of_preserves h4 (preserves_of_dests (r := rG) (is := qPre3b) (by decide))).trans
      ((regVal_of_preserves h3 (preserves_of_dests (r := rG) (is := qPre3a) (by decide))).trans
        ((regVal_of_preserves h2 (preserves_of_dests (r := rG) (is := qPre2) (by decide))).trans hG1)))
  have hBase4 : regVal t4 rBase = base :=
    ((regVal_of_preserves h4 (preserves_of_dests (r := rBase) (is := qPre3b) (by decide))).trans
      ((regVal_of_preserves h3 (preserves_of_dests (r := rBase) (is := qPre3a) (by decide))).trans
        ((regVal_of_preserves h2 (preserves_of_dests (r := rBase) (is := qPre2) (by decide))).trans
          ((regVal_of_preserves h1 (preserves_of_dests (r := rBase) (is := qPre1) (by decide))).trans hBase))))
  obtain ⟨t5, h5, hPtr5, hRem5, hCount5⟩ := qPre4_runs t4 hf hG4 hBase4
  have hAll : Runs qPreCode s t5 45 := Runs.seq h1 (Runs.seq h2 (Runs.seq h3 (Runs.seq h4 h5)))
  have hSuf1 : Runs (.seq (block qPre2) (.seq (block qPre3a) (.seq (block qPre3b) (block qPre4))))
      t1 t5 33 := Runs.seq h2 (Runs.seq h3 (Runs.seq h4 h5))
  have hSuf2 : Runs (.seq (block qPre3a) (.seq (block qPre3b) (block qPre4))) t2 t5 23 :=
    Runs.seq h3 (Runs.seq h4 h5)
  have hOne5 : regVal t5 rOne = 1 :=
    (regVal_of_preserves hSuf1 (by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> exact preserves_of_dests (by decide))).trans hOne1
  have hHalf5 : regVal t5 rHalf = 3 * u + 13 :=
    (regVal_of_preserves hSuf2 (by
      refine ⟨?_, ?_, ?_⟩ <;> exact preserves_of_dests (by decide))).trans hHalf2
  have hT5 : regVal t5 rT = 49 * L ^ 2 * (u + 2) :=
    (regVal_of_preserves h5 (preserves_of_dests (r := rT) (is := qPre4) (by decide))).trans hT4
  refine ⟨t5, hAll, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, hOne5, ?_, hHalf5, hT5, hPtr5, hRem5, hCount5⟩
  · exact (regVal_of_preserves hAll (by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact preserves_of_dests (by decide))).trans hN
  · exact (regVal_of_preserves hAll (by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact preserves_of_dests (by decide))).trans hLr
  · exact (regVal_of_preserves hAll (by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact preserves_of_dests (by decide))).trans hU
  · exact (regVal_of_preserves hAll (by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact preserves_of_dests (by decide))).trans hBase
  · exact (regVal_of_preserves hSuf1 (by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> exact preserves_of_dests (by decide))).trans hG1


/-! ## 6. The per-group table loads -/

/-- Load the group cardinality and the four letter sums, advancing the pointer. -/
def qSeg1a : List Instr :=
  [.load rCard rPtr, .bin .add rPtr rPtr rOne,
   .load rS0 rPtr, .bin .add rPtr rPtr rOne,
   .load rS1 rPtr, .bin .add rPtr rPtr rOne,
   .load rS2 rPtr, .bin .add rPtr rPtr rOne,
   .load rS3 rPtr, .bin .add rPtr rPtr rOne]

/-- Load the four group squared letter sums, advancing the pointer. -/
def qSeg1b : List Instr :=
  [.load rQ0 rPtr, .bin .add rPtr rPtr rOne,
   .load rQ1 rPtr, .bin .add rPtr rPtr rOne,
   .load rQ2 rPtr, .bin .add rPtr rPtr rOne,
   .load rQ3 rPtr, .bin .add rPtr rPtr rOne]

theorem qSeg1a_length : qSeg1a.length = 10 := rfl
theorem qSeg1b_length : qSeg1b.length = 8 := rfl

theorem qSeg1a_preserves {r : Reg} (h : r ∉ [rCard, rS0, rS1, rS2, rS3, rPtr]) :
    preserves r (block qSeg1a) := by
  apply preserves_block
  intro i hi
  simp only [qSeg1a, List.mem_cons, List.mem_nil_iff, or_false] at hi
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [preservesInstr] <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

theorem qSeg1b_preserves {r : Reg} (h : r ∉ [rQ0, rQ1, rQ2, rQ3, rPtr]) :
    preserves r (block qSeg1b) := by
  apply preserves_block
  intro i hi
  simp only [qSeg1b, List.mem_cons, List.mem_nil_iff, or_false] at hi
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [preservesInstr] <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

set_option maxHeartbeats 400000 in
theorem qSeg1a_runs {w : ℕ} (s : State w) (p card s0 s1 s2 s3 : ℕ)
    (hPtr : regVal s rPtr = p) (hOne : regVal s rOne = 1)
    (hM0 : s.mem (encode w p) = encode w card)
    (hM1 : s.mem (encode w (p + 1)) = encode w s0)
    (hM2 : s.mem (encode w (p + 2)) = encode w s1)
    (hM3 : s.mem (encode w (p + 3)) = encode w s2)
    (hM4 : s.mem (encode w (p + 4)) = encode w s3)
    (hp : p + 5 < 2 ^ w)
    (hc : card < 2 ^ w) (h0 : s0 < 2 ^ w) (h1 : s1 < 2 ^ w) (h2 : s2 < 2 ^ w)
    (h3 : s3 < 2 ^ w) :
    ∃ t, Runs (block qSeg1a) s t 21 ∧ regVal t rCard = card ∧ regVal t rS0 = s0 ∧
      regVal t rS1 = s1 ∧ regVal t rS2 = s2 ∧ regVal t rS3 = s3 ∧
      regVal t rPtr = p + 5 ∧ AgreeExcept s t [rCard, rS0, rS1, rS2, rS3, rPtr] := by
  let a0 := (Instr.load rCard rPtr).exec s
  let a1 := (Instr.bin .add rPtr rPtr rOne).exec a0
  let a2 := (Instr.load rS0 rPtr).exec a1
  let a3 := (Instr.bin .add rPtr rPtr rOne).exec a2
  let a4 := (Instr.load rS1 rPtr).exec a3
  let a5 := (Instr.bin .add rPtr rPtr rOne).exec a4
  let a6 := (Instr.load rS2 rPtr).exec a5
  let a7 := (Instr.bin .add rPtr rPtr rOne).exec a6
  let a8 := (Instr.load rS3 rPtr).exec a7
  let a9 := (Instr.bin .add rPtr rPtr rOne).exec a8
  have hbody : Runs (block qSeg1a) s a9 21 := by
    have h := block_runs qSeg1a s
    have he : execBlock qSeg1a s = a9 := rfl
    rw [he] at h
    rwa [qSeg1a_length] at h
  have q0 : regVal a0 rCard = card := by rw [load_val s rCard rPtr p card hPtr hM0 hc]
  have q0Ptr : regVal a0 rPtr = p := by simpa [a0, Instr.exec, at_put_other] using hPtr
  have q1 : regVal a1 rPtr = p + 1 := bin_add_val a0 rPtr rPtr rOne p 1
    (by simpa [a0, Instr.exec, at_put_other] using hPtr)
    (by simpa [a0, Instr.exec, at_put_other] using hOne) (by omega)
  have p0 : regVal a2 rS0 = s0 := load_val a1 rS0 rPtr (p + 1) s0 q1 hM1 h0
  have p1 : regVal a3 rPtr = p + 2 := bin_add_val a2 rPtr rPtr rOne (p + 1) 1
    (by simpa [a2, a1, Instr.exec, at_put_other] using q1)
    (regVal_carry qSeg1a s (j := 0) (k := 3) (by decide) hOne (by decide)) (by omega)
  have p2 : regVal a4 rS1 = s1 := load_val a3 rS1 rPtr (p + 2) s1 p1 hM2 h1
  have p3 : regVal a5 rPtr = p + 3 := bin_add_val a4 rPtr rPtr rOne (p + 2) 1
    (by simpa [a4, a3, Instr.exec, at_put_other] using p1)
    (regVal_carry qSeg1a s (j := 0) (k := 5) (by decide) hOne (by decide)) (by omega)
  have p4 : regVal a6 rS2 = s2 := load_val a5 rS2 rPtr (p + 3) s2 p3 hM3 h2
  have p5 : regVal a7 rPtr = p + 4 := bin_add_val a6 rPtr rPtr rOne (p + 3) 1
    (by simpa [a6, a5, Instr.exec, at_put_other] using p3)
    (regVal_carry qSeg1a s (j := 0) (k := 7) (by decide) hOne (by decide)) (by omega)
  have p6 : regVal a8 rS3 = s3 := load_val a7 rS3 rPtr (p + 4) s3 p5 hM4 h3
  have p7 : regVal a9 rPtr = p + 5 := bin_add_val a8 rPtr rPtr rOne (p + 4) 1
    (by simpa [a8, a7, a6, a5, a4, a3, a2, a1, Instr.exec, at_put_other] using p5)
    (regVal_carry qSeg1a s (j := 0) (k := 9) (by decide) hOne (by decide)) (by omega)
  have f : AgreeExcept s a9 [rCard, rS0, rS1, rS2, rS3, rPtr] := fun rr hr =>
    regVal_of_preserves hbody (qSeg1a_preserves hr)
  refine ⟨a9, hbody, ?_, ?_, ?_, ?_, ?_, ?_, f⟩
  · exact regVal_carry' qSeg1a s (j := 0) (k := 10) (by decide) q0 (by decide)
  · exact regVal_carry' qSeg1a s (j := 2) (k := 10) (by decide) p0 (by decide)
  · exact regVal_carry' qSeg1a s (j := 4) (k := 10) (by decide) p2 (by decide)
  · exact regVal_carry' qSeg1a s (j := 6) (k := 10) (by decide) p4 (by decide)
  · exact regVal_carry' qSeg1a s (j := 8) (k := 10) (by decide) p6 (by decide)
  · exact regVal_carry' qSeg1a s (j := 9) (k := 10) (by decide) p7 (by decide)

set_option maxHeartbeats 400000 in
theorem qSeg1b_runs {w : ℕ} (s : State w) (p v0 v1 v2 v3 : ℕ)
    (hPtr : regVal s rPtr = p) (hOne : regVal s rOne = 1)
    (hM0 : s.mem (encode w p) = encode w v0)
    (hM1 : s.mem (encode w (p + 1)) = encode w v1)
    (hM2 : s.mem (encode w (p + 2)) = encode w v2)
    (hM3 : s.mem (encode w (p + 3)) = encode w v3)
    (hp : p + 4 < 2 ^ w)
    (h0 : v0 < 2 ^ w) (h1 : v1 < 2 ^ w) (h2 : v2 < 2 ^ w) (h3 : v3 < 2 ^ w) :
    ∃ t, Runs (block qSeg1b) s t 17 ∧ regVal t rQ0 = v0 ∧ regVal t rQ1 = v1 ∧
      regVal t rQ2 = v2 ∧ regVal t rQ3 = v3 ∧ regVal t rPtr = p + 4 ∧
      AgreeExcept s t [rQ0, rQ1, rQ2, rQ3, rPtr] := by
  let a0 := (Instr.load rQ0 rPtr).exec s
  let a1 := (Instr.bin .add rPtr rPtr rOne).exec a0
  let a2 := (Instr.load rQ1 rPtr).exec a1
  let a3 := (Instr.bin .add rPtr rPtr rOne).exec a2
  let a4 := (Instr.load rQ2 rPtr).exec a3
  let a5 := (Instr.bin .add rPtr rPtr rOne).exec a4
  let a6 := (Instr.load rQ3 rPtr).exec a5
  let a7 := (Instr.bin .add rPtr rPtr rOne).exec a6
  have hbody : Runs (block qSeg1b) s a7 17 := by
    have h := block_runs qSeg1b s
    have he : execBlock qSeg1b s = a7 := rfl
    rw [he] at h
    rwa [qSeg1b_length] at h
  have c0 : regVal a0 rQ0 = v0 := load_val s rQ0 rPtr p v0 hPtr hM0 h0
  have q1 : regVal a1 rPtr = p + 1 := bin_add_val a0 rPtr rPtr rOne p 1
    (by simpa [a0, Instr.exec, at_put_other] using hPtr)
    (by simpa [a0, Instr.exec, at_put_other] using hOne) (by omega)
  have p0 : regVal a2 rQ1 = v1 := load_val a1 rQ1 rPtr (p + 1) v1 q1 hM1 h1
  have p1 : regVal a3 rPtr = p + 2 := bin_add_val a2 rPtr rPtr rOne (p + 1) 1
    (by simpa [a2, a1, Instr.exec, at_put_other] using q1)
    (regVal_carry qSeg1b s (j := 0) (k := 3) (by decide) hOne (by decide)) (by omega)
  have p2 : regVal a4 rQ2 = v2 := load_val a3 rQ2 rPtr (p + 2) v2 p1 hM2 h2
  have p3 : regVal a5 rPtr = p + 3 := bin_add_val a4 rPtr rPtr rOne (p + 2) 1
    (by simpa [a4, a3, Instr.exec, at_put_other] using p1)
    (regVal_carry qSeg1b s (j := 0) (k := 5) (by decide) hOne (by decide)) (by omega)
  have p4 : regVal a6 rQ3 = v3 := load_val a5 rQ3 rPtr (p + 3) v3 p3 hM3 h3
  have p5 : regVal a7 rPtr = p + 4 := bin_add_val a6 rPtr rPtr rOne (p + 3) 1
    (by simpa [a6, a5, Instr.exec, at_put_other] using p3)
    (regVal_carry qSeg1b s (j := 0) (k := 7) (by decide) hOne (by decide)) (by omega)
  have f : AgreeExcept s a7 [rQ0, rQ1, rQ2, rQ3, rPtr] := fun rr hr =>
    regVal_of_preserves hbody (qSeg1b_preserves hr)
  refine ⟨a7, hbody, ?_, ?_, ?_, ?_, p5, f⟩
  · exact regVal_carry' qSeg1b s (j := 0) (k := 8) (by decide) c0 (by decide)
  · exact regVal_carry' qSeg1b s (j := 2) (k := 8) (by decide) p0 (by decide)
  · exact regVal_carry' qSeg1b s (j := 4) (k := 8) (by decide) p2 (by decide)
  · exact regVal_carry' qSeg1b s (j := 6) (k := 8) (by decide) p4 (by decide)

/-! ## 7. The group sum of squares -/

/-- `X = sum_a sum_a^2`. -/
def qSeg2a : List Instr :=
  [.bin .mul rX rS0 rS0,
   .bin .mul rY rS1 rS1, .bin .add rX rX rY,
   .bin .mul rY rS2 rS2, .bin .add rX rX rY,
   .bin .mul rY rS3 rS3, .bin .add rX rX rY]

/-- `X = 300 * X`. -/
def qSeg2b : List Instr := [.imm rT2 300, .bin .mul rX rX rT2]

theorem qSeg2a_length : qSeg2a.length = 7 := rfl
theorem qSeg2b_length : qSeg2b.length = 2 := rfl

theorem qSeg2a_preserves {r : Reg} (h : r ∉ [rX, rY]) : preserves r (block qSeg2a) := by
  apply preserves_block
  intro i hi
  simp only [qSeg2a, List.mem_cons, List.mem_nil_iff, or_false] at hi
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
  obtain ⟨h1, h2⟩ := h
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [preservesInstr] <;> first | exact h1 | exact h2

theorem qSeg2b_preserves {r : Reg} (h : r ∉ [rX, rT2]) : preserves r (block qSeg2b) := by
  apply preserves_block
  intro i hi
  simp only [qSeg2b, List.mem_cons, List.mem_nil_iff, or_false] at hi
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
  obtain ⟨h1, h2⟩ := h
  rcases hi with rfl | rfl <;> simp only [preservesInstr] <;> first | exact h1 | exact h2

set_option maxHeartbeats 800000 in
theorem qSeg2a_runs {n L u : ℕ} (s : State (width n L)) (hf : QFits n L u)
    (s0 s1 s2 s3 : ℕ) (hS0 : regVal s rS0 = s0) (hS1 : regVal s rS1 = s1)
    (hS2 : regVal s rS2 = s2) (hS3 : regVal s rS3 = s3)
    (b0 : s0 ≤ Pw n L) (b1 : s1 ≤ Pw n L) (b2 : s2 ≤ Pw n L) (b3 : s3 ≤ Pw n L) :
    ∃ t, Runs (block qSeg2a) s t 15 ∧
      regVal t rX = ((s0 * s0 + s1 * s1) + s2 * s2) + s3 * s3 ∧
      AgreeExcept s t [rX, rY] := by
  let a0 := (Instr.bin .mul rX rS0 rS0).exec s
  let a1 := (Instr.bin .mul rY rS1 rS1).exec a0
  let a2 := (Instr.bin .add rX rX rY).exec a1
  let a3 := (Instr.bin .mul rY rS2 rS2).exec a2
  let a4 := (Instr.bin .add rX rX rY).exec a3
  let a5 := (Instr.bin .mul rY rS3 rS3).exec a4
  let a6 := (Instr.bin .add rX rX rY).exec a5
  have hbody : Runs (block qSeg2a) s a6 15 := by
    have h := block_runs qSeg2a s
    have he : execBlock qSeg2a s = a6 := rfl
    rw [he] at h
    rwa [qSeg2a_length] at h
  have f0 : s0 * s0 < 2 ^ (width n L) := hf.sqLt b0
  have p0 : regVal a0 rX = s0 * s0 := bin_mul_val s rX rS0 rS0 s0 s0 hS0 hS0 f0
  have f1 : s1 * s1 < 2 ^ (width n L) := hf.sqLt b1
  have p1 : regVal a1 rY = s1 * s1 := bin_mul_val a0 rY rS1 rS1 s1 s1
    (regVal_carry qSeg2a s (j := 0) (k := 1) (by decide) hS1 (by decide))
    (regVal_carry qSeg2a s (j := 0) (k := 1) (by decide) hS1 (by decide)) f1
  have f2 : s0 * s0 + s1 * s1 < 2 ^ (width n L) :=
    lt_of_le_of_lt (hf.sum2Le b0 b1) (hf.hlt 3 (by norm_num))
  have p2 : regVal a2 rX = s0 * s0 + s1 * s1 := bin_add_val a1 rX rX rY _ _
    (regVal_carry' qSeg2a s (j := 0) (k := 2) (by decide) p0 (by decide))
    (regVal_carry' qSeg2a s (j := 1) (k := 2) (by decide) p1 (by decide)) f2
  have f3 : s2 * s2 < 2 ^ (width n L) := hf.sqLt b2
  have p3 : regVal a3 rY = s2 * s2 := bin_mul_val a2 rY rS2 rS2 s2 s2
    (regVal_carry qSeg2a s (j := 0) (k := 3) (by decide) hS2 (by decide))
    (regVal_carry qSeg2a s (j := 0) (k := 3) (by decide) hS2 (by decide)) f3
  have f4 : (s0 * s0 + s1 * s1) + s2 * s2 < 2 ^ (width n L) :=
    lt_of_le_of_lt
      (Nat.add_le_add (hf.sum2Le b0 b1) (hf.sqPw b2) |>.trans (by
        calc Pw n L ^ 3 + Pw n L ^ 2 ≤ Pw n L ^ 3 + Pw n L ^ 3 :=
              Nat.add_le_add_left (Nat.pow_le_pow_right hf.hPpos (by norm_num)) _
          _ ≤ Pw n L ^ 4 := by
            have h : Pw n L ^ 3 * 2 ≤ Pw n L ^ 3 * Pw n L := Nat.mul_le_mul_left _ hf.hP2
            calc Pw n L ^ 3 + Pw n L ^ 3 = Pw n L ^ 3 * 2 := by ring
              _ ≤ Pw n L ^ 3 * Pw n L := h
              _ = Pw n L ^ 4 := by ring)) (hf.hlt 4 (by norm_num))
  have p4 : regVal a4 rX = (s0 * s0 + s1 * s1) + s2 * s2 := bin_add_val a3 rX rX rY _ _
    (regVal_carry' qSeg2a s (j := 2) (k := 4) (by decide) p2 (by decide))
    (regVal_carry' qSeg2a s (j := 3) (k := 4) (by decide) p3 (by decide)) f4
  have f5 : s3 * s3 < 2 ^ (width n L) := hf.sqLt b3
  have p5 : regVal a5 rY = s3 * s3 := bin_mul_val a4 rY rS3 rS3 s3 s3
    (regVal_carry qSeg2a s (j := 0) (k := 5) (by decide) hS3 (by decide))
    (regVal_carry qSeg2a s (j := 0) (k := 5) (by decide) hS3 (by decide)) f5
  have f6 : ((s0 * s0 + s1 * s1) + s2 * s2) + s3 * s3 < 2 ^ (width n L) :=
    lt_of_le_of_lt (hf.sum4Le b0 b1 b2 b3) (hf.hlt 4 (by norm_num))
  have p6 : regVal a6 rX = ((s0 * s0 + s1 * s1) + s2 * s2) + s3 * s3 :=
    bin_add_val a5 rX rX rY _ _
      (regVal_carry' qSeg2a s (j := 4) (k := 6) (by decide) p4 (by decide))
      (regVal_carry' qSeg2a s (j := 5) (k := 6) (by decide) p5 (by decide)) f6
  exact ⟨a6, hbody, p6, fun rr hr => regVal_of_preserves hbody (qSeg2a_preserves hr)⟩

theorem qSeg2b_runs {n L u : ℕ} (s : State (width n L)) (hf : QFits n L u)
    (sx : ℕ) (hX : regVal s rX = sx) (bx : sx ≤ Pw n L ^ 3) :
    ∃ t, Runs (block qSeg2b) s t 5 ∧ regVal t rX = 300 * sx ∧
      regVal t rT2 = 300 := by
  let a0 := (Instr.imm rT2 300).exec s
  let a1 := (Instr.bin .mul rX rX rT2).exec a0
  have hbody : Runs (block qSeg2b) s a1 5 := by
    have h := block_runs qSeg2b s
    have he : execBlock qSeg2b s = a1 := rfl
    rw [he] at h
    rwa [qSeg2b_length] at h
  have p0 : regVal a0 rT2 = 300 := imm_val s rT2 300 (hf.const 300 (by norm_num))
  have p0X : regVal a0 rX = sx := by simpa [a0, Instr.exec, at_put_other] using hX
  have f : 300 * sx < 2 ^ (width n L) := by
    have h1 : 300 ≤ Pw n L := hf.const_le 300 (by norm_num)
    have h : 300 * sx ≤ Pw n L ^ 4 := by
      calc 300 * sx ≤ Pw n L * Pw n L ^ 3 := Nat.mul_le_mul h1 bx
        _ = Pw n L ^ 4 := by ring
    exact lt_of_le_of_lt h (hf.hlt 4 (by norm_num))
  have pm : regVal a1 rX = sx * 300 := bin_mul_val a0 rX rX rT2 sx 300 p0X p0 (by rwa [Nat.mul_comm] at f)
  exact ⟨a1, hbody, by rw [pm, Nat.mul_comm],
    by simpa [a1, Instr.exec, at_put_other] using p0⟩

/-! ## 8. The group `card * sqs` sum -/

/-- `A = sum_a card * sqs_a`. -/
def qSeg3a : List Instr :=
  [.bin .mul rA rCard rQ0,
   .bin .mul rY rCard rQ1, .bin .add rA rA rY,
   .bin .mul rY rCard rQ2, .bin .add rA rA rY,
   .bin .mul rY rCard rQ3, .bin .add rA rA rY]

/-- `A = 300 * A`. -/
def qSeg3b : List Instr := [.imm rT2 300, .bin .mul rA rA rT2]

theorem qSeg3a_length : qSeg3a.length = 7 := rfl
theorem qSeg3b_length : qSeg3b.length = 2 := rfl

theorem QFits.mulCardQ {n L u : ℕ} {c q : ℕ} (_hf : QFits n L u) (hc : c ≤ Pw n L)
    (hq : q ≤ Pw n L ^ 2) : c * q ≤ Pw n L ^ 3 := by
  calc c * q ≤ Pw n L * Pw n L ^ 2 := Nat.mul_le_mul hc hq
    _ = Pw n L ^ 3 := by ring

theorem QFits.add4Le3 {n L u : ℕ} {a b c d : ℕ} (hf : QFits n L u) (ha : a ≤ Pw n L ^ 3)
    (hb : b ≤ Pw n L ^ 3) (hc : c ≤ Pw n L ^ 3) (hd : d ≤ Pw n L ^ 3) :
    ((a + b) + c) + d ≤ Pw n L ^ 4 := by
  have h : ((a + b) + c) + d ≤ ((Pw n L ^ 3 + Pw n L ^ 3) + Pw n L ^ 3) + Pw n L ^ 3 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hc) hd
  have e : ((Pw n L ^ 3 + Pw n L ^ 3) + Pw n L ^ 3) + Pw n L ^ 3 = Pw n L ^ 3 * 4 := by ring
  have h4 : Pw n L ^ 3 * 4 ≤ Pw n L ^ 4 := by
    calc Pw n L ^ 3 * 4 ≤ Pw n L ^ 3 * Pw n L := Nat.mul_le_mul_left _ (hf.const_le 4 (by norm_num))
      _ = Pw n L ^ 4 := by ring
  calc ((a + b) + c) + d ≤ ((Pw n L ^ 3 + Pw n L ^ 3) + Pw n L ^ 3) + Pw n L ^ 3 := h
    _ = Pw n L ^ 3 * 4 := e
    _ ≤ Pw n L ^ 4 := h4

theorem qSeg3a_preserves {r : Reg} (h : r ∉ [rA, rY]) : preserves r (block qSeg3a) := by
  apply preserves_block
  intro i hi
  simp only [qSeg3a, List.mem_cons, List.mem_nil_iff, or_false] at hi
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
  obtain ⟨h1, h2⟩ := h
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [preservesInstr] <;> first | exact h1 | exact h2

theorem qSeg3b_preserves {r : Reg} (h : r ∉ [rA, rT2]) : preserves r (block qSeg3b) := by
  apply preserves_block
  intro i hi
  simp only [qSeg3b, List.mem_cons, List.mem_nil_iff, or_false] at hi
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
  obtain ⟨h1, h2⟩ := h
  rcases hi with rfl | rfl <;> simp only [preservesInstr] <;> first | exact h1 | exact h2

set_option maxHeartbeats 800000 in
theorem qSeg3a_runs {n L u : ℕ} (s : State (width n L)) (hf : QFits n L u)
    (card q0 q1 q2 q3 : ℕ) (hCard : regVal s rCard = card)
    (hQ0 : regVal s rQ0 = q0) (hQ1 : regVal s rQ1 = q1)
    (hQ2 : regVal s rQ2 = q2) (hQ3 : regVal s rQ3 = q3)
    (bc : card ≤ Pw n L) (b0 : q0 ≤ Pw n L ^ 2) (b1 : q1 ≤ Pw n L ^ 2)
    (b2 : q2 ≤ Pw n L ^ 2) (b3 : q3 ≤ Pw n L ^ 2) :
    ∃ t, Runs (block qSeg3a) s t 15 ∧
      regVal t rA = (((card * q0 + card * q1) + card * q2) + card * q3) ∧
      AgreeExcept s t [rA, rY] := by
  let a0 := (Instr.bin .mul rA rCard rQ0).exec s
  let a1 := (Instr.bin .mul rY rCard rQ1).exec a0
  let a2 := (Instr.bin .add rA rA rY).exec a1
  let a3 := (Instr.bin .mul rY rCard rQ2).exec a2
  let a4 := (Instr.bin .add rA rA rY).exec a3
  let a5 := (Instr.bin .mul rY rCard rQ3).exec a4
  let a6 := (Instr.bin .add rA rA rY).exec a5
  have hbody : Runs (block qSeg3a) s a6 15 := by
    have h := block_runs qSeg3a s
    have he : execBlock qSeg3a s = a6 := rfl
    rw [he] at h
    rwa [qSeg3a_length] at h
  have c0 : card * q0 ≤ Pw n L ^ 3 := hf.mulCardQ bc b0
  have f0 : card * q0 < 2 ^ (width n L) := lt_of_le_of_lt c0 (hf.hlt 3 (by norm_num))
  have p0 : regVal a0 rA = card * q0 := bin_mul_val s rA rCard rQ0 card q0 hCard hQ0 f0
  have c1 : card * q1 ≤ Pw n L ^ 3 := hf.mulCardQ bc b1
  have f1 : card * q1 < 2 ^ (width n L) := lt_of_le_of_lt c1 (hf.hlt 3 (by norm_num))
  have p1 : regVal a1 rY = card * q1 := bin_mul_val a0 rY rCard rQ1 card q1
    (regVal_carry qSeg3a s (j := 0) (k := 1) (by decide) hCard (by decide))
    (regVal_carry qSeg3a s (j := 0) (k := 1) (by decide) hQ1 (by decide)) f1
  have f2 : card * q0 + card * q1 < 2 ^ (width n L) := by
    have h : card * q0 + card * q1 ≤ Pw n L ^ 4 :=
      hf.addPow (card * q0) (card * q1) 3 c0 c1
    exact lt_of_le_of_lt h (hf.hlt 4 (by norm_num))
  have p2 : regVal a2 rA = card * q0 + card * q1 := bin_add_val a1 rA rA rY _ _
    (regVal_carry' qSeg3a s (j := 0) (k := 2) (by decide) p0 (by decide))
    (regVal_carry' qSeg3a s (j := 1) (k := 2) (by decide) p1 (by decide)) f2
  have c2 : card * q2 ≤ Pw n L ^ 3 := hf.mulCardQ bc b2
  have f3 : card * q2 < 2 ^ (width n L) := lt_of_le_of_lt c2 (hf.hlt 3 (by norm_num))
  have p3 : regVal a3 rY = card * q2 := bin_mul_val a2 rY rCard rQ2 card q2
    (regVal_carry qSeg3a s (j := 0) (k := 3) (by decide) hCard (by decide))
    (regVal_carry qSeg3a s (j := 0) (k := 3) (by decide) hQ2 (by decide)) f3
  have f4 : (card * q0 + card * q1) + card * q2 < 2 ^ (width n L) := by
    have z3 : (0 : ℕ) ≤ Pw n L ^ 3 := by positivity
    have h := hf.add4Le3 c0 c1 c2 z3
    exact lt_of_le_of_lt (by simpa using h) (hf.hlt 4 (by norm_num))
  have p4 : regVal a4 rA = (card * q0 + card * q1) + card * q2 :=
    bin_add_val a3 rA rA rY _ _
      (regVal_carry' qSeg3a s (j := 2) (k := 4) (by decide) p2 (by decide))
      (regVal_carry' qSeg3a s (j := 3) (k := 4) (by decide) p3 (by decide)) f4
  have c3 : card * q3 ≤ Pw n L ^ 3 := hf.mulCardQ bc b3
  have f5 : card * q3 < 2 ^ (width n L) := lt_of_le_of_lt c3 (hf.hlt 3 (by norm_num))
  have p5 : regVal a5 rY = card * q3 := bin_mul_val a4 rY rCard rQ3 card q3
    (regVal_carry qSeg3a s (j := 0) (k := 5) (by decide) hCard (by decide))
    (regVal_carry qSeg3a s (j := 0) (k := 5) (by decide) hQ3 (by decide)) f5
  have f6 : ((card * q0 + card * q1) + card * q2) + card * q3 < 2 ^ (width n L) :=
    lt_of_le_of_lt (hf.add4Le3 c0 c1 c2 c3) (hf.hlt 4 (by norm_num))
  have p6 : regVal a6 rA = ((card * q0 + card * q1) + card * q2) + card * q3 :=
    bin_add_val a5 rA rA rY _ _
      (regVal_carry' qSeg3a s (j := 4) (k := 6) (by decide) p4 (by decide))
      (regVal_carry' qSeg3a s (j := 5) (k := 6) (by decide) p5 (by decide)) f6
  exact ⟨a6, hbody, p6, fun rr hr => regVal_of_preserves hbody (qSeg3a_preserves hr)⟩

theorem qSeg3b_runs {n L u : ℕ} (s : State (width n L)) (hf : QFits n L u)
    (sa : ℕ) (hA : regVal s rA = sa) (ba : sa ≤ Pw n L ^ 4) :
    ∃ t, Runs (block qSeg3b) s t 5 ∧ regVal t rA = 300 * sa ∧
      regVal t rT2 = 300 := by
  let a0 := (Instr.imm rT2 300).exec s
  let a1 := (Instr.bin .mul rA rA rT2).exec a0
  have hbody : Runs (block qSeg3b) s a1 5 := by
    have h := block_runs qSeg3b s
    have he : execBlock qSeg3b s = a1 := rfl
    rw [he] at h
    rwa [qSeg3b_length] at h
  have p0 : regVal a0 rT2 = 300 := imm_val s rT2 300 (hf.const 300 (by norm_num))
  have p0A : regVal a0 rA = sa := by simpa [a0, Instr.exec, at_put_other] using hA
  have f : sa * 300 < 2 ^ (width n L) := by
    have h1 : 300 ≤ Pw n L := hf.const_le 300 (by norm_num)
    have h : sa * 300 ≤ Pw n L ^ 5 := by
      calc sa * 300 ≤ Pw n L ^ 4 * Pw n L := Nat.mul_le_mul ba h1
        _ = Pw n L ^ 5 := by ring
    exact lt_of_le_of_lt h (hf.hlt 5 (by norm_num))
  have pm : regVal a1 rA = sa * 300 := bin_mul_val a0 rA rA rT2 sa 300 p0A p0 f
  exact ⟨a1, hbody, by rw [pm, Nat.mul_comm],
    by simpa [a1, Instr.exec, at_put_other] using p0⟩

/-! ## 9. Denominator, difference and scaled numerator -/

/-- `c2 = card^2`, `B = 29 L card^2 + X`, `D = A - B`, `lhs = D^2 n`. -/
def qSeg4 : List Instr :=
  [.bin .mul rC2 rCard rCard,
   .bin .mul rB rC2 rL,
   .imm rT2 29, .bin .mul rB rB rT2,
   .bin .add rB rB rX,
   .bin .sub rD rA rB,
   .bin .mul rD rD rD,
   .bin .mul rLHS rD rN]

theorem qSeg4_length : qSeg4.length = 8 := rfl

theorem QFits.sum4Le3 {n L u : ℕ} {a b c d : ℕ} (hf : QFits n L u) (ha : a ≤ Pw n L)
    (hb : b ≤ Pw n L) (hc : c ≤ Pw n L) (hd : d ≤ Pw n L) :
    ((a * a + b * b) + c * c) + d * d ≤ Pw n L ^ 3 := by
  have h3 : ((a * a + b * b) + c * c) + d * d ≤
      ((Pw n L ^ 2 + Pw n L ^ 2) + Pw n L ^ 2) + Pw n L ^ 2 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hf.sqPw ha) (hf.sqPw hb)) (hf.sqPw hc))
      (hf.sqPw hd)
  have e : ((Pw n L ^ 2 + Pw n L ^ 2) + Pw n L ^ 2) + Pw n L ^ 2 = Pw n L ^ 2 * 4 := by ring
  have h4 : Pw n L ^ 2 * 4 ≤ Pw n L ^ 3 := by
    calc Pw n L ^ 2 * 4 ≤ Pw n L ^ 2 * Pw n L := Nat.mul_le_mul_left _ (hf.const_le 4 (by norm_num))
      _ = Pw n L ^ 3 := by ring
  calc ((a * a + b * b) + c * c) + d * d
      ≤ ((Pw n L ^ 2 + Pw n L ^ 2) + Pw n L ^ 2) + Pw n L ^ 2 := h3
    _ = Pw n L ^ 2 * 4 := e
    _ ≤ Pw n L ^ 3 := h4

theorem qSeg4_preserves {r : Reg} (h : r ∉ [rC2, rB, rT2, rD, rLHS]) :
    preserves r (block qSeg4) := by
  apply preserves_block
  intro i hi
  simp only [qSeg4, List.mem_cons, List.mem_nil_iff, or_false] at hi
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [preservesInstr] <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
theorem qSeg4_runs {n L u : ℕ} (s : State (width n L)) (hf : QFits n L u)
    (card Lv x a nv : ℕ) (hCard : regVal s rCard = card) (hL : regVal s rL = Lv)
    (hX : regVal s rX = x) (hA : regVal s rA = a) (hN : regVal s rN = nv)
    (bc : card ≤ Pw n L) (bL : Lv ≤ Pw n L) (bx : x ≤ Pw n L ^ 4)
    (ba : a ≤ Pw n L ^ 4) (bn : nv ≤ Pw n L) :
    ∃ t, Runs (block qSeg4) s t 17 ∧
      regVal t rC2 = card * card ∧
      regVal t rB = ((card * card) * Lv) * 29 + x ∧
      regVal t rD = (a - (((card * card) * Lv) * 29 + x)) *
        (a - (((card * card) * Lv) * 29 + x)) ∧
      regVal t rLHS = (a - (((card * card) * Lv) * 29 + x)) *
        (a - (((card * card) * Lv) * 29 + x)) * nv ∧
      AgreeExcept s t [rC2, rB, rT2, rD, rLHS] := by
  let a0 := (Instr.bin .mul rC2 rCard rCard).exec s
  let a1 := (Instr.bin .mul rB rC2 rL).exec a0
  let a2 := (Instr.imm rT2 29).exec a1
  let a3 := (Instr.bin .mul rB rB rT2).exec a2
  let a4 := (Instr.bin .add rB rB rX).exec a3
  let a5 := (Instr.bin .sub rD rA rB).exec a4
  let a6 := (Instr.bin .mul rD rD rD).exec a5
  let a7 := (Instr.bin .mul rLHS rD rN).exec a6
  have hbody : Runs (block qSeg4) s a7 17 := by
    have h := block_runs qSeg4 s
    have he : execBlock qSeg4 s = a7 := rfl
    rw [he] at h
    rwa [qSeg4_length] at h
  have p0 : regVal a0 rC2 = card * card :=
    bin_mul_val s rC2 rCard rCard card card hCard hCard (hf.sqLt bc)
  have f1 : (card * card) * Lv < 2 ^ (width n L) := by
    have h : (card * card) * Lv ≤ Pw n L ^ 3 :=
      calc (card * card) * Lv ≤ Pw n L ^ 2 * Pw n L :=
            Nat.mul_le_mul (hf.sqPw bc) bL
        _ = Pw n L ^ 3 := by ring
    exact lt_of_le_of_lt h (hf.hlt 3 (by norm_num))
  have p1 : regVal a1 rB = (card * card) * Lv := bin_mul_val a0 rB rC2 rL (card * card) Lv
    (by simpa [a0, Instr.exec, at_put_other] using p0)
    (regVal_carry qSeg4 s (j := 0) (k := 1) (by decide) hL (by decide)) f1
  have p2 : regVal a2 rT2 = 29 := imm_val a1 rT2 29 (hf.const 29 (by norm_num))
  have f3 : ((card * card) * Lv) * 29 < 2 ^ (width n L) := by
    have h : ((card * card) * Lv) * 29 ≤ Pw n L ^ 4 :=
      calc ((card * card) * Lv) * 29 ≤ Pw n L ^ 3 * Pw n L :=
            Nat.mul_le_mul (by
              calc (card * card) * Lv ≤ Pw n L ^ 2 * Pw n L := Nat.mul_le_mul (hf.sqPw bc) bL
                _ = Pw n L ^ 3 := by ring) (hf.const_le 29 (by norm_num))
        _ = Pw n L ^ 4 := by ring
    exact lt_of_le_of_lt h (hf.hlt 4 (by norm_num))
  have p3 : regVal a3 rB = ((card * card) * Lv) * 29 :=
    bin_mul_val a2 rB rB rT2 ((card * card) * Lv) 29
      (by simpa [a2, a1, a0, Instr.exec, at_put_other] using p1) p2 f3
  have f4 : ((card * card) * Lv) * 29 + x < 2 ^ (width n L) := by
    have h : ((card * card) * Lv) * 29 + x ≤ Pw n L ^ 5 := by
      have h1 : ((card * card) * Lv) * 29 ≤ Pw n L ^ 4 := by
        calc ((card * card) * Lv) * 29 ≤ Pw n L ^ 3 * Pw n L :=
              Nat.mul_le_mul (by
                calc (card * card) * Lv ≤ Pw n L ^ 2 * Pw n L := Nat.mul_le_mul (hf.sqPw bc) bL
                  _ = Pw n L ^ 3 := by ring) (hf.const_le 29 (by norm_num))
          _ = Pw n L ^ 4 := by ring
      calc ((card * card) * Lv) * 29 + x ≤ Pw n L ^ 4 + Pw n L ^ 4 := Nat.add_le_add h1 bx
        _ = Pw n L ^ 4 * 2 := by ring
        _ ≤ Pw n L ^ 4 * Pw n L := Nat.mul_le_mul_left _ hf.hP2
        _ = Pw n L ^ 5 := by ring
    exact lt_of_le_of_lt h (hf.hlt 5 (by norm_num))
  have p4 : regVal a4 rB = ((card * card) * Lv) * 29 + x :=
    bin_add_val a3 rB rB rX _ _ (by simpa [a3, a2, a1, a0, Instr.exec, at_put_other] using p3)
      (by simpa [a3, a2, a1, a0, Instr.exec, at_put_other] using hX) f4
  have p5 : regVal a5 rD = a - (((card * card) * Lv) * 29 + x) :=
    bin_sub_val a4 rD rA rB a _ (by simpa [a4, a3, a2, a1, a0, Instr.exec, at_put_other] using hA)
      (by simpa [a4, a3, a2, a1, a0, Instr.exec, at_put_other] using p4)
  have hd4 : regVal a5 rD ≤ Pw n L ^ 4 := by
    rw [p5]
    exact (Nat.sub_le a _).trans (by simpa using ba)
  have f6 : regVal a5 rD * regVal a5 rD < 2 ^ (width n L) := by
    have h : regVal a5 rD * regVal a5 rD ≤ Pw n L ^ 8 := by
      calc regVal a5 rD * regVal a5 rD ≤ Pw n L ^ 4 * Pw n L ^ 4 := Nat.mul_le_mul hd4 hd4
        _ = Pw n L ^ 8 := by ring
    exact lt_of_le_of_lt h (hf.hlt 8 (by norm_num))
  have p6 : regVal a6 rD = regVal a5 rD * regVal a5 rD := bin_mul_val a5 rD rD rD _ _ rfl rfl f6
  have f7 : regVal a6 rD * nv < 2 ^ (width n L) := by
    have hd : regVal a6 rD ≤ Pw n L ^ 8 := by
      rw [p6]
      calc regVal a5 rD * regVal a5 rD ≤ Pw n L ^ 4 * Pw n L ^ 4 :=
            Nat.mul_le_mul hd4 hd4
        _ = Pw n L ^ 8 := by ring
    have h : regVal a6 rD * nv ≤ Pw n L ^ 9 := by
      calc regVal a6 rD * nv ≤ Pw n L ^ 8 * Pw n L := Nat.mul_le_mul hd bn
        _ = Pw n L ^ 9 := by ring
    exact lt_of_le_of_lt h (hf.hlt 9 (by norm_num))
  have p7 : regVal a7 rLHS = regVal a6 rD * nv :=
    bin_mul_val a6 rLHS rD rN _ nv rfl
      (regVal_carry qSeg4 s (j := 0) (k := 7) (by decide) hN (by decide)) f7
  have hD8 : regVal a7 rD = regVal a5 rD * regVal a5 rD := by
    simpa [a7, a6, Instr.exec, at_put_other] using p6
  have hD6 : regVal a6 rD = (a - (((card * card) * Lv) * 29 + x)) *
      (a - (((card * card) * Lv) * 29 + x)) := by
    rw [p6, p5]
  refine ⟨a7, hbody, ?_, ?_, ?_, ?_, fun rr hr => regVal_of_preserves hbody (qSeg4_preserves hr)⟩
  · simpa [a7, a6, a5, a4, a3, a2, a1, Instr.exec, at_put_other] using p0
  · simpa [a7, a6, a5, a4, Instr.exec, at_put_other] using p4
  · rw [hD8, p5]
  · rw [← hD6]
    exact p7

/-! ## 10. The exact comparison and the count -/

/-- `c4 = c2^2`, `den = c4*90000`, `rhs = den*T`, the comparison bit and its
accumulation into the count, then one group fewer. -/
def qSeg5 : List Instr :=
  [.bin .mul rC4 rC2 rC2,
   .imm rT2 90000, .bin .mul rDen rC4 rT2,
   .bin .mul rRHS rDen rT,
   .bin .lt rT2 rRHS rLHS,
   .bin .sub rT2 rOne rT2,
   .bin .add rCount rCount rT2,
   .bin .sub rRem rRem rOne]

theorem qSeg5_length : qSeg5.length = 8 := rfl

theorem qSeg5_preserves {r : Reg} (h : r ∉ [rC4, rT2, rDen, rRHS, rCount, rRem]) :
    preserves r (block qSeg5) := by
  apply preserves_block
  intro i hi
  simp only [qSeg5, List.mem_cons, List.mem_nil_iff, or_false] at hi
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [preservesInstr] <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

set_option maxHeartbeats 800000 in
theorem qSeg5_runs {n L u : ℕ} (s : State (width n L)) (hf : QFits n L u)
    (c2 Tv lhs count rem : ℕ)
    (hC2 : regVal s rC2 = c2) (hT : regVal s rT = Tv) (hLHS : regVal s rLHS = lhs)
    (hOne : regVal s rOne = 1) (hCount : regVal s rCount = count) (hRem : regVal s rRem = rem)
    (hc2 : c2 ≤ Pw n L ^ 2) (hT4 : Tv ≤ Pw n L ^ 4) (_hlhs : lhs ≤ Pw n L ^ 9)
    (hcount : count ≤ Pw n L ^ 2) (_hrem : rem ≤ Pw n L ^ 2) :
    ∃ t, Runs (block qSeg5) s t 17 ∧
      regVal t rC4 = c2 * c2 ∧
      regVal t rDen = (c2 * c2) * 90000 ∧
      regVal t rRHS = ((c2 * c2) * 90000) * Tv ∧
      regVal t rT2 = 1 - (if ((c2 * c2) * 90000) * Tv < lhs then 1 else 0) ∧
      regVal t rCount = count + (1 - (if ((c2 * c2) * 90000) * Tv < lhs then 1 else 0)) ∧
      regVal t rRem = rem - 1 := by
  let a0 := (Instr.bin .mul rC4 rC2 rC2).exec s
  let a1 := (Instr.imm rT2 90000).exec a0
  let a2 := (Instr.bin .mul rDen rC4 rT2).exec a1
  let a3 := (Instr.bin .mul rRHS rDen rT).exec a2
  let a4 := (Instr.bin .lt rT2 rRHS rLHS).exec a3
  let a5 := (Instr.bin .sub rT2 rOne rT2).exec a4
  let a6 := (Instr.bin .add rCount rCount rT2).exec a5
  let a7 := (Instr.bin .sub rRem rRem rOne).exec a6
  have hbody : Runs (block qSeg5) s a7 17 := by
    have h := block_runs qSeg5 s
    have he : execBlock qSeg5 s = a7 := rfl
    rw [he] at h
    rwa [qSeg5_length] at h
  have f0 : c2 * c2 < 2 ^ (width n L) :=
    lt_of_le_of_lt (mulPle hc2 hc2) (hf.hlt 4 (by norm_num))
  have p0 : regVal a0 rC4 = c2 * c2 := bin_mul_val s rC4 rC2 rC2 c2 c2 hC2 hC2 f0
  have p1 : regVal a1 rT2 = 90000 := imm_val a0 rT2 90000 (hf.const 90000 (by norm_num))
  have p1C4 : regVal a1 rC4 = c2 * c2 := by simpa [a1, Instr.exec, at_put_other] using p0
  have f2 : (c2 * c2) * 90000 < 2 ^ (width n L) := by
    have h : (c2 * c2) * 90000 ≤ Pw n L ^ 5 := by
      calc (c2 * c2) * 90000 ≤ Pw n L ^ 4 * Pw n L :=
            Nat.mul_le_mul (mulPle hc2 hc2) (hf.const_le 90000 (by norm_num))
        _ = Pw n L ^ 5 := by ring
    exact lt_of_le_of_lt h (hf.hlt 5 (by norm_num))
  have p2 : regVal a2 rDen = (c2 * c2) * 90000 :=
    bin_mul_val a1 rDen rC4 rT2 (c2 * c2) 90000 p1C4 p1 f2
  have f3 : ((c2 * c2) * 90000) * Tv < 2 ^ (width n L) := by
    have h : ((c2 * c2) * 90000) * Tv ≤ Pw n L ^ 9 := by
      calc ((c2 * c2) * 90000) * Tv ≤ Pw n L ^ 5 * Pw n L ^ 4 :=
            Nat.mul_le_mul (by
              calc (c2 * c2) * 90000 ≤ Pw n L ^ 4 * Pw n L :=
                    Nat.mul_le_mul (mulPle hc2 hc2) (hf.const_le 90000 (by norm_num))
                _ = Pw n L ^ 5 := by ring) hT4
        _ = Pw n L ^ 9 := by ring
    exact lt_of_le_of_lt h (hf.hlt 9 (by norm_num))
  have p3 : regVal a3 rRHS = ((c2 * c2) * 90000) * Tv :=
    bin_mul_val a2 rRHS rDen rT _ _ 
      (by simpa [a2, a1, a0, Instr.exec, at_put_other] using p2)
      (by simpa [a2, a1, a0, Instr.exec, at_put_other] using hT) f3
  have p4 : regVal a4 rT2 = (if ((c2 * c2) * 90000) * Tv < lhs then 1 else 0) :=
    bin_lt_val a3 rT2 rRHS rLHS _ _
      (by simpa [a3, a2, a1, a0, Instr.exec, at_put_other] using p3)
      (by simpa [a3, a2, a1, a0, Instr.exec, at_put_other] using hLHS) hf.hw1
  have p4One : regVal a4 rOne = 1 :=
    regVal_carry qSeg5 s (j := 0) (k := 4) (by decide) hOne (by decide)
  have p5 : regVal a5 rT2 = 1 - (if ((c2 * c2) * 90000) * Tv < lhs then 1 else 0) :=
    bin_sub_val a4 rT2 rOne rT2 1 (if ((c2 * c2) * 90000) * Tv < lhs then 1 else 0) p4One p4
  have f6 : count + (1 - (if ((c2 * c2) * 90000) * Tv < lhs then 1 else 0)) < 2 ^ (width n L) := by
    have h : count + (1 - (if ((c2 * c2) * 90000) * Tv < lhs then 1 else 0)) ≤ Pw n L ^ 3 := by
      have h1 : count ≤ Pw n L ^ 2 := hcount
      have h2 : 1 - (if ((c2 * c2) * 90000) * Tv < lhs then 1 else 0) ≤ 1 := by omega
      have h3 : Pw n L ^ 2 + 1 ≤ Pw n L ^ 3 := by
        calc Pw n L ^ 2 + 1 ≤ Pw n L ^ 2 + Pw n L := Nat.add_le_add_left hf.hPone _
          _ ≤ Pw n L ^ 2 + Pw n L ^ 2 :=
              Nat.add_le_add_left (by
                have h1 : Pw n L ^ 1 ≤ Pw n L ^ 2 := Nat.pow_le_pow_right hf.hPpos (by norm_num)
                rwa [pow_one] at h1) _
          _ = Pw n L ^ 2 * 2 := by ring
          _ ≤ Pw n L ^ 2 * Pw n L := Nat.mul_le_mul_left _ hf.hP2
          _ = Pw n L ^ 3 := by ring
      calc count + (1 - (if ((c2 * c2) * 90000) * Tv < lhs then 1 else 0)) ≤ Pw n L ^ 2 + 1 :=
            Nat.add_le_add h1 h2
        _ ≤ Pw n L ^ 3 := h3
    exact lt_of_le_of_lt h (hf.hlt 3 (by norm_num))
  have p6 : regVal a6 rCount = count + (1 - (if ((c2 * c2) * 90000) * Tv < lhs then 1 else 0)) :=
    bin_add_val a5 rCount rCount rT2 count _ 
      (regVal_carry qSeg5 s (j := 0) (k := 5) (by decide) hCount (by decide)) p5 f6
  have p7 : regVal a7 rRem = rem - 1 :=
    bin_sub_val a6 rRem rRem rOne rem 1
      (regVal_carry qSeg5 s (j := 0) (k := 6) (by decide) hRem (by decide))
      (regVal_carry qSeg5 s (j := 0) (k := 6) (by decide) hOne (by decide))
  refine ⟨a7, hbody, ?_, ?_, ?_, ?_, p6, p7⟩
  · exact (regVal_carry qSeg5 s (j := 1) (k := 2) (by decide) p0 (by decide))
  · exact (regVal_carry' qSeg5 s (j := 2) (k := 8) (by decide) p2 (by decide))
  · exact (regVal_carry' qSeg5 s (j := 3) (k := 8) (by decide) p3 (by decide))
  · exact (regVal_carry' qSeg5 s (j := 5) (k := 8) (by decide) p5 (by decide))


/-! ## 11. The flat programs are the segment concatenations -/

theorem qPre_eq_segments : qPre = qPre1 ++ qPre2 ++ qPre3a ++ qPre3b ++ qPre4 := rfl

theorem qBody_eq_segments :
    qBody = qSeg1a ++ qSeg1b ++ qSeg2a ++ qSeg2b ++ qSeg3a ++ qSeg3b ++ qSeg4 ++ qSeg5 := rfl

end AssemblyP1.Noisy5BLGuardRAM5
