import AssemblyP1.Noisy5BLGuardRAM3

/-!
# Operational word-RAM refinement of the guard's gate test
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`psiOK` starts with the gate `gate L u n = (10^7 * L * (u + ceilLog2 L + 3) <= n)`.
This module refines that stage:

* pure arithmetic: `gate_iff_fails` rewrites the gate, without any overflow,
  as four failures of comparisons between `n / 10^7 / L`, `3`, `u` and
  `Nat.clog 2 L`;
* the fixed `CleanRAMMachine.Code` `gateCode` computes exactly those four
  comparisons; `Nat.clog 2 L` is obtained by the ceil-halving loop
  `x := (x+1)/2`, using `Nat.clog_of_two_le`;
* `gateCode_runs` derives a `Runs` with output bit `gate L u n` and cost
  `10 * Nat.clog 2 L + 49 <= 10 * (n * L) + 49`, i.e. `O(log L) <= O(nL)`.

This is an operational refinement of one named stage only, not of the
whole guard; E43 stays OPEN.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM4

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM2
open AssemblyP1.CleanScoreWidth

/-! ## 1. Registers -/

/-- Input: number of reads `n`. -/
def rN : Reg := 0
/-- Input: read length `L`. -/
def rL : Reg := 1
/-- Input: confidence exponent `u`. -/
def rU : Reg := 2
/-- Output: the gate decision bit. -/
def rOK : Reg := 3
/-- Constant one. -/
def rOne : Reg := 4
/-- Constant zero. -/
def rZero : Reg := 5
/-- Constant two. -/
def rTwo : Reg := 6
/-- Constant three. -/
def rThree : Reg := 7
/-- Constant `10^7`. -/
def rTenM : Reg := 8
/-- `n / 10^7`. -/
def rQ : Reg := 9
/-- `n / 10^7 / L`. -/
def rD : Reg := 10
/-- `n / 10^7 / L - 3`. -/
def rE : Reg := 11
/-- `n / 10^7 / L - 3 - u`. -/
def rF : Reg := 12
/-- Ceil-halving loop variable, initially `L`. -/
def rX : Reg := 13
/-- Ceil-halving iteration count, i.e. `Nat.clog 2 L` at exit. -/
def rC : Reg := 14
/-- Loop control: `1 < x`. -/
def rCond : Reg := 15
/-- Scratch for `x + 1`. -/
def rT : Reg := 16
/-- Failure bit `n / 10^7 < L`. -/
def rB1 : Reg := 17
/-- Failure bit `n / 10^7 / L < 3`. -/
def rB2 : Reg := 18
/-- Failure bit `n / 10^7 / L - 3 < u`. -/
def rB3 : Reg := 19
/-- Failure bit `n / 10^7 / L - 3 - u < Nat.clog 2 L`. -/
def rB4 : Reg := 20
/-- Sum of the four failure bits. -/
def rS : Reg := 21
/-- `1` when some failure bit is nonzero. -/
def rBad : Reg := 22

attribute [local simp] rN rL rU rOK rOne rZero rTwo rThree rTenM rQ rD rE rF rX rC rCond
  rT rB1 rB2 rB3 rB4 rS rBad

/-! ## 2. The fixed program -/

/-- Setup: constants, the bounded division chain and the loop entry test. -/
def gateSetup : List Instr :=
  [.imm rTenM 10000000, .imm rThree 3, .imm rTwo 2, .imm rOne 1,
   .imm rZero 0, .imm rOK 0,
   .bin .div rQ rN rTenM,
   .bin .lt rB1 rQ rL,
   .bin .div rD rQ rL,
   .bin .lt rB2 rD rThree,
   .bin .sub rE rD rThree,
   .bin .lt rB3 rE rU,
   .bin .sub rF rE rU,
   .mov rX rL,
   .imm rC 0,
   .bin .lt rCond rOne rX]

/-- One ceil-halving step: `x := (x+1)/2`, `c := c+1`, `cond := 1 < x`. -/
def clogBody : List Instr :=
  [.bin .add rT rX rOne,
   .bin .div rX rT rTwo,
   .bin .add rC rC rOne,
   .bin .lt rCond rOne rX]

/-- The ceil-halving loop, counting `Nat.clog 2 L` iterations. -/
def clogLoop : Code := .loop rCond (block clogBody)

/-- Final decision: `bad = (0 < b1+b2+b3+b4)`, `ok = 1 - bad`. -/
def gateFinish : List Instr :=
  [.bin .lt rB4 rF rC,
   .bin .add rS rB1 rB2,
   .bin .add rS rS rB3,
   .bin .add rS rS rB4,
   .bin .lt rBad rZero rS,
   .bin .sub rOK rOne rBad]

/-- The fixed gate program. -/
def gateCode : Code := .seq (block gateSetup) (.seq clogLoop (block gateFinish))

theorem gateSetup_length : gateSetup.length = 16 := rfl
theorem clogBody_length : clogBody.length = 4 := rfl
theorem gateFinish_length : gateFinish.length = 6 := rfl

/-! ## 3. The arithmetic decision -/

/-- The truncated subtraction comparison of the `(Q)`-style threshold:
`u + c + 3 <= d` is exactly the conjunction of the three negated truncated
comparisons the program performs. -/
theorem s_le_iff (u c d : ℕ) :
    u + c + 3 ≤ d ↔ ¬ d < 3 ∧ ¬ d - 3 < u ∧ ¬ d - 3 - u < c := by
  omega

/-- The gate as the four comparisons of the fixed program, with no overflow:
all divisions are exact `Nat` divisions and all subtractions saturate. -/
theorem gate_iff_fails (L u n : ℕ) (hL : 1 ≤ L) :
    AssemblyP1.Noisy5BLGuardPsi.gate L u n = true ↔
      ¬ (n / 10 ^ 7 < L) ∧ ¬ (n / 10 ^ 7 / L < 3) ∧
      ¬ (n / 10 ^ 7 / L - 3 < u) ∧
      ¬ (n / 10 ^ 7 / L - 3 - u < Nat.clog 2 L) := by
  rw [AssemblyP1.Noisy5BLGuardPsi.gate_eq_true_iff]
  show 10 ^ 7 * L * (u + AssemblyP1.Noisy5BLGuardPsi.ceilLog2 L + 3) ≤ n ↔ _
  rw [AssemblyP1.Noisy5BLGuardPsi.ceilLog2]
  set q := n / 10 ^ 7 with hq
  set d := q / L with hd
  have h10 : 0 < 10 ^ 7 := by norm_num
  have h1 : 10 ^ 7 * L * (u + Nat.clog 2 L + 3) ≤ n ↔
      L * (u + Nat.clog 2 L + 3) ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le h10]
    rw [show L * (u + Nat.clog 2 L + 3) * 10 ^ 7 =
      10 ^ 7 * L * (u + Nat.clog 2 L + 3) by ring]
  rw [h1]
  have h2 : L * (u + Nat.clog 2 L + 3) ≤ q ↔
      L ≤ q ∧ u + Nat.clog 2 L + 3 ≤ d := by
    rw [hd]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · calc L = L * 1 := by ring
          _ ≤ L * (u + Nat.clog 2 L + 3) := Nat.mul_le_mul_left L (by omega)
          _ ≤ q := h
      · rw [Nat.le_div_iff_mul_le (by omega : 0 < L)]
        rwa [Nat.mul_comm]
    · rintro ⟨hLq, hs⟩
      calc L * (u + Nat.clog 2 L + 3) = (u + Nat.clog 2 L + 3) * L := by ring
        _ ≤ d * L := Nat.mul_le_mul_right L hs
        _ ≤ q := Nat.div_mul_le_self q L
  rw [h2, s_le_iff]
  constructor
  · rintro ⟨hLq, a, b, c⟩
    exact ⟨by omega, a, b, c⟩
  · rintro ⟨h1, a, b, c⟩
    exact ⟨by omega, a, b, c⟩

/-- A `0/1` indicator is zero exactly when its proposition fails. -/
theorem ite_one_eq_zero (P : Prop) [Decidable P] :
    (if P then 1 else 0) = 0 ↔ ¬ P := by
  by_cases h : P <;> simp [h]

/-! ## 4. Straight-line stepping helpers -/

/-- The state after the first `k+1` instructions of a block. -/
theorem execBlock_succ {w : ℕ} (is : List Instr) (s : State w) (k : ℕ)
    (hk : k < is.length) :
    execBlock (is.take (k + 1)) s =
      (is.get ⟨k, hk⟩).exec (execBlock (is.take k) s) := by
  show execBlock (is.take (k + 1)) s = _
  rw [List.take_add_one]
  simp only [execBlock, List.foldl_append]
  rw [List.getElem?_eq_getElem hk, List.get_eq_getElem]
  rfl

/-- A register value carries across a span of instructions none of which
writes the register. -/
theorem regVal_carry {w : ℕ} (is : List Instr) (s : State w) {r : Reg} {j k x : ℕ}
    (hjk : j ≤ k) (h : regVal (execBlock (is.take j) s) r = x)
    (hpres : ((is.take k).drop j).all (fun i => decide (preservesInstr r i)) = true) :
    regVal (execBlock (is.take k) s) r = x := by
  rw [← execBlock_take_drop (is.take k) j s, List.take_take, min_eq_left hjk]
  rw [regVal_execBlock_of_preserves _ _ _ (preserves_of_all hpres)]
  exact h

/-- A `Runs` preserves the value of every register its code does not write. -/
theorem runs_frame_val {w : ℕ} {c : Code} {s t : State w} {k : ℕ} (h : Runs c s t k)
    {r : Reg} (hp : preserves r c) : regVal t r = regVal s r :=
  congrArg Fin.val (run_frame h hp)

/-- The ceil-halving loop only writes `rT`, `rX`, `rC` and `rCond`. -/
theorem clogLoop_preserves (r : Reg)
    (h : r ≠ rT ∧ r ≠ rX ∧ r ≠ rC ∧ r ≠ rCond) : preserves r clogLoop := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1' : r ≠ 16 := h1
  have h2' : r ≠ 13 := h2
  have h3' : r ≠ 14 := h3
  have h4' : r ≠ 15 := h4
  simp [clogLoop, block, clogBody, preserves, preservesInstr, h1', h2', h3', h4']

/-- Word division is exact in the bounded-word semantics. -/
theorem bin_div_val {w : ℕ} (s : State w) (d a b : Reg) (x y : ℕ)
    (ha : regVal s a = x) (hb : regVal s b = y) :
    regVal ((Instr.bin .div d a b).exec s) d = x / y := by
  have h1 : regVal ((Instr.bin .div d a b).exec s) d =
      (Bin.div.eval (s.get a) (s.get b)).val := at_put_same s d _
  rw [h1]
  show (CleanRAMArithmetic.div (s.get a) (s.get b)).val = _
  rw [div_exact]
  change regVal s a / regVal s b = _
  rw [ha, hb]

/-- Word move. -/
theorem mov_val {w : ℕ} (s : State w) (d a : Reg) :
    regVal ((Instr.mov d a).exec s) d = regVal s a := at_put_same s d _

/-! ## 5. The setup block -/

/-- Register facts after the setup block. -/
structure GateInv {w : ℕ} (s : State w) (n L u : ℕ) : Prop where
  hN : regVal s rN = n
  hL : regVal s rL = L
  hU : regVal s rU = u
  hQ : regVal s rQ = n / 10 ^ 7
  hB1 : regVal s rB1 = (if n / 10 ^ 7 < L then 1 else 0)
  hD : regVal s rD = n / 10 ^ 7 / L
  hB2 : regVal s rB2 = (if n / 10 ^ 7 / L < 3 then 1 else 0)
  hE : regVal s rE = n / 10 ^ 7 / L - 3
  hB3 : regVal s rB3 = (if n / 10 ^ 7 / L - 3 < u then 1 else 0)
  hF : regVal s rF = n / 10 ^ 7 / L - 3 - u
  hX : regVal s rX = L
  hC : regVal s rC = 0
  hCond : regVal s rCond = (if 1 < L then 1 else 0)
  hOne : regVal s rOne = 1
  hTwo : regVal s rTwo = 2
  hThree : regVal s rThree = 3
  hZero : regVal s rZero = 0
  hTenM : regVal s rTenM = 10 ^ 7

theorem gateSetup_runs {w : ℕ} (s : State w) (n L u : ℕ)
    (hN : regVal s rN = n) (hL : regVal s rL = L) (hU : regVal s rU = u)
    (h10w : 10 ^ 7 < 2 ^ w) (h3w : 3 < 2 ^ w) (h2w : 2 < 2 ^ w)
    (h1w : 1 < 2 ^ w) :
    ∃ t, Runs (block gateSetup) s t 33 ∧ GateInv t n L u := by
  have hlen : gateSetup.length = 16 := gateSetup_length
  -- step 0: rTenM = 10^7
  have v0 : regVal (execBlock (gateSetup.take 1) s) rTenM = 10 ^ 7 := by
    rw [show execBlock (gateSetup.take 1) s =
      (Instr.imm rTenM 10000000).exec (execBlock (gateSetup.take 0) s) from
        execBlock_succ gateSetup s 0 (by decide)]
    exact imm_val _ _ _ h10w
  -- step 1: rThree = 3
  have v1 : regVal (execBlock (gateSetup.take 2) s) rThree = 3 := by
    rw [show execBlock (gateSetup.take 2) s =
      (Instr.imm rThree 3).exec (execBlock (gateSetup.take 1) s) from
        execBlock_succ gateSetup s 1 (by decide)]
    exact imm_val _ _ _ h3w
  -- step 2: rTwo = 2
  have v2 : regVal (execBlock (gateSetup.take 3) s) rTwo = 2 := by
    rw [show execBlock (gateSetup.take 3) s =
      (Instr.imm rTwo 2).exec (execBlock (gateSetup.take 2) s) from
        execBlock_succ gateSetup s 2 (by decide)]
    exact imm_val _ _ _ h2w
  -- step 3: rOne = 1
  have v3 : regVal (execBlock (gateSetup.take 4) s) rOne = 1 := by
    rw [show execBlock (gateSetup.take 4) s =
      (Instr.imm rOne 1).exec (execBlock (gateSetup.take 3) s) from
        execBlock_succ gateSetup s 3 (by decide)]
    exact imm_val _ _ _ h1w
  -- step 4: rZero = 0
  have v4 : regVal (execBlock (gateSetup.take 5) s) rZero = 0 := by
    rw [show execBlock (gateSetup.take 5) s =
      (Instr.imm rZero 0).exec (execBlock (gateSetup.take 4) s) from
        execBlock_succ gateSetup s 4 (by decide)]
    exact imm_val _ _ _ (by positivity)
  -- step 5: rOK = 0
  have v5 : regVal (execBlock (gateSetup.take 6) s) rOK = 0 := by
    rw [show execBlock (gateSetup.take 6) s =
      (Instr.imm rOK 0).exec (execBlock (gateSetup.take 5) s) from
        execBlock_succ gateSetup s 5 (by decide)]
    exact imm_val _ _ _ (by positivity)
  -- step 6: rQ = n / 10^7
  have v6 : regVal (execBlock (gateSetup.take 7) s) rQ = n / 10 ^ 7 := by
    rw [show execBlock (gateSetup.take 7) s =
      (Instr.bin .div rQ rN rTenM).exec (execBlock (gateSetup.take 6) s) from
        execBlock_succ gateSetup s 6 (by decide)]
    exact bin_div_val _ rQ rN rTenM n (10 ^ 7)
      (regVal_carry gateSetup s (j := 0) (k := 6) (by decide) hN (by decide))
      (regVal_carry gateSetup s (j := 1) (k := 6) (by decide) v0 (by decide))
  -- step 7: rB1 = (q < L)
  have v7 : regVal (execBlock (gateSetup.take 8) s) rB1 =
      (if n / 10 ^ 7 < L then 1 else 0) := by
    rw [show execBlock (gateSetup.take 8) s =
      (Instr.bin .lt rB1 rQ rL).exec (execBlock (gateSetup.take 7) s) from
        execBlock_succ gateSetup s 7 (by decide)]
    rw [bin_lt_val _ rB1 rQ rL _ _ v6
      (regVal_carry gateSetup s (j := 0) (k := 7) (by decide) hL (by decide)) h1w]
  -- step 8: rD = q / L
  have v8 : regVal (execBlock (gateSetup.take 9) s) rD = n / 10 ^ 7 / L := by
    rw [show execBlock (gateSetup.take 9) s =
      (Instr.bin .div rD rQ rL).exec (execBlock (gateSetup.take 8) s) from
        execBlock_succ gateSetup s 8 (by decide)]
    exact bin_div_val _ rD rQ rL _ _
      (regVal_carry gateSetup s (j := 7) (k := 8) (by decide) v6 (by decide))
      (regVal_carry gateSetup s (j := 0) (k := 8) (by decide) hL (by decide))
  -- step 9: rB2 = (d < 3)
  have v9 : regVal (execBlock (gateSetup.take 10) s) rB2 = (if n / 10 ^ 7 / L < 3 then 1 else 0) := by
    rw [show execBlock (gateSetup.take 10) s =
      (Instr.bin .lt rB2 rD rThree).exec (execBlock (gateSetup.take 9) s) from
        execBlock_succ gateSetup s 9 (by decide)]
    rw [bin_lt_val _ rB2 rD rThree _ _ v8
      (regVal_carry gateSetup s (j := 2) (k := 9) (by decide) v1 (by decide)) h1w]
  -- step 10: rE = d - 3
  have v10 : regVal (execBlock (gateSetup.take 11) s) rE = n / 10 ^ 7 / L - 3 := by
    rw [show execBlock (gateSetup.take 11) s =
      (Instr.bin .sub rE rD rThree).exec (execBlock (gateSetup.take 10) s) from
        execBlock_succ gateSetup s 10 (by decide)]
    exact bin_sub_val _ rE rD rThree _ _
      (regVal_carry gateSetup s (j := 9) (k := 10) (by decide) v8 (by decide))
      (regVal_carry gateSetup s (j := 2) (k := 10) (by decide) v1 (by decide))
  -- step 11: rB3 = (e < u)
  have v11 : regVal (execBlock (gateSetup.take 12) s) rB3 = (if n / 10 ^ 7 / L - 3 < u then 1 else 0) := by
    rw [show execBlock (gateSetup.take 12) s =
      (Instr.bin .lt rB3 rE rU).exec (execBlock (gateSetup.take 11) s) from
        execBlock_succ gateSetup s 11 (by decide)]
    rw [bin_lt_val _ rB3 rE rU _ _ v10
      (regVal_carry gateSetup s (j := 0) (k := 11) (by decide) hU (by decide)) h1w]
  -- step 12: rF = e - u
  have v12 : regVal (execBlock (gateSetup.take 13) s) rF = n / 10 ^ 7 / L - 3 - u := by
    rw [show execBlock (gateSetup.take 13) s =
      (Instr.bin .sub rF rE rU).exec (execBlock (gateSetup.take 12) s) from
        execBlock_succ gateSetup s 12 (by decide)]
    exact bin_sub_val _ rF rE rU _ _
      (regVal_carry gateSetup s (j := 11) (k := 12) (by decide) v10 (by decide))
      (regVal_carry gateSetup s (j := 0) (k := 12) (by decide) hU (by decide))
  -- step 13: rX = L
  have v13 : regVal (execBlock (gateSetup.take 14) s) rX = L := by
    rw [show execBlock (gateSetup.take 14) s =
      (Instr.mov rX rL).exec (execBlock (gateSetup.take 13) s) from
        execBlock_succ gateSetup s 13 (by decide)]
    rw [mov_val]
    exact regVal_carry gateSetup s (j := 0) (k := 13) (by decide) hL (by decide)
  -- step 14: rC = 0
  have v14 : regVal (execBlock (gateSetup.take 15) s) rC = 0 := by
    rw [show execBlock (gateSetup.take 15) s =
      (Instr.imm rC 0).exec (execBlock (gateSetup.take 14) s) from
        execBlock_succ gateSetup s 14 (by decide)]
    exact imm_val _ _ _ (by positivity)
  -- step 15: rCond = (1 < x)
  have v15 : regVal (execBlock (gateSetup.take 16) s) rCond = (if 1 < L then 1 else 0) := by
    rw [show execBlock (gateSetup.take 16) s =
      (Instr.bin .lt rCond rOne rX).exec (execBlock (gateSetup.take 15) s) from
        execBlock_succ gateSetup s 15 (by decide)]
    rw [bin_lt_val _ rCond rOne rX _ _
      (regVal_carry gateSetup s (j := 4) (k := 15) (by decide) v3 (by decide))
      (regVal_carry gateSetup s (j := 14) (k := 15) (by decide) v13 (by decide)) h1w]
  have ht16 : gateSetup.take 16 = gateSetup := List.take_of_length_le (by rw [hlen])
  refine ⟨execBlock gateSetup s, block_runs _ _, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact regVal_carry gateSetup s (j := 0) (k := 16) (by decide) hN (by decide)
  · exact regVal_carry gateSetup s (j := 0) (k := 16) (by decide) hL (by decide)
  · exact regVal_carry gateSetup s (j := 0) (k := 16) (by decide) hU (by decide)
  · exact regVal_carry gateSetup s (j := 7) (k := 16) (by decide) v6 (by decide)
  · exact regVal_carry gateSetup s (j := 8) (k := 16) (by decide) v7 (by decide)
  · exact regVal_carry gateSetup s (j := 9) (k := 16) (by decide) v8 (by decide)
  · exact regVal_carry gateSetup s (j := 10) (k := 16) (by decide) v9 (by decide)
  · exact regVal_carry gateSetup s (j := 11) (k := 16) (by decide) v10 (by decide)
  · exact regVal_carry gateSetup s (j := 12) (k := 16) (by decide) v11 (by decide)
  · exact regVal_carry gateSetup s (j := 13) (k := 16) (by decide) v12 (by decide)
  · exact regVal_carry gateSetup s (j := 14) (k := 16) (by decide) v13 (by decide)
  · exact regVal_carry gateSetup s (j := 15) (k := 16) (by decide) v14 (by decide)
  · rw [ht16] at v15
    exact v15
  · exact regVal_carry gateSetup s (j := 4) (k := 16) (by decide) v3 (by decide)
  · exact regVal_carry gateSetup s (j := 3) (k := 16) (by decide) v2 (by decide)
  · exact regVal_carry gateSetup s (j := 2) (k := 16) (by decide) v1 (by decide)
  · exact regVal_carry gateSetup s (j := 5) (k := 16) (by decide) v4 (by decide)
  · exact regVal_carry gateSetup s (j := 1) (k := 16) (by decide) v0 (by decide)

/-! ## 6. The ceil-halving loop -/

/-- Loop invariant: `c + clog 2 x = T`, `x >= 1`, the constants are intact
and the control register holds `1 < x`. -/
structure ClogInv {w : ℕ} (s : State w) (T : ℕ) : Prop where
  hOne : regVal s rOne = 1
  hTwo : regVal s rTwo = 2
  hX : 1 ≤ regVal s rX
  hC : regVal s rC + Nat.clog 2 (regVal s rX) = T
  hCond : regVal s rCond = (if 1 < regVal s rX then 1 else 0)

/-- One body execution: `x := (x+1)/2`, `c := c+1`, `cond := 1 < x`. -/
theorem clogBody_step {w : ℕ} (s : State w) (x c : ℕ)
    (hX : regVal s rX = x) (hC : regVal s rC = c)
    (hOne : regVal s rOne = 1) (hTwo : regVal s rTwo = 2)
    (hcw : c + 1 < 2 ^ w) (hxw : x + 1 < 2 ^ w) (h1w : 1 < 2 ^ w) :
    ∃ t, Runs (block clogBody) s t 9 ∧ regVal t rX = (x + 1) / 2 ∧
      regVal t rC = c + 1 ∧ regVal t rOne = 1 ∧ regVal t rTwo = 2 ∧
      regVal t rCond = (if 1 < (x + 1) / 2 then 1 else 0) := by
  -- step 0: rT = x + 1
  have v0 : regVal (execBlock (clogBody.take 1) s) rT = x + 1 := by
    rw [show execBlock (clogBody.take 1) s =
      (Instr.bin .add rT rX rOne).exec (execBlock (clogBody.take 0) s) from
        execBlock_succ clogBody s 0 (by decide)]
    exact bin_add_val _ rT rX rOne x 1 hX hOne hxw
  -- step 1: rX = (x+1)/2
  have v1 : regVal (execBlock (clogBody.take 2) s) rX = (x + 1) / 2 := by
    rw [show execBlock (clogBody.take 2) s =
      (Instr.bin .div rX rT rTwo).exec (execBlock (clogBody.take 1) s) from
        execBlock_succ clogBody s 1 (by decide)]
    exact bin_div_val _ rX rT rTwo _ _
      (regVal_carry clogBody s (j := 1) (k := 1) (by decide) v0 (by decide))
      (regVal_carry clogBody s (j := 0) (k := 1) (by decide) hTwo (by decide))
  -- step 2: rC = c + 1
  have v2 : regVal (execBlock (clogBody.take 3) s) rC = c + 1 := by
    rw [show execBlock (clogBody.take 3) s =
      (Instr.bin .add rC rC rOne).exec (execBlock (clogBody.take 2) s) from
        execBlock_succ clogBody s 2 (by decide)]
    exact bin_add_val _ rC rC rOne c 1
      (regVal_carry clogBody s (j := 0) (k := 2) (by decide) hC (by decide))
      (regVal_carry clogBody s (j := 0) (k := 2) (by decide) hOne (by decide))
      hcw
  -- step 3: rCond = 1 < x
  have v3 : regVal (execBlock (clogBody.take 4) s) rCond =
      (if 1 < (x + 1) / 2 then 1 else 0) := by
    rw [show execBlock (clogBody.take 4) s =
      (Instr.bin .lt rCond rOne rX).exec (execBlock (clogBody.take 3) s) from
        execBlock_succ clogBody s 3 (by decide)]
    rw [bin_lt_val _ rCond rOne rX _ _
      (regVal_carry clogBody s (j := 0) (k := 3) (by decide) hOne (by decide))
      (regVal_carry clogBody s (j := 2) (k := 3) (by decide) v1 (by decide)) h1w]
  exact ⟨execBlock clogBody s, block_runs _ _, v1, v2,
    regVal_carry clogBody s (j := 0) (k := 4) (by decide) hOne (by decide),
    regVal_carry clogBody s (j := 0) (k := 4) (by decide) hTwo (by decide), v3⟩

/-- The loop runs exactly `clog 2 x` iterations (cost `10 * clog 2 x + 1`)
and leaves `c = T`. -/
theorem clogLoop_runs {w : ℕ} (s : State w) (T : ℕ)
    (h1w : 1 < 2 ^ w)
    (hXw : regVal s rX + 1 < 2 ^ w)
    (hT : T = Nat.clog 2 (regVal s rX))
    (inv : ClogInv s T) :
    ∃ t K, Runs clogLoop s t K ∧ regVal t rC = T ∧
      K = 10 * Nat.clog 2 (regVal s rX) + 1 := by
  let X0 := regVal s rX
  have hX0w : X0 + 1 < 2 ^ w := hXw
  have hTX0 : T ≤ X0 := by
    rw [hT]
    show Nat.clog 2 X0 ≤ X0
    exact le_trans (Nat.clog_le_of_le_pow (le_of_lt (Nat.lt_two_pow_self (n := X0))))
      (by omega)
  have aux : ∀ x, x ≤ X0 → ∀ (s : State w), regVal s rX = x → ClogInv s T →
      ∃ t K, Runs clogLoop s t K ∧ regVal t rC = T ∧ K = 10 * Nat.clog 2 x + 1 := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hxX0 s hx inv
      have hx1 : 1 ≤ x := hx ▸ inv.hX
      have hC0 : regVal s rC + Nat.clog 2 x = T := by
        rw [← hx]
        exact inv.hC
      by_cases h2 : x < 2
      · have hx1' : x = 1 := by omega
        have hcond0 : regVal s rCond = 0 := by
          rw [inv.hCond, hx, hx1']
          norm_num
        refine ⟨s, 1, Runs.done hcond0, ?_, ?_⟩
        · have h := hC0
          rw [hx1', Nat.clog_one_right] at h
          exact h
        · rw [hx1', Nat.clog_one_right]
      · have h2' : 2 ≤ x := by omega
        have hne : regVal s rCond ≠ 0 := by
          rw [inv.hCond, hx, ite_eq_left (by omega)]
          norm_num
        have hcw : regVal s rC + 1 < 2 ^ w := by
          have hcT : regVal s rC ≤ T := by omega
          omega
        obtain ⟨t, hbody, hXt, hCt, hOt, hTt, hCondt⟩ :=
          clogBody_step s x (regVal s rC) hx rfl inv.hOne inv.hTwo hcw (by omega) h1w
        have hxlt : (x + 1) / 2 < x := by
          have h := Nat.mul_div_le (x + 1) 2
          omega
        have hxw' : (x + 1) / 2 + 1 < 2 ^ w := by omega
        have hxX0' : (x + 1) / 2 ≤ X0 := by omega
        have hclog : Nat.clog 2 x = Nat.clog 2 ((x + 1) / 2) + 1 := by
          have h := Nat.clog_of_two_le (b := 2) (by norm_num) h2'
          rwa [show (x + 2 - 1) / 2 = (x + 1) / 2 by omega] at h
        have hxpos : 1 ≤ (x + 1) / 2 := by
          rw [Nat.le_div_iff_mul_le (by norm_num)]
          omega
        have hxpos' : 1 ≤ regVal t rX := by
          rw [hXt]
          exact hxpos
        have invt : ClogInv t T := by
          refine ⟨hOt, hTt, hxpos', ?_, ?_⟩
          · rw [hCt, hXt]
            omega
          · rw [hXt]
            exact hCondt
        obtain ⟨t', K', hrun, hC', hK'⟩ := ih ((x + 1) / 2) hxlt hxX0' t hXt invt
        refine ⟨t', 1 + 9 + K', Runs.more hne hbody hrun, hC', ?_⟩
        rw [hK', hclog]
        ring
  exact aux X0 (by omega) s rfl inv

/-! ## 7. The final decision -/

/-- The arithmetic of the final block. -/
theorem finish_value (b1 b2 b3 f c : ℕ) :
    1 - (if 0 < b1 + b2 + b3 + (if f < c then 1 else 0) then 1 else 0) =
      (if b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ (if f < c then 1 else 0) = 0 then 1 else 0) := by
  have h : b1 + b2 + b3 + (if f < c then 1 else 0) = 0 ↔
      b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ (if f < c then 1 else 0) = 0 := by omega
  by_cases hS : b1 + b2 + b3 + (if f < c then 1 else 0) = 0
  · rw [ite_eq_right (by omega), Nat.sub_zero, ite_eq_left (h.mp hS)]
  · rw [ite_eq_left (by omega), ite_eq_right (fun hh => hS (h.mpr hh)), Nat.sub_self]

/-- The final block: `b4 := f < c`, `bad := 0 < b1+b2+b3+b4`,
`ok := 1 - bad`. -/
theorem gateFinish_runs {w : ℕ} (s : State w) (b1 b2 b3 f c : ℕ)
    (h1 : regVal s rB1 = b1) (h2 : regVal s rB2 = b2) (h3 : regVal s rB3 = b3)
    (hF : regVal s rF = f) (hC : regVal s rC = c)
    (hOne : regVal s rOne = 1) (hZero : regVal s rZero = 0)
    (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1)
    (h4w : 4 < 2 ^ w) (h1w : 1 < 2 ^ w) :
    ∃ t, Runs (block gateFinish) s t 13 ∧
      regVal t rOK =
        (if b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ (if f < c then 1 else 0) = 0 then 1 else 0) := by
  -- step 0: rB4 = (f < c)
  have v0 : regVal (execBlock (gateFinish.take 1) s) rB4 = (if f < c then 1 else 0) := by
    rw [show execBlock (gateFinish.take 1) s =
      (Instr.bin .lt rB4 rF rC).exec (execBlock (gateFinish.take 0) s) from
        execBlock_succ gateFinish s 0 (by decide)]
    rw [bin_lt_val _ rB4 rF rC _ _
      (regVal_carry gateFinish s (j := 0) (k := 0) (by decide) hF (by decide))
      (regVal_carry gateFinish s (j := 0) (k := 0) (by decide) hC (by decide)) h1w]
  have hb4 : (if f < c then 1 else 0) ≤ 1 := by split_ifs <;> omega
  -- step 1: rS = b1 + b2
  have v1 : regVal (execBlock (gateFinish.take 2) s) rS = b1 + b2 := by
    rw [show execBlock (gateFinish.take 2) s =
      (Instr.bin .add rS rB1 rB2).exec (execBlock (gateFinish.take 1) s) from
        execBlock_succ gateFinish s 1 (by decide)]
    exact bin_add_val _ rS rB1 rB2 b1 b2
      (regVal_carry gateFinish s (j := 0) (k := 1) (by decide) h1 (by decide))
      (regVal_carry gateFinish s (j := 0) (k := 1) (by decide) h2 (by decide))
      (by omega)
  -- step 2: rS = b1 + b2 + b3
  have v2 : regVal (execBlock (gateFinish.take 3) s) rS = b1 + b2 + b3 := by
    rw [show execBlock (gateFinish.take 3) s =
      (Instr.bin .add rS rS rB3).exec (execBlock (gateFinish.take 2) s) from
        execBlock_succ gateFinish s 2 (by decide)]
    rw [bin_add_val _ rS rS rB3 _ b3 v1
      (regVal_carry gateFinish s (j := 0) (k := 2) (by decide) h3 (by decide))
      (by omega)]
  -- step 3: rS = b1 + b2 + b3 + b4
  have v3 : regVal (execBlock (gateFinish.take 4) s) rS =
      b1 + b2 + b3 + (if f < c then 1 else 0) := by
    rw [show execBlock (gateFinish.take 4) s =
      (Instr.bin .add rS rS rB4).exec (execBlock (gateFinish.take 3) s) from
        execBlock_succ gateFinish s 3 (by decide)]
    rw [bin_add_val _ rS rS rB4 _ _ v2
      (regVal_carry gateFinish s (j := 1) (k := 3) (by decide) v0 (by decide))
      (by omega)]
  -- step 4: rBad = (0 < rS)
  have v4 : regVal (execBlock (gateFinish.take 5) s) rBad =
      (if 0 < b1 + b2 + b3 + (if f < c then 1 else 0) then 1 else 0) := by
    rw [show execBlock (gateFinish.take 5) s =
      (Instr.bin .lt rBad rZero rS).exec (execBlock (gateFinish.take 4) s) from
        execBlock_succ gateFinish s 4 (by decide)]
    rw [bin_lt_val _ rBad rZero rS 0 _
      (regVal_carry gateFinish s (j := 0) (k := 4) (by decide) hZero (by decide)) v3 h1w]
  -- step 5: rOK = 1 - bad
  have v5 : regVal (execBlock (gateFinish.take 6) s) rOK =
      (if b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ (if f < c then 1 else 0) = 0 then 1 else 0) := by
    rw [show execBlock (gateFinish.take 6) s =
      (Instr.bin .sub rOK rOne rBad).exec (execBlock (gateFinish.take 5) s) from
        execBlock_succ gateFinish s 5 (by decide)]
    rw [bin_sub_val _ rOK rOne rBad 1 _
      (regVal_carry gateFinish s (j := 0) (k := 5) (by decide) hOne (by decide)) v4]
    exact finish_value b1 b2 b3 f c
  exact ⟨execBlock gateFinish s, block_runs _ _, by
    rwa [show gateFinish.take 6 = gateFinish from List.take_of_length_le (by rw [gateFinish_length])] at v5⟩

/-! ## 8. The assembled gate stage -/

/-- The whole gate stage: the bounded division chain, the ceil-halving count
of `clog 2 L` and the four-comparison decision. Cost `10 * clog 2 L + 49`,
the decision bit is `gate L u n`. -/
theorem gateCode_runs {n L u : ℕ} (s : State (width n L))
    (hn : 1 ≤ n) (hL2 : 2 ≤ L)
    (hN : regVal s rN = n) (hL : regVal s rL = L) (hU : regVal s rU = u) :
    ∃ t K, Runs gateCode s t K ∧
      regVal t rOK = (if AssemblyP1.Noisy5BLGuardPsi.gate L u n then 1 else 0) ∧
      K = 10 * Nat.clog 2 L + 49 ∧ K ≤ 10 * (n * L) + 49 := by
  have hw : n * L + L + 2 < 2 ^ width n L := by
    have h := nL_le_word n L
    have hW : W n L ≤ width n L := by unfold width; omega
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hW)
  have hNw : n < 2 ^ width n L := by
    have : n ≤ n * L := Nat.le_mul_of_pos_right n (by omega)
    omega
  have hLw : L < 2 ^ width n L := by
    have : L ≤ n * L := Nat.le_mul_of_pos_left L (by omega)
    omega
  have hW8 : 8 ≤ W n L := by
    unfold W AssemblyP1.CleanTableCost.wordBits
    omega
  have hw128 : 128 ≤ width n L := by
    unfold width
    omega
  have h10w : 10 ^ 7 < 2 ^ width n L :=
    lt_of_lt_of_le (by norm_num : 10 ^ 7 < 2 ^ 128)
      (Nat.pow_le_pow_right (by norm_num) hw128)
  have h4w : 4 < 2 ^ width n L :=
    lt_of_lt_of_le (by norm_num : 4 < 2 ^ 128)
      (Nat.pow_le_pow_right (by norm_num) hw128)
  have h3w : 3 < 2 ^ width n L := by omega
  have h2w : 2 < 2 ^ width n L := by omega
  have h1w : 1 < 2 ^ width n L := by omega
  obtain ⟨t1, hsetup, inv⟩ := gateSetup_runs s n L u hN hL hU h10w h3w h2w h1w
  have hClog : ClogInv t1 (Nat.clog 2 L) := by
    refine ⟨inv.hOne, inv.hTwo, ?_, ?_, ?_⟩
    · rw [inv.hX]
      omega
    · rw [inv.hC, inv.hX]
      omega
    · rw [inv.hX]
      exact inv.hCond
  obtain ⟨t2, K2, hloop, hC2, hK2⟩ :=
    clogLoop_runs t1 (Nat.clog 2 L) h1w (by rw [inv.hX]; omega) (by rw [inv.hX]) hClog
  have fB1 : regVal t2 rB1 = regVal t1 rB1 :=
    runs_frame_val hloop (clogLoop_preserves rB1 (by decide))
  have fB2 : regVal t2 rB2 = regVal t1 rB2 :=
    runs_frame_val hloop (clogLoop_preserves rB2 (by decide))
  have fB3 : regVal t2 rB3 = regVal t1 rB3 :=
    runs_frame_val hloop (clogLoop_preserves rB3 (by decide))
  have fF : regVal t2 rF = regVal t1 rF :=
    runs_frame_val hloop (clogLoop_preserves rF (by decide))
  have fZ : regVal t2 rZero = regVal t1 rZero :=
    runs_frame_val hloop (clogLoop_preserves rZero (by decide))
  have fO : regVal t2 rOne = regVal t1 rOne :=
    runs_frame_val hloop (clogLoop_preserves rOne (by decide))
  have hb1 : (if n / 10 ^ 7 < L then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hb2 : (if n / 10 ^ 7 / L < 3 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hb3 : (if n / 10 ^ 7 / L - 3 < u then 1 else 0) ≤ 1 := by split_ifs <;> omega
  obtain ⟨t3, hfin, hOK⟩ :=
    gateFinish_runs t2 _ _ _ (n / 10 ^ 7 / L - 3 - u) (Nat.clog 2 L)
      (by rw [fB1]; exact inv.hB1) (by rw [fB2]; exact inv.hB2)
      (by rw [fB3]; exact inv.hB3) (by rw [fF]; exact inv.hF) hC2
      (by rw [fO]; exact inv.hOne) (by rw [fZ]; exact inv.hZero) hb1 hb2 hb3 h4w h1w
  refine ⟨t3, 1 + 33 + (1 + K2 + 13), Runs.seq hsetup (Runs.seq hloop hfin), ?_, ?_, ?_⟩
  · rw [hOK]
    have hall : ((if n / 10 ^ 7 < L then 1 else 0) = 0 ∧
        (if n / 10 ^ 7 / L < 3 then 1 else 0) = 0 ∧
        (if n / 10 ^ 7 / L - 3 < u then 1 else 0) = 0 ∧
        (if n / 10 ^ 7 / L - 3 - u < Nat.clog 2 L then 1 else 0) = 0) ↔
        AssemblyP1.Noisy5BLGuardPsi.gate L u n = true := by
      rw [ite_one_eq_zero, ite_one_eq_zero, ite_one_eq_zero, ite_one_eq_zero]
      exact (gate_iff_fails L u n (by omega)).symm
    by_cases hg : AssemblyP1.Noisy5BLGuardPsi.gate L u n = true
    · rw [ite_eq_left (hall.mpr hg), ite_eq_left hg]
    · rw [ite_eq_right (fun hh => hg (hall.mp hh))]
      cases h : AssemblyP1.Noisy5BLGuardPsi.gate L u n
      · rfl
      · exact absurd h hg
  · have hKeq : 1 + 33 + (1 + K2 + 13) = 10 * Nat.clog 2 L + 49 := by
      rw [hK2, inv.hX]
      omega
    exact hKeq
  · have hclog : Nat.clog 2 L ≤ L :=
      Nat.clog_le_of_le_pow (show L ≤ 2 ^ L from le_of_lt (Nat.lt_two_pow_self (n := L)))
    have hLnl : L ≤ n * L := Nat.le_mul_of_pos_left L (by omega)
    have hKeq : 1 + 33 + (1 + K2 + 13) = 10 * Nat.clog 2 L + 49 := by
      rw [hK2, inv.hX]
      omega
    rw [hKeq]
    omega

end AssemblyP1.Noisy5BLGuardRAM4
