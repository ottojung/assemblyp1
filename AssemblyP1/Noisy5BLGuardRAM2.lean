import AssemblyP1.Noisy5BLGuardRAM

/-!
# Operational word-RAM refinement of the guard's `(V)` and `(UM)` stages
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

This module extends the operational refinement of
`AssemblyP1/Noisy5BLGuardRAM.lean` (letter pass and `(U')`) to the two
per-letter comparison stages of `psiOK`:

* `(V)` `vConjOK`: for every letter `a`,
  `Varhat r a <= Va g a + tauV L n (u+2)`, decided exactly as
  `(varDiff ...).leSqrt (tauVSq ...)` in `AssemblyP1.Noisy5BLGuardExact`;
* `(UM)` `umConjOK`: for every letter `a`,
  `|Xbar r a / L - (lam5 * readFreq g a + 1/60)| <= tauUM L n u`, decided
  exactly as `(umDiff ...).absLeSqrt (tauUMSq ...)`.

Both stages are intended to consume the accumulator memory produced by
the letter pass (`letterSum r a`, `letterSqSum r a`) and the candidate's
letter counts (`readCount g a`), and to produce two 0/1 decision registers
equal to the `(V)` and `(UM)` components of `psiOK`.  The fixed
`CleanRAMMachine.Code` program for the stage is defined here, and the
following are proved: the word-fit bundle `VumFits` under the gate
(`vumFits_of_gate`); the shared read block (`readCode_runs`, exactly 15
steps); the `(V)` decision block (`vCode_runs`, 57 steps, output bit
`varOK`); the `(UM)` decision block (`umCode_runs`, 41 steps, accumulator
multiplied by `umOK` and by the `(V)` bit); and the four-letter loop
(`vumLoop_runs`, 465 steps, both conjunctions), the 26-instruction prelude
(`vumPre_runs`, 53 steps, establishing `VumInv` from the q10 input layout),
the 2-instruction epilogue (`vumEpi_runs`, 5 steps) and the composition
(`vumCode_runs`, 525 steps, both conjunctions at the input).

This is an operational refinement of named sub-blocks only, not of the
whole guard; the remaining stages are listed in
`docs/research/lean-506-guard-q11-506.md`, and E43 stays OPEN.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM2

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardCore
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.CleanScoreWidth
open AssemblyP1.Noisy5BLGuardRAM
open AssemblyP1.Noisy5BLGuardPsi
open scoped BigOperators

/-! ## 1. Registers -/

/-- Input: `v = u + 2`, the exponent of the `(V)` threshold. -/
def rV : Reg := 2
/-- Input: `u`, the exponent of the `(UM)` threshold. -/
def rU : Reg := 3
/-- Input/output: base of the candidate's four letter counts. -/
def rCntG : Reg := 17
/-- Output: the `(V)` decision bit. -/
def rOKV : Reg := 18
/-- Output: the `(UM)` decision bit. -/
def rOKU : Reg := 19
/-- Precomputed `5 * n`. -/
def r5N : Reg := 20
/-- Precomputed `59 * L`. -/
def r59L : Reg := 21
/-- Precomputed `9 * L^3 * v * (3600 * n^2)^2`. -/
def rRHSv : Reg := 22
/-- Precomputed `256 * (u+3) * (900 * n * L)^2`. -/
def rRHSu : Reg := 23
/-- Scratch: current letter sum. -/
def rS : Reg := 24
/-- Scratch: current letter square sum. -/
def rQ : Reg := 25
/-- Scratch: current candidate letter count. -/
def rC : Reg := 26
/-- Scratch: left side `3600 n q` of the `(V)` comparison. -/
def rP : Reg := 27
/-- Scratch: right side `3600 s^2 + n^2 (112 c + 59 L)`. -/
def rM : Reg := 28
/-- Scratch: difference magnitude / squared comparison. -/
def rD : Reg := 29
/-- Scratch word one. -/
def rT1 : Reg := 30
/-- Scratch word two. -/
def rT2 : Reg := 31
/-- Scratch address. -/
def rAdr2 : Reg := 9
/-- Prelude: `n^2`. -/
def rN2 : Reg := 14
/-- Prelude: `n * L`. -/
def rNL : Reg := 4
/-- Prelude: `9 L^3 v`. -/
def rTauV : Reg := 6
/-- Prelude: `3600 n^2`. -/
def rDenV : Reg := 5
/-- Prelude: `(3600 n^2)^2`. -/
def rDenV2 : Reg := 7
/-- Prelude: `256 (u+3)`. -/
def rTauUM : Reg := 8
/-- Prelude: `900 n L`. -/
def rDenUM : Reg := 11
/-- Prelude: `(900 n L)^2`. -/
def rDenUM2 : Reg := 12

attribute [local simp] rV rU rCntG rOKV rOKU r5N r59L rRHSv rRHSu rS rQ rC rP rM rD
  rT1 rT2 rAdr2 rN2 rNL rTauV rDenV rDenV2 rTauUM rDenUM rDenUM2 rN rL rOne rA2 rSumBase
  rSqBase AssemblyP1.Noisy5BLGuardRAM.rAdr

/-! ## 2. The fixed program -/

/-- Prelude: precompute the loop invariants from `n`, `L`, `v = u+2`.
`9 L^3 v (3600 n^2)^2` and `256 (u+3) (900 n L)^2` are the exact right
sides of the two squared comparisons; `5 n` and `59 L` are the small
factors used per letter. -/
def vumPre : List Instr :=
  [.bin .mul rN2 rN rN,
   .imm rT1 5,
   .bin .mul r5N rT1 rN,
   .imm rT1 59,
   .bin .mul r59L rT1 rL,
   .bin .mul rNL rN rL,
   .imm rT1 9,
   .bin .mul rTauV rT1 rL,
   .bin .mul rTauV rTauV rL,
   .bin .mul rTauV rTauV rL,
   .bin .mul rTauV rTauV rV,
   .imm rT1 3600,
   .bin .mul rDenV rT1 rN,
   .bin .mul rDenV rDenV rN,
   .bin .mul rDenV2 rDenV rDenV,
   .bin .mul rRHSv rTauV rDenV2,
   .bin .add rT1 rV rOne,
   .imm rT2 256,
   .bin .mul rTauUM rT2 rT1,
   .imm rT1 900,
   .bin .mul rDenUM rT1 rNL,
   .bin .mul rDenUM2 rDenUM rDenUM,
   .bin .mul rRHSu rTauUM rDenUM2,
   .imm rOKV 1,
   .imm rOKU 1,
   .imm rA2 4]

/-- Read the three per-letter words from memory: `s = letterSum a`,
`q = letterSqSum a`, `c = readCount g a`.  Also advances the letter
index `rA2` from `a+1` to `a`. -/
def readStep : List Instr :=
  [.bin .sub rA2 rA2 rOne,
   .bin .add rAdr2 rSumBase rA2,
   .load rS rAdr2,
   .bin .add rAdr2 rSqBase rA2,
   .load rQ rAdr2,
   .bin .add rAdr2 rCntG rA2,
   .load rC rAdr2]

def readCode : Code := block readStep

/-- The `(V)` arithmetic for one letter: the exact decision
`num <= 0 or num^2 * (5n) <= 9 L^3 v (3600 n^2)^2` with
`num = P - M`, `P = 3600 n q` and `M = 3600 s^2 + n^2 (112 c + 59 L)`,
computed on unsigned words.  The result bit (the `(V)` coordinate) is left
in `rT1`. -/
def vStep1 : List Instr :=
  [.bin .mul rP rN rQ,                  -- 1  n q
   .imm rT1 3600,                       -- 2
   .bin .mul rP rT1 rP,                 -- 3  P = 3600 n q
   .bin .mul rM rS rS,                  -- 4  s^2
   .bin .mul rM rT1 rM]                 -- 5  3600 s^2

def vStep2 : List Instr :=
  [.imm rT2 112,                       -- 1
   .bin .mul rT2 rT2 rC,                -- 2  112 c
   .bin .add rT2 rT2 r59L,              -- 3  112 c + 59 L
   .bin .mul rT1 rN rN,                 -- 4  n^2
   .bin .mul rT2 rT1 rT2,               -- 5  n^2 (112 c + 59 L)
   .bin .add rM rM rT2]                 -- 6  M

def vStep3 : List Instr :=
  [.bin .lt rT1 rP rM,                  -- 1  P < M
   .bin .eq rT2 rP rM,                  -- 2  P = M
   .bin .add rT1 rT1 rT2,               -- 3  le
   .bin .sub rD rP rM,                  -- 4  P - M
   .bin .sub rT2 rM rP,                 -- 5  M - P
   .bin .add rD rD rT2]                 -- 6  |P - M|

def vStep4 : List Instr :=
  [.bin .mul rD rD rD,                  -- 1  d^2
   .bin .mul rD rD r5N,                 -- 2  d^2 * 5n
   .bin .lt rT2 rD rRHSv,               -- 3
   .bin .eq rM rD rRHSv,                -- 4
   .bin .add rT2 rT2 rM,                -- 5  sq
   .bin .sub rP rP rP,                  -- 6  zero
   .bin .add rT2 rT1 rT2,               -- 7  le + sq
   .bin .lt rT1 rP rT2]                 -- 8  V bit = (0 < le + sq)

def vSeg1 : Code := block vStep1
def vSeg2 : Code := block vStep2
def vSeg3 : Code := block vStep3
def vSeg4 : Code := block vStep4

def vCode : Code := .seq vSeg1 (.seq vSeg2 (.seq vSeg3 vSeg4))

/-- The `(UM)` arithmetic for one letter: the exact decision
`num^2 * (nL) <= 256 (u+3) (900 n L)^2` with `num = A - B`,
`A = 900 s` and `B = 840 n c + 15 n L`, accumulated into `rOKU`; the first
instruction also accumulates the `(V)` bit from `rT1` into `rOKV`. -/
def umStep1 : List Instr :=
  [.bin .mul rOKV rOKV rT1,            -- 1  accumulate (V) bit
   .imm rT1 900,                       -- 2
   .bin .mul rP rT1 rS,                -- 3  A = 900 s
   .imm rT2 840,                       -- 4
   .bin .mul rT2 rT2 rN,               -- 5  840 n
   .bin .mul rT2 rT2 rC,               -- 6  840 n c
   .imm rM 15,                         -- 7
   .bin .mul rM rM rN,                 -- 8  15 n
   .bin .mul rM rM rL,                 -- 9  15 n L
   .bin .add rT2 rT2 rM]               -- 10 B

def umStep2 : List Instr :=
  [.bin .sub rM rP rT2,                -- 1  A - B
   .bin .sub rD rT2 rP,                -- 2  B - A
   .bin .add rM rM rD,                 -- 3  |A - B|
   .bin .mul rM rM rM,                 -- 4  d^2
   .bin .mul rM rM rNL,                -- 5  d^2 * n L
   .bin .lt rT1 rM rRHSu,              -- 6
   .bin .eq rT2 rM rRHSu,              -- 7
   .bin .add rT1 rT1 rT2,              -- 8  UM bit
   .bin .mul rOKU rOKU rT1]            -- 9  accumulate

def umSeg1 : Code := block umStep1
def umSeg2 : Code := block umStep2
def umCode : Code := .seq umSeg1 umSeg2

/-- The full per-letter body: read, `(V)`, `(UM)`. -/
def vumBody : Code := .seq readCode (.seq vCode umCode)



/-- Four iterations, one per letter. -/
def vumLoop : Code := .loop rA2 vumBody

/-- The `(V)`/`(UM)` stage: prelude, letter loop, and the final conversion
of the accumulated products to 0/1 bits. -/
def vumCode : Code :=
  .seq (block vumPre) (.seq vumLoop (block [.bin .eq rOKV rOKV rOne, .bin .eq rOKU rOKU rOne]))

/-! ## 3. Word fits under the gate -/

theorem mulPle {n L : ℕ} {x y a b : ℕ} (hx : x ≤ Pw n L ^ a)
    (hy : y ≤ Pw n L ^ b) : x * y ≤ Pw n L ^ (a + b) := by
  have hxy : x * y ≤ Pw n L ^ a * Pw n L ^ b := Nat.mul_le_mul hx hy
  rwa [show Pw n L ^ a * Pw n L ^ b = Pw n L ^ (a + b) from by ring] at hxy

theorem mulP {n L : ℕ} (hW : 35 ≤ W n L) {x y a b : ℕ} (hx : x ≤ Pw n L ^ a)
    (hy : y ≤ Pw n L ^ b) (h : a + b < 16) : x * y < 2 ^ (width n L) :=
  lt_of_le_of_lt (mulPle hx hy) (pw_pow_lt_width h (by omega))

theorem lePw_of_pow {n L : ℕ} (hW : 35 ≤ W n L) : 2 ≤ Pw n L :=
  (by norm_num : (2 : ℕ) ≤ 2 ^ 35).trans (Nat.pow_le_pow_right (by norm_num) hW)

theorem addP {n L : ℕ} (hW : 35 ≤ W n L) {x y a : ℕ} (hx : x ≤ Pw n L ^ a)
    (hy : y ≤ Pw n L ^ a) (h : a + 1 < 16) : x + y < 2 ^ (width n L) := by
  have hP2 : 2 ≤ Pw n L := lePw_of_pow hW
  have hxy : x + y ≤ Pw n L ^ a + Pw n L ^ a := Nat.add_le_add hx hy
  have h2 : Pw n L ^ a + Pw n L ^ a = 2 * Pw n L ^ a := by ring
  have hle : 2 * Pw n L ^ a ≤ Pw n L * Pw n L ^ a := Nat.mul_le_mul_right _ hP2
  have hp : Pw n L * Pw n L ^ a = Pw n L ^ (a + 1) := by rw [pow_succ]; ring
  rw [h2] at hxy
  exact lt_of_le_of_lt (hxy.trans (hle.trans_eq hp)) (pw_pow_lt_width h (by omega))

theorem constP {n L : ℕ} (hW : 35 ≤ W n L) {c : ℕ} (hc : c ≤ 2 ^ 35) :
    c < 2 ^ (width n L) :=
  lt_of_le_of_lt (const_le_pw hc hW) (pw_pow_lt_width (by norm_num) (by omega))

/-- The word fits needed by the `(V)`/`(UM)` program: all loop invariants,
per-letter intermediate products, and the two squared-comparison cross
products fit in one word of `width n L` bits. -/
structure VumFits (n L u : ℕ) (r : Fin n → DNARead L) (g : DNARead L) : Prop where
  hW : 35 ≤ W n L
  hlt : ∀ k : ℕ, k < 16 → Pw n L ^ k < 2 ^ (width n L)
  hw1 : 1 < 2 ^ (width n L)
  hsb4 : n * L + 4 + 4 ≤ 2 ^ (width n L)
  hqb4 : n * L + 8 + 4 ≤ 2 ^ (width n L)
  hs : ∀ a : DNA, letterSum r a < 2 ^ (width n L)
  hq : ∀ a : DNA, letterSqSum r a < 2 ^ (width n L)
  hc : ∀ a : DNA, readCount g a < 2 ^ (width n L)
  hnq : ∀ a : DNA, n * letterSqSum r a < 2 ^ (width n L)
  hP : ∀ a : DNA, 3600 * (n * letterSqSum r a) < 2 ^ (width n L)
  hss : ∀ a : DNA, letterSum r a * letterSum r a < 2 ^ (width n L)
  hM1 : ∀ a : DNA, 3600 * (letterSum r a * letterSum r a) < 2 ^ (width n L)
  hc112 : ∀ a : DNA, 112 * readCount g a < 2 ^ (width n L)
  hT : ∀ a : DNA, 112 * readCount g a + 59 * L < 2 ^ (width n L)
  hn2 : n * n < 2 ^ (width n L)
  hM2 : ∀ a : DNA, n * n * (112 * readCount g a + 59 * L) < 2 ^ (width n L)
  hM : ∀ a : DNA, 3600 * (letterSum r a * letterSum r a) +
      n * n * (112 * readCount g a + 59 * L) < 2 ^ (width n L)
  hdd : ∀ x : ℕ, x ≤ Pw n L ^ 6 → x * x < 2 ^ (width n L)
  hd5 : ∀ x : ℕ, x ≤ Pw n L ^ 6 → x * x * (5 * n) < 2 ^ (width n L)
  hA : ∀ a : DNA, 900 * letterSum r a < 2 ^ (width n L)
  h840n : 840 * n < 2 ^ (width n L)
  h840c : ∀ a : DNA, 840 * n * readCount g a < 2 ^ (width n L)
  h15n : 15 * n < 2 ^ (width n L)
  h15nL : 15 * n * L < 2 ^ (width n L)
  hB : ∀ a : DNA, 840 * n * readCount g a + 15 * n * L < 2 ^ (width n L)
  hdd4 : ∀ x : ℕ, x ≤ Pw n L ^ 4 → x * x < 2 ^ (width n L)
  hd2nl : ∀ x : ℕ, x ≤ Pw n L ^ 4 → x * x * (n * L) < 2 ^ (width n L)
  h5n : 5 * n < 2 ^ (width n L)
  h59L : 59 * L < 2 ^ (width n L)
  hNL : n * L < 2 ^ (width n L)
  h9L3v : 9 * L * L * L * (u + 2) < 2 ^ (width n L)
  hRHSv : 9 * L * L * L * (u + 2) * ((3600 * n * n) * (3600 * n * n)) < 2 ^ (width n L)
  hRHSu : 256 * (u + 3) * ((900 * (n * L)) * (900 * (n * L))) < 2 ^ (width n L)
  h256u3 : 256 * (u + 3) < 2 ^ (width n L)
  h900nL : 900 * (n * L) < 2 ^ (width n L)
  hDenUM : (900 * (n * L)) * (900 * (n * L)) < 2 ^ (width n L)
  hPle : ∀ a : DNA, 3600 * (n * letterSqSum r a) ≤ Pw n L ^ 4
  hMle : ∀ a : DNA, 3600 * (letterSum r a * letterSum r a) +
      n * n * (112 * readCount g a + 59 * L) ≤ Pw n L ^ 6
  hAle : ∀ a : DNA, 900 * letterSum r a ≤ Pw n L ^ 2
  hBle : ∀ a : DNA, 840 * n * readCount g a + 15 * n * L ≤ Pw n L ^ 4

set_option maxHeartbeats 800000 in
theorem vumFits_of_gate {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L)
    (hu : 3 ≤ u) (r : Fin n → DNARead L) (g : DNARead L) : VumFits n L u r g := by
  obtain ⟨hW35, _hn0, hnP, hLP, hnLP, _huP, _⟩ := gate_facts hgate hL hu
  have hlt : ∀ k : ℕ, k < 16 → Pw n L ^ k < 2 ^ (width n L) :=
    fun k hk => pw_pow_lt_width hk (by omega)
  have hP2 : 2 ≤ Pw n L := lePw_of_pow hW35
  have hP1 : 1 ≤ Pw n L := by omega
  have hnP1 : n ≤ Pw n L ^ 1 := hnP.trans_eq (pow_one _).symm
  have hLP1 : L ≤ Pw n L ^ 1 := hLP.trans_eq (pow_one _).symm
  have hnLP1 : n * L ≤ Pw n L ^ 1 := hnLP.trans_eq (pow_one _).symm
  have hPw12 : n * L + 12 ≤ Pw n L ^ 2 := by
    have h4 : 4 ≤ Pw n L := (by norm_num : (4 : ℕ) ≤ 2 ^ 35).trans
      (Nat.pow_le_pow_right (by norm_num) hW35)
    have h12 : 12 ≤ Pw n L := (by norm_num : (12 : ℕ) ≤ 2 ^ 35).trans
      (Nat.pow_le_pow_right (by norm_num) hW35)
    have h1 : n * L + 12 ≤ Pw n L + Pw n L := by omega
    calc n * L + 12 ≤ Pw n L + Pw n L := h1
      _ = Pw n L * 2 := by ring
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_left _ hP2
      _ = Pw n L ^ 2 := by ring
  have hs : ∀ a : DNA, letterSum r a ≤ Pw n L ^ 1 := fun a =>
    (letterSum_le r a).trans hnLP1
  have hq : ∀ a : DNA, letterSqSum r a ≤ Pw n L ^ 2 := by
    intro a
    have h2 : n * L * L ≤ Pw n L ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul hnLP hLP
    exact (letterSqSum_le r a).trans h2
  have hc : ∀ a : DNA, readCount g a ≤ Pw n L ^ 1 := fun a =>
    (readCount_le g a).trans hLP1
  have hnq : ∀ a : DNA, n * letterSqSum r a ≤ Pw n L ^ 3 := fun a =>
    (Nat.mul_le_mul hnP (hq a)).trans_eq (by ring)
  have hP : ∀ a : DNA, 3600 * (n * letterSqSum r a) ≤ Pw n L ^ 4 := fun a =>
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) (hnq a)).trans_eq (by ring)
  have hss : ∀ a : DNA, letterSum r a * letterSum r a ≤ Pw n L ^ 2 := fun a => by
    have h := Nat.mul_le_mul (hs a) (hs a)
    rw [pow_one] at h
    rw [pow_two]
    exact h
  have hM1 : ∀ a : DNA, 3600 * (letterSum r a * letterSum r a) ≤ Pw n L ^ 3 := fun a =>
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) (hss a)).trans_eq (by ring)
  have hc112 : ∀ a : DNA, 112 * readCount g a ≤ Pw n L ^ 2 := fun a =>
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) (hc a)).trans_eq (by ring)
  have h59 : 59 * L ≤ Pw n L ^ 2 :=
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) hLP).trans_eq (by ring)
  have hT : ∀ a : DNA, 112 * readCount g a + 59 * L ≤ Pw n L ^ 3 := fun a => by
    have h := Nat.add_le_add (hc112 a) h59
    have h2 : Pw n L ^ 2 + Pw n L ^ 2 ≤ Pw n L ^ 3 := by
      calc Pw n L ^ 2 + Pw n L ^ 2 = Pw n L ^ 2 * 2 := by ring
        _ ≤ Pw n L ^ 2 * Pw n L := Nat.mul_le_mul_left _ hP2
        _ = Pw n L ^ 3 := by ring
    exact h.trans h2
  have hn2 : n * n ≤ Pw n L ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul hnP hnP
  have hM2 : ∀ a : DNA, n * n * (112 * readCount g a + 59 * L) ≤ Pw n L ^ 5 := fun a =>
    (Nat.mul_le_mul hn2 (hT a)).trans_eq (by ring)
  have hM : ∀ a : DNA, 3600 * (letterSum r a * letterSum r a) +
      n * n * (112 * readCount g a + 59 * L) ≤ Pw n L ^ 6 := fun a => by
    have h := Nat.add_le_add (hM1 a) (hM2 a)
    have h2 : Pw n L ^ 3 + Pw n L ^ 5 ≤ Pw n L ^ 6 := by
      have h35 : Pw n L ^ 3 ≤ Pw n L ^ 5 := Nat.pow_le_pow_right hP1 (by norm_num)
      calc Pw n L ^ 3 + Pw n L ^ 5 ≤ Pw n L ^ 5 + Pw n L ^ 5 :=
            Nat.add_le_add_right h35 _
        _ = Pw n L ^ 5 * 2 := by ring
        _ ≤ Pw n L ^ 5 * Pw n L := Nat.mul_le_mul_left _ hP2
        _ = Pw n L ^ 6 := by ring
    exact h.trans h2
  have hA : ∀ a : DNA, 900 * letterSum r a ≤ Pw n L ^ 2 := fun a =>
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) (hs a)).trans_eq (by ring)
  have h840n : 840 * n ≤ Pw n L ^ 2 :=
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) hnP).trans_eq (by ring)
  have h840c : ∀ a : DNA, 840 * n * readCount g a ≤ Pw n L ^ 3 := fun a =>
    (Nat.mul_le_mul h840n (hc a)).trans_eq (by ring)
  have h15n : 15 * n ≤ Pw n L ^ 2 :=
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) hnP).trans_eq (by ring)
  have h15nL : 15 * n * L ≤ Pw n L ^ 3 :=
    (Nat.mul_le_mul h15n hLP).trans_eq (by ring)
  have hB : ∀ a : DNA, 840 * n * readCount g a + 15 * n * L ≤ Pw n L ^ 4 := fun a => by
    have h := Nat.add_le_add (h840c a) h15nL
    have h2 : Pw n L ^ 3 + Pw n L ^ 3 ≤ Pw n L ^ 4 := by
      calc Pw n L ^ 3 + Pw n L ^ 3 = Pw n L ^ 3 * 2 := by ring
        _ ≤ Pw n L ^ 3 * Pw n L := Nat.mul_le_mul_left _ hP2
        _ = Pw n L ^ 4 := by ring
    exact h.trans h2
  have h5n : 5 * n ≤ Pw n L ^ 2 :=
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) hnP).trans_eq (by ring)
  have h9L : 9 * L ≤ Pw n L ^ 2 :=
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) hLP).trans_eq (by ring)
  have h9L2 : 9 * L * L ≤ Pw n L ^ 3 :=
    (Nat.mul_le_mul h9L hLP).trans_eq (by ring)
  have h9L3 : 9 * L * L * L ≤ Pw n L ^ 4 :=
    (Nat.mul_le_mul h9L2 hLP).trans_eq (by ring)
  have hPwSq : Pw n L + Pw n L ≤ Pw n L ^ 2 := by
    calc Pw n L + Pw n L = Pw n L * 2 := by ring
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_left _ hP2
      _ = Pw n L ^ 2 := by ring
  have hvP : u + 2 ≤ Pw n L ^ 2 := by
    have h : u + 2 ≤ Pw n L + Pw n L := by omega
    exact h.trans hPwSq
  have h9L3v : 9 * L * L * L * (u + 2) ≤ Pw n L ^ 6 :=
    (Nat.mul_le_mul h9L3 hvP).trans_eq (by ring)
  have h3600n : 3600 * n ≤ Pw n L ^ 2 :=
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) hnP).trans_eq (by ring)
  have h3600n2 : 3600 * n * n ≤ Pw n L ^ 3 :=
    (Nat.mul_le_mul h3600n hnP).trans_eq (by ring)
  have hDenV : (3600 * n * n) * (3600 * n * n) ≤ Pw n L ^ 6 :=
    (Nat.mul_le_mul h3600n2 h3600n2).trans_eq (by ring)
  have hRHSv : 9 * L * L * L * (u + 2) * ((3600 * n * n) * (3600 * n * n)) ≤ Pw n L ^ 12 :=
    (Nat.mul_le_mul h9L3v hDenV).trans_eq (by ring)
  have hu3 : u + 3 ≤ Pw n L ^ 2 := by
    have h : u + 3 ≤ Pw n L + Pw n L := by omega
    exact h.trans hPwSq
  have h256u3 : 256 * (u + 3) ≤ Pw n L ^ 3 :=
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) hu3).trans_eq (by ring)
  have h900nL : 900 * (n * L) ≤ Pw n L ^ 2 :=
    (Nat.mul_le_mul (const_le_pw (by norm_num) hW35) hnLP).trans_eq (by ring)
  have hDenUM : (900 * (n * L)) * (900 * (n * L)) ≤ Pw n L ^ 4 :=
    (Nat.mul_le_mul h900nL h900nL).trans_eq (by ring)
  have hRHSu : 256 * (u + 3) * ((900 * (n * L)) * (900 * (n * L))) ≤ Pw n L ^ 7 :=
    (Nat.mul_le_mul h256u3 hDenUM).trans_eq (by ring)
  refine ⟨hW35, hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (by norm_num : (1 : ℕ) < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by norm_num) (by unfold width; omega))
  · exact (by omega : n * L + 4 + 4 ≤ n * L + 12).trans (hPw12.trans_lt (hlt 2 (by norm_num))).le
  · exact (hPw12.trans_lt (hlt 2 (by norm_num))).le
  · intro a; exact lt_of_le_of_lt (hs a) (hlt 1 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hq a) (hlt 2 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hc a) (hlt 1 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hnq a) (hlt 3 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hP a) (hlt 4 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hss a) (hlt 2 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hM1 a) (hlt 3 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hc112 a) (hlt 2 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hT a) (hlt 3 (by norm_num))
  · exact lt_of_le_of_lt hn2 (hlt 2 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hM2 a) (hlt 5 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hM a) (hlt 6 (by norm_num))
  · intro x hx
    exact mulP hW35 hx hx (by norm_num)
  · intro x hx
    have hxx : x * x ≤ Pw n L ^ 12 := mulPle hx hx
    have h14 : x * x * (5 * n) ≤ Pw n L ^ 14 :=
      (mulPle hxx h5n).trans_eq (by norm_num)
    exact lt_of_le_of_lt h14 (pw_pow_lt_width (by norm_num) (by omega))
  · intro a; exact lt_of_le_of_lt (hA a) (hlt 2 (by norm_num))
  · exact lt_of_le_of_lt h840n (hlt 2 (by norm_num))
  · intro a; exact lt_of_le_of_lt (h840c a) (hlt 3 (by norm_num))
  · exact lt_of_le_of_lt h15n (hlt 2 (by norm_num))
  · exact lt_of_le_of_lt h15nL (hlt 3 (by norm_num))
  · intro a; exact lt_of_le_of_lt (hB a) (hlt 4 (by norm_num))
  · intro x hx
    exact mulP hW35 hx hx (by norm_num)
  · intro x hx
    have hxx : x * x ≤ Pw n L ^ 8 := mulPle hx hx
    have h9 : x * x * (n * L) ≤ Pw n L ^ 9 :=
      (mulPle hxx hnLP1).trans_eq (by norm_num)
    exact lt_of_le_of_lt h9 (pw_pow_lt_width (by norm_num) (by omega))
  · exact lt_of_le_of_lt h5n (hlt 2 (by norm_num))
  · exact lt_of_le_of_lt h59 (hlt 2 (by norm_num))
  · exact lt_of_le_of_lt hnLP1 (hlt 1 (by norm_num))
  · exact lt_of_le_of_lt h9L3v (hlt 6 (by norm_num))
  · exact lt_of_le_of_lt hRHSv (hlt 12 (by norm_num))
  · exact lt_of_le_of_lt hRHSu (hlt 7 (by norm_num))
  · exact lt_of_le_of_lt h256u3 (hlt 3 (by norm_num))
  · exact lt_of_le_of_lt h900nL (hlt 2 (by norm_num))
  · exact lt_of_le_of_lt hDenUM (hlt 4 (by norm_num))
  · exact hP
  · exact hM
  · exact hA
  · exact hB

/-! ## 4. Instruction-level helpers -/

theorem imm_val {w : ℕ} (s : State w) (d : Reg) (k : ℕ) (hk : k < 2 ^ w) :
    regVal ((Instr.imm d k).exec s) d = k := by
  have h : regVal ((Instr.imm d k).exec s) d = (encode w k).val := at_put_same s d _
  rw [h]
  exact encode_exact w k hk

theorem load_val {w : ℕ} (s : State w) (d a : Reg) (α x : ℕ)
    (ha : regVal s a = α) (hm : s.mem (encode w α) = encode w x) (hx : x < 2 ^ w) :
    regVal ((Instr.load d a).exec s) d = x := by
  have h : regVal ((Instr.load d a).exec s) d = (s.mem (s.get a)).val := at_put_same s d _
  rw [h, get_of_regVal s a α ha (ha ▸ (s.get a).isLt), hm]
  exact encode_exact w x hx

theorem bin_add_val {w : ℕ} (s : State w) (d a b : Reg) (x y : ℕ)
    (ha : regVal s a = x) (hb : regVal s b = y) (h : x + y < 2 ^ w) :
    regVal ((Instr.bin .add d a b).exec s) d = x + y := by
  have h1 : regVal ((Instr.bin .add d a b).exec s) d = (Bin.add.eval (s.get a) (s.get b)).val :=
    at_put_same s d _
  rw [h1]
  show (CleanRAMArithmetic.add (s.get a) (s.get b)).val = _
  rw [add_exact _ _ (by change regVal s a + regVal s b < 2 ^ w; rw [ha, hb]; exact h)]
  change regVal s a + regVal s b = _
  rw [ha, hb]

theorem bin_mul_val {w : ℕ} (s : State w) (d a b : Reg) (x y : ℕ)
    (ha : regVal s a = x) (hb : regVal s b = y) (h : x * y < 2 ^ w) :
    regVal ((Instr.bin .mul d a b).exec s) d = x * y := by
  have h1 : regVal ((Instr.bin .mul d a b).exec s) d = (Bin.mul.eval (s.get a) (s.get b)).val :=
    at_put_same s d _
  rw [h1]
  show (CleanRAMArithmetic.mul (s.get a) (s.get b)).val = _
  rw [mul_exact _ _ (by change regVal s a * regVal s b < 2 ^ w; rw [ha, hb]; exact h)]
  change regVal s a * regVal s b = _
  rw [ha, hb]

theorem bin_sub_val {w : ℕ} (s : State w) (d a b : Reg) (x y : ℕ)
    (ha : regVal s a = x) (hb : regVal s b = y) :
    regVal ((Instr.bin .sub d a b).exec s) d = x - y := by
  have h1 : regVal ((Instr.bin .sub d a b).exec s) d = (Bin.sub.eval (s.get a) (s.get b)).val :=
    at_put_same s d _
  rw [h1]
  show (CleanRAMArithmetic.sub (s.get a) (s.get b)).val = _
  rw [sub_exact]
  change regVal s a - regVal s b = _
  rw [ha, hb]

theorem bin_lt_val {w : ℕ} (s : State w) (d a b : Reg) (x y : ℕ)
    (ha : regVal s a = x) (hb : regVal s b = y) (h1 : 1 < 2 ^ w) :
    regVal ((Instr.bin .lt d a b).exec s) d = (if x < y then 1 else 0) := by
  have h : regVal ((Instr.bin .lt d a b).exec s) d =
      (Bin.lt.eval (s.get a) (s.get b)).val := at_put_same s d _
  rw [h]
  show (encode w (if (s.get a).val < (s.get b).val then 1 else 0)).val = _
  rw [show (s.get a).val = x from ha, show (s.get b).val = y from hb]
  split_ifs with hlt
  · exact encode_exact w 1 h1
  · exact encode_exact w 0 (by positivity)

theorem bin_eq_val {w : ℕ} (s : State w) (d a b : Reg) (x y : ℕ)
    (ha : regVal s a = x) (hb : regVal s b = y) (h1 : 1 < 2 ^ w) :
    regVal ((Instr.bin .eq d a b).exec s) d = (if x = y then 1 else 0) := by
  have h : regVal ((Instr.bin .eq d a b).exec s) d =
      (Bin.eq.eval (s.get a) (s.get b)).val := at_put_same s d _
  rw [h]
  show (encode w (if s.get a = s.get b then 1 else 0)).val = _
  have ha' : (s.get a).val = x := ha
  have hb' : (s.get b).val = y := hb
  have hiff : s.get a = s.get b ↔ x = y := by
    constructor
    · intro he
      have hv := congrArg Fin.val he
      rw [ha', hb'] at hv
      exact hv
    · intro he
      exact Fin.ext (by rw [ha', hb', he])
  by_cases he : x = y
  · rw [ite_eq_left (hiff.mpr he), ite_eq_left he]
    exact encode_exact w 1 h1
  · rw [ite_eq_right (fun hc => he (hiff.mp hc)), ite_eq_right he]
    exact encode_exact w 0 (by positivity)

/-! ## 5. The read stage -/

theorem readStep_length : readStep.length = 7 := rfl

theorem readCode_runs {w : ℕ} (s : State w) (a : DNA) (sb qb cb : ℕ)
    (sums sqs cnt : DNA → ℕ)
    (hA2 : regVal s rA2 = a.val + 1) (hSb : regVal s rSumBase = sb)
    (hQb : regVal s rSqBase = qb) (hCb : regVal s rCntG = cb)
    (hOne : regVal s rOne = 1)
    (hsum : s.mem (encode w (sb + a.val)) = encode w (sums a))
    (hsq : s.mem (encode w (qb + a.val)) = encode w (sqs a))
    (hcnt : s.mem (encode w (cb + a.val)) = encode w (cnt a))
    (hsf : sums a < 2 ^ w) (hqf : sqs a < 2 ^ w) (hcf : cnt a < 2 ^ w)
    (hsb : sb + a.val < 2 ^ w) (hqb : qb + a.val < 2 ^ w) (hcb : cb + a.val < 2 ^ w) :
    ∃ t, Runs readCode s t 15 ∧ regVal t rA2 = a.val ∧ regVal t rS = sums a ∧
      regVal t rQ = sqs a ∧ regVal t rC = cnt a ∧ regVal t rOne = 1 ∧ t.mem = s.mem := by
  let a0 := (Instr.bin .sub rA2 rA2 rOne).exec s
  let a1 := (Instr.bin .add rAdr2 rSumBase rA2).exec a0
  let a2 := (Instr.load rS rAdr2).exec a1
  let a3 := (Instr.bin .add rAdr2 rSqBase rA2).exec a2
  let a4 := (Instr.load rQ rAdr2).exec a3
  let a5 := (Instr.bin .add rAdr2 rCntG rA2).exec a4
  let a6 := (Instr.load rC rAdr2).exec a5
  have hbody : Runs readCode s a6 15 := by
    have h := block_runs readStep s
    have he : execBlock readStep s = a6 := rfl
    rw [he] at h
    rwa [readStep_length] at h
  have p0A2 : regVal a0 rA2 = a.val := by
    have h := bin_sub_val s rA2 rA2 rOne (a.val + 1) 1 hA2 hOne
    rw [h]
    omega
  have q0One : regVal a0 rOne = 1 := by simpa [a0, Instr.exec, at_put_other] using hOne
  have q0Sb : regVal a0 rSumBase = sb := by simpa [a0, Instr.exec, at_put_other] using hSb
  have q0Qb : regVal a0 rSqBase = qb := by simpa [a0, Instr.exec, at_put_other] using hQb
  have q0Cb : regVal a0 rCntG = cb := by simpa [a0, Instr.exec, at_put_other] using hCb
  have p1Adr : regVal a1 rAdr2 = sb + a.val := by
    have h := bin_add_val a0 rAdr2 rSumBase rA2 sb a.val q0Sb p0A2 hsb
    rw [h]
  have q1A2 : regVal a1 rA2 = a.val := by simpa [a1, Instr.exec, at_put_other] using p0A2
  have q1One : regVal a1 rOne = 1 := by simpa [a1, Instr.exec, at_put_other] using q0One
  have q1Qb : regVal a1 rSqBase = qb := by simpa [a1, Instr.exec, at_put_other] using q0Qb
  have q1Cb : regVal a1 rCntG = cb := by simpa [a1, Instr.exec, at_put_other] using q0Cb
  have p2S : regVal a2 rS = sums a :=
    load_val a1 rS rAdr2 (sb + a.val) (sums a) p1Adr hsum hsf
  have q2Adr : regVal a2 rAdr2 = sb + a.val := by simpa [a2, Instr.exec, at_put_other] using p1Adr
  have q2A2 : regVal a2 rA2 = a.val := by simpa [a2, Instr.exec, at_put_other] using q1A2
  have q2One : regVal a2 rOne = 1 := by simpa [a2, Instr.exec, at_put_other] using q1One
  have q2Qb : regVal a2 rSqBase = qb := by simpa [a2, Instr.exec, at_put_other] using q1Qb
  have q2Cb : regVal a2 rCntG = cb := by simpa [a2, Instr.exec, at_put_other] using q1Cb
  have p3Adr : regVal a3 rAdr2 = qb + a.val := by
    have h := bin_add_val a2 rAdr2 rSqBase rA2 qb a.val q2Qb q2A2 hqb
    rw [h]
  have q3S : regVal a3 rS = sums a := by simpa [a3, Instr.exec, at_put_other] using p2S
  have q3A2 : regVal a3 rA2 = a.val := by simpa [a3, Instr.exec, at_put_other] using q2A2
  have q3One : regVal a3 rOne = 1 := by simpa [a3, Instr.exec, at_put_other] using q2One
  have q3Cb : regVal a3 rCntG = cb := by simpa [a3, Instr.exec, at_put_other] using q2Cb
  have p4Q : regVal a4 rQ = sqs a :=
    load_val a3 rQ rAdr2 (qb + a.val) (sqs a) p3Adr hsq hqf
  have q4Adr : regVal a4 rAdr2 = qb + a.val := by simpa [a4, Instr.exec, at_put_other] using p3Adr
  have q4S : regVal a4 rS = sums a := by simpa [a4, Instr.exec, at_put_other] using q3S
  have q4A2 : regVal a4 rA2 = a.val := by simpa [a4, Instr.exec, at_put_other] using q3A2
  have q4One : regVal a4 rOne = 1 := by simpa [a4, Instr.exec, at_put_other] using q3One
  have q4Cb : regVal a4 rCntG = cb := by simpa [a4, Instr.exec, at_put_other] using q3Cb
  have p5Adr : regVal a5 rAdr2 = cb + a.val := by
    have h := bin_add_val a4 rAdr2 rCntG rA2 cb a.val q4Cb q4A2 hcb
    rw [h]
  have q5Q : regVal a5 rQ = sqs a := by simpa [a5, Instr.exec, at_put_other] using p4Q
  have q5S : regVal a5 rS = sums a := by simpa [a5, Instr.exec, at_put_other] using q4S
  have q5A2 : regVal a5 rA2 = a.val := by simpa [a5, Instr.exec, at_put_other] using q4A2
  have q5One : regVal a5 rOne = 1 := by simpa [a5, Instr.exec, at_put_other] using q4One
  have p6C : regVal a6 rC = cnt a :=
    load_val a5 rC rAdr2 (cb + a.val) (cnt a) p5Adr hcnt hcf
  have q6Q : regVal a6 rQ = sqs a := by simpa [a6, Instr.exec, at_put_other] using q5Q
  have q6S : regVal a6 rS = sums a := by simpa [a6, Instr.exec, at_put_other] using q5S
  have q6A2 : regVal a6 rA2 = a.val := by simpa [a6, Instr.exec, at_put_other] using q5A2
  have q6One : regVal a6 rOne = 1 := by simpa [a6, Instr.exec, at_put_other] using q5One
  exact ⟨a6, hbody, q6A2, q6S, q6Q, p6C, q6One, rfl⟩

/-! ## 6. Arithmetic bridges -/

theorem natAbs_sub_add (P M : ℕ) : (((P : ℤ) - M).natAbs) = (P - M) + (M - P) := by
  rcases le_total M P with h | h
  · have hz : (P : ℤ) - M = ((P - M : ℕ) : ℤ) := by
      rw [Nat.cast_sub h]
    rw [hz]
    simp [Int.natAbs_natCast, Nat.sub_eq_zero_of_le h]
  · have hz : (P : ℤ) - M = -(((M - P : ℕ)) : ℤ) := by
      rw [show ((M - P : ℕ) : ℤ) = (M : ℤ) - P by rw [Nat.cast_sub h]]
      ring
    rw [hz]
    simp [Int.natAbs_neg, Int.natAbs_natCast, Nat.sub_eq_zero_of_le h]

theorem int_sq_natAbs (z : ℤ) : z ^ 2 = ((z.natAbs : ℕ) : ℤ) ^ 2 :=
  (Int.natAbs_eq_iff_sq_eq (a := z) (b := ((z.natAbs : ℕ) : ℤ))).mp
    (by rw [Int.natAbs_natCast])

theorem bit_or (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
    x + y * (1 - x) = if x = 1 ∨ y = 1 then 1 else 0 := by
  interval_cases x <;> interval_cases y <;> rfl

theorem or_bit (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
    (if 0 < x + y then (1 : ℕ) else 0) = x + y * (1 - x) := by
  interval_cases x <;> interval_cases y <;> rfl

theorem le_bit (x y : ℕ) :
    (if x < y then 1 else 0) + (if x = y then 1 else 0) = if x ≤ y then 1 else 0 := by
  split_ifs <;> omega

/-- If the integer numerator and the cross products of the `(V)` comparison are
`P - M` and the word-level values, the 0/1 word `le + sq * (1 - le)` is the
indicator of `varOK`. -/
theorem vbit_eq {L n : ℕ} (hn : 0 < n) (v : ℕ) (g : DNARead L) (r : Fin n → DNARead L)
    (a : DNA) {P M lhs Rv le sq : ℕ}
    (hnum : (varDiff hn g r a).num = (P : ℤ) - M)
    (hlhs : (lhs : ℤ) = (varDiff hn g r a).num ^ 2 * (tauVSq L n v hn).den)
    (hRv : (Rv : ℤ) = (tauVSq L n v hn).num * (varDiff hn g r a).den ^ 2)
    (hle : le = (if P < M then 1 else 0) + (if P = M then 1 else 0))
    (hsq : sq = (if lhs < Rv then 1 else 0) + (if lhs = Rv then 1 else 0)) :
    le + sq * (1 - le) = (if varOK hn v g r a then 1 else 0) := by
  have hleEq : le = if P ≤ M then 1 else 0 := by
    rw [hle]; exact le_bit P M
  have hsqEq : sq = if lhs ≤ Rv then 1 else 0 := by
    rw [hsq]; exact le_bit lhs Rv
  have hcross : lhs ≤ Rv ↔ (varDiff hn g r a).sqLe (tauVSq L n v hn) = true := by
    unfold Frac.sqLe
    rw [decide_eq_true_eq]
    constructor
    · intro h; rw [← hlhs, ← hRv]; exact_mod_cast h
    · intro h; rw [← hlhs, ← hRv] at h; exact_mod_cast h
  have hzero : (varDiff hn g r a).leZero = true ↔ P ≤ M := by
    unfold Frac.leZero
    rw [decide_eq_true_eq]
    constructor
    · intro h; rw [hnum] at h; omega
    · intro h; rw [hnum]; omega
  have hbool : (varDiff hn g r a).leSqrt (tauVSq L n v hn) = true ↔ P ≤ M ∨ lhs ≤ Rv := by
    rw [Frac.leSqrt, Bool.or_eq_true, hzero, hcross]
  have hle1 : le ≤ 1 := by rw [hleEq]; split <;> omega
  have hsq1 : sq ≤ 1 := by rw [hsqEq]; split <;> omega
  rw [bit_or le sq hle1 hsq1]
  have hbits_iff : (le = 1 ∨ sq = 1) ↔ P ≤ M ∨ lhs ≤ Rv := by
    rw [hleEq, hsqEq]
    constructor
    · rintro (h | h)
      · split_ifs at h
        omega
      · split_ifs at h
        omega
    · rintro (h | h)
      · exact Or.inl (by rw [ite_eq_left h])
      · exact Or.inr (by rw [ite_eq_left h])
  unfold varOK
  by_cases hcase : P ≤ M ∨ lhs ≤ Rv
  · rw [ite_eq_left (hbits_iff.mpr hcase), ite_eq_left (hbool.mpr hcase)]
  · rw [ite_eq_right (fun hc => hcase (hbits_iff.mp hc)),
      ite_eq_right (fun hc => hcase (hbool.mp hc))]

theorem vCode_preserves {r : Reg} (h1 : r ≠ rP) (h2 : r ≠ rT1) (h3 : r ≠ rM)
    (h4 : r ≠ rT2) (h5 : r ≠ rD) : preserves r vCode := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply preserves_block
    intro i hi
    simp only [vStep1, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp only [preservesInstr] <;> first | exact h1 | exact h2 | exact h3
  · apply preserves_block
    intro i hi
    simp only [vStep2, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [preservesInstr] <;> first | exact h1 | exact h2 | exact h3 | exact h4
  · apply preserves_block
    intro i hi
    simp only [vStep3, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [preservesInstr] <;> first | exact h1 | exact h2 | exact h4 | exact h5
  · apply preserves_block
    intro i hi
    simp only [vStep4, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [preservesInstr] <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

theorem bit_add_lt {w : ℕ} (hw : 2 < 2 ^ w) (p q : Prop) [Decidable p] [Decidable q] :
    (if p then 1 else 0) + (if q then 1 else 0) < 2 ^ w := by
  have h1 : (if p then (1 : ℕ) else 0) ≤ 1 := by split_ifs <;> omega
  have h2 : (if q then (1 : ℕ) else 0) ≤ 1 := by split_ifs <;> omega
  omega

theorem vSeg1_preserves {r : Reg} (h1 : r ≠ rP) (h2 : r ≠ rT1) (h3 : r ≠ rM) :
    preserves r vSeg1 := by
  apply preserves_block
  intro i hi
  simp only [vStep1, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
    simp only [preservesInstr] <;> first | exact h1 | exact h2 | exact h3

theorem vSeg2_preserves {r : Reg} (h1 : r ≠ rT2) (h2 : r ≠ rT1) (h3 : r ≠ rM) :
    preserves r vSeg2 := by
  apply preserves_block
  intro i hi
  simp only [vStep2, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [preservesInstr] <;> first | exact h1 | exact h2 | exact h3

theorem vSeg3_preserves {r : Reg} (h1 : r ≠ rT1) (h2 : r ≠ rT2) (h3 : r ≠ rD) :
    preserves r vSeg3 := by
  apply preserves_block
  intro i hi
  simp only [vStep3, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [preservesInstr] <;> first | exact h1 | exact h2 | exact h3

theorem vSeg4_preserves {r : Reg} (h1 : r ≠ rD) (h2 : r ≠ rT2) (h3 : r ≠ rM)
    (h4 : r ≠ rP) (h5 : r ≠ rT1) : preserves r vSeg4 := by
  apply preserves_block
  intro i hi
  simp only [vStep4, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [preservesInstr] <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

/-! ## 7. Cast bridges with the statistic values kept as atoms

The q10 attempt expanded `P`, `M`, `D` and `Rv` before `ring`, which made the
final bridge exceed 1.6M heartbeats.  Here the word-level values are opaque
atoms: each cast identity is a separate small lemma, and `vCastBridge`
only assembles them through `vbit_eq`. -/

theorem const_lt_width {n L c : ℕ} (hW : 35 ≤ W n L) (hc : c ≤ 2 ^ 35) :
    c < 2 ^ (width n L) :=
  lt_of_le_of_lt (const_le_pw hc hW) (pw_pow_lt_width (by norm_num) (by omega))

theorem two_lt_width {n L : ℕ} (hW : 35 ≤ W n L) : 2 < 2 ^ (width n L) := by
  have h1 : (2 : ℕ) ≤ Pw n L := lePw_of_pow hW
  have h2 : Pw n L ^ 1 < 2 ^ (width n L) :=
    pw_pow_lt_width (a := 1) (by norm_num) (by omega)
  have h2' : Pw n L < 2 ^ (width n L) := by simpa using h2
  exact lt_of_le_of_lt h1 h2'

/-- The `(V)` numerator in the word-level atoms
`P = 3600 n q`, `M = 3600 s^2 + n^2 (112 c + 59 L)`. -/
theorem varDiff_num_eq {L n : ℕ} (hn : 0 < n) (g : DNARead L) (r : Fin n → DNARead L)
    (a : DNA) {P M : ℕ} (hP : P = 3600 * (n * letterSqSum r a))
    (hM : M = 3600 * (letterSum r a * letterSum r a) +
      n * n * (112 * readCount g a + 59 * L)) :
    (varDiff hn g r a).num = (P : ℤ) - M := by
  rw [hP, hM]
  unfold varDiff
  push_cast
  ring

theorem varDiff_den_eq {L n : ℕ} (hn : 0 < n) (g : DNARead L) (r : Fin n → DNARead L)
    (a : DNA) : (varDiff hn g r a).den = 3600 * n ^ 2 := rfl

/-- Left cross product of `(V)`: `D^2 * 5n` is `num^2 * tauVSq.den` once
`D` is the absolute value of the integer numerator. -/
theorem v_lhs_eq {L n : ℕ} (hn : 0 < n) (v : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) {D : ℕ}
    (hD : (D : ℤ) = ((varDiff hn g r a).num).natAbs) :
    ((D ^ 2 * (5 * n) : ℕ) : ℤ) =
      (varDiff hn g r a).num ^ 2 * (tauVSq L n v hn).den := by
  have hden : (tauVSq L n v hn).den = 5 * n := rfl
  have hsq : (D : ℤ) ^ 2 = (varDiff hn g r a).num ^ 2 := by
    rw [hD, ← int_sq_natAbs]
  calc ((D ^ 2 * (5 * n) : ℕ) : ℤ) = (D : ℤ) ^ 2 * ((5 * n : ℕ) : ℤ) := by
        push_cast; ring
    _ = (varDiff hn g r a).num ^ 2 * (tauVSq L n v hn).den := by rw [hsq, ← hden]

/-- Right cross product of `(V)`: the word-level right side is
`tauVSq.num * varDiff.den^2`. -/
theorem v_rhs_eq {L n : ℕ} (hn : 0 < n) (v : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) {Rv : ℕ}
    (hRv : Rv = 9 * L ^ 3 * v * (3600 * n ^ 2) ^ 2) :
    (Rv : ℤ) = (tauVSq L n v hn).num * (varDiff hn g r a).den ^ 2 := by
  rw [hRv]
  unfold tauVSq varDiff
  push_cast
  ring

/-- The `(V)` bit as computed by `vCode` equals the exact decision
`varOK`, with `P`, `M`, `D`, `Rv` as atoms. -/
theorem vCastBridge {L n : ℕ} (hn : 0 < n) (v : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) {P M D Rv le sq : ℕ}
    (hP : P = 3600 * (n * letterSqSum r a))
    (hM : M = 3600 * (letterSum r a * letterSum r a) +
      n * n * (112 * readCount g a + 59 * L))
    (hD : D = (P - M) + (M - P))
    (hRv : Rv = 9 * L ^ 3 * v * (3600 * n ^ 2) ^ 2)
    (hle : le = (if P < M then 1 else 0) + (if P = M then 1 else 0))
    (hsq : sq = (if D ^ 2 * (5 * n) < Rv then 1 else 0) +
      (if D ^ 2 * (5 * n) = Rv then 1 else 0)) :
    le + sq * (1 - le) = (if varOK hn v g r a then 1 else 0) := by
  have hnum : (varDiff hn g r a).num = (P : ℤ) - M := varDiff_num_eq hn g r a hP hM
  have hD' : (D : ℤ) = ((varDiff hn g r a).num).natAbs := by
    rw [hnum, natAbs_sub_add, ← hD]
  exact vbit_eq hn v g r a hnum (v_lhs_eq hn v g r a hD') (v_rhs_eq hn v g r a hRv) hle hsq

/-! ## 8. Segment `Runs` derivations for `(V)` -/

set_option maxHeartbeats 400000 in
theorem vSeg1_runs {w n : ℕ} (s : State w) (s0 q : ℕ)
    (hN : regVal s rN = n) (hS : regVal s rS = s0) (hQ : regVal s rQ = q)
    (h3600 : 3600 < 2 ^ w) (hnq : n * q < 2 ^ w)
    (hP : 3600 * (n * q) < 2 ^ w) (hss : s0 * s0 < 2 ^ w)
    (hM1 : 3600 * (s0 * s0) < 2 ^ w) :
    ∃ t, Runs vSeg1 s t 11 ∧ regVal t rP = 3600 * (n * q) ∧
      regVal t rM = 3600 * (s0 * s0) ∧ regVal t rT1 = 3600 ∧ t.mem = s.mem ∧
      (∀ rr, rr ≠ rP → rr ≠ rT1 → rr ≠ rM → regVal t rr = regVal s rr) := by
  let a0 := (Instr.bin .mul rP rN rQ).exec s
  let a1 := (Instr.imm rT1 3600).exec a0
  let a2 := (Instr.bin .mul rP rT1 rP).exec a1
  let a3 := (Instr.bin .mul rM rS rS).exec a2
  let a4 := (Instr.bin .mul rM rT1 rM).exec a3
  have hbody : Runs vSeg1 s a4 11 := by
    have h := block_runs vStep1 s
    have he : execBlock vStep1 s = a4 := rfl
    rw [he] at h
    have hl : vStep1.length = 5 := rfl
    rw [hl] at h
    exact h
  have p0P : regVal a0 rP = n * q := bin_mul_val s rP rN rQ n q hN hQ hnq
  have p0S : regVal a0 rS = s0 := by simpa [a0, Instr.exec, at_put_other] using hS
  have p1T1 : regVal a1 rT1 = 3600 := imm_val a0 rT1 3600 h3600
  have p1P : regVal a1 rP = n * q := by simpa [a1, Instr.exec, at_put_other] using p0P
  have p2P : regVal a2 rP = 3600 * (n * q) :=
    bin_mul_val a1 rP rT1 rP 3600 (n * q) p1T1 p1P hP
  have p2S : regVal a2 rS = s0 := by
    have h : regVal a1 rS = s0 := by simpa [a1, Instr.exec, at_put_other] using p0S
    simpa [a2, Instr.exec, at_put_other] using h
  have p3M : regVal a3 rM = s0 * s0 := bin_mul_val a2 rM rS rS s0 s0 p2S p2S hss
  have p2T1 : regVal a2 rT1 = 3600 := by simpa [a2, Instr.exec, at_put_other] using p1T1
  have p3T1 : regVal a3 rT1 = 3600 := by simpa [a3, Instr.exec, at_put_other] using p2T1
  have p4M : regVal a4 rM = 3600 * (s0 * s0) :=
    bin_mul_val a3 rM rT1 rM 3600 (s0 * s0) p3T1 p3M hM1
  have p3P : regVal a3 rP = 3600 * (n * q) := by simpa [a3, Instr.exec, at_put_other] using p2P
  have p4P : regVal a4 rP = 3600 * (n * q) := by simpa [a4, Instr.exec, at_put_other] using p3P
  have p4T1 : regVal a4 rT1 = 3600 := by simpa [a4, Instr.exec, at_put_other] using p3T1
  exact ⟨a4, hbody, p4P, p4M, p4T1, rfl,
    fun rr h1 h2 h3 => regVal_of_preserves hbody (vSeg1_preserves h1 h2 h3)⟩

set_option maxHeartbeats 400000 in
theorem vSeg2_runs {w n L : ℕ} (s : State w) (c m0 : ℕ)
    (hC : regVal s rC = c) (h59 : regVal s r59L = 59 * L) (hN : regVal s rN = n)
    (hM : regVal s rM = m0)
    (h112w : 112 < 2 ^ w) (h112c : 112 * c < 2 ^ w)
    (hT : 112 * c + 59 * L < 2 ^ w) (hn2 : n * n < 2 ^ w)
    (hM2 : n * n * (112 * c + 59 * L) < 2 ^ w)
    (hMfin : m0 + n * n * (112 * c + 59 * L) < 2 ^ w) :
    ∃ t, Runs vSeg2 s t 13 ∧
      regVal t rT2 = n * n * (112 * c + 59 * L) ∧ regVal t rT1 = n * n ∧
      regVal t rM = m0 + n * n * (112 * c + 59 * L) ∧ t.mem = s.mem ∧
      (∀ rr, rr ≠ rT2 → rr ≠ rT1 → rr ≠ rM → regVal t rr = regVal s rr) := by
  let b0 := (Instr.imm rT2 112).exec s
  let b1 := (Instr.bin .mul rT2 rT2 rC).exec b0
  let b2 := (Instr.bin .add rT2 rT2 r59L).exec b1
  let b3 := (Instr.bin .mul rT1 rN rN).exec b2
  let b4 := (Instr.bin .mul rT2 rT1 rT2).exec b3
  let b5 := (Instr.bin .add rM rM rT2).exec b4
  have hbody : Runs vSeg2 s b5 13 := by
    have h := block_runs vStep2 s
    have he : execBlock vStep2 s = b5 := rfl
    rw [he] at h
    have hl : vStep2.length = 6 := rfl
    rw [hl] at h
    exact h
  have p0T2 : regVal b0 rT2 = 112 := imm_val s rT2 112 h112w
  have p0C : regVal b0 rC = c := by simpa [b0, Instr.exec, at_put_other] using hC
  have p1T2 : regVal b1 rT2 = 112 * c := bin_mul_val b0 rT2 rT2 rC 112 c p0T2 p0C h112c
  have p1_59 : regVal b1 r59L = 59 * L := by
    have h : regVal b0 r59L = 59 * L := by simpa [b0, Instr.exec, at_put_other] using h59
    simpa [b1, Instr.exec, at_put_other] using h
  have p2T2 : regVal b2 rT2 = 112 * c + 59 * L :=
    bin_add_val b1 rT2 rT2 r59L (112 * c) (59 * L) p1T2 p1_59 hT
  have p2N : regVal b2 rN = n := by
    have h : regVal b1 rN = n := by
      have h0 : regVal b0 rN = n := by simpa [b0, Instr.exec, at_put_other] using hN
      simpa [b1, Instr.exec, at_put_other] using h0
    simpa [b2, Instr.exec, at_put_other] using h
  have p3T1 : regVal b3 rT1 = n * n := bin_mul_val b2 rT1 rN rN n n p2N p2N hn2
  have p3T2 : regVal b3 rT2 = 112 * c + 59 * L := by simpa [b3, Instr.exec, at_put_other] using p2T2
  have p4T2 : regVal b4 rT2 = n * n * (112 * c + 59 * L) :=
    bin_mul_val b3 rT2 rT1 rT2 (n * n) (112 * c + 59 * L) p3T1 p3T2 hM2
  have p2M : regVal b2 rM = m0 := by simpa [b2, b1, b0, Instr.exec, at_put_other] using hM
  have p4M : regVal b4 rM = m0 := by simpa [b4, b3, Instr.exec, at_put_other] using p2M
  have p5M : regVal b5 rM = m0 + n * n * (112 * c + 59 * L) :=
    bin_add_val b4 rM rM rT2 m0 (n * n * (112 * c + 59 * L)) p4M p4T2 hMfin
  have p4T1 : regVal b4 rT1 = n * n := by simpa [b4, Instr.exec, at_put_other] using p3T1
  have p5T1 : regVal b5 rT1 = n * n := by simpa [b5, Instr.exec, at_put_other] using p4T1
  have p5T2 : regVal b5 rT2 = n * n * (112 * c + 59 * L) := by
    simpa [b5, Instr.exec, at_put_other] using p4T2
  exact ⟨b5, hbody, p5T2, p5T1, p5M, rfl,
    fun rr h1 h2 h3 => regVal_of_preserves hbody (vSeg2_preserves h1 h2 h3)⟩

set_option maxHeartbeats 400000 in
theorem vSeg3_runs {w : ℕ} (s : State w) (P M : ℕ)
    (hP : regVal s rP = P) (hM : regVal s rM = M)
    (hw1 : 1 < 2 ^ w) (hw2 : 2 < 2 ^ w) (hPw : P < 2 ^ w) (hMw : M < 2 ^ w) :
    ∃ t, Runs vSeg3 s t 13 ∧
      regVal t rT1 = (if P < M then 1 else 0) + (if P = M then 1 else 0) ∧
      regVal t rT2 = M - P ∧ regVal t rD = (P - M) + (M - P) ∧
      regVal t rP = P ∧ regVal t rM = M ∧ t.mem = s.mem ∧
      (∀ rr, rr ≠ rT1 → rr ≠ rT2 → rr ≠ rD → regVal t rr = regVal s rr) := by
  let e0 := (Instr.bin .lt rT1 rP rM).exec s
  let e1 := (Instr.bin .eq rT2 rP rM).exec e0
  let e2 := (Instr.bin .add rT1 rT1 rT2).exec e1
  let e3 := (Instr.bin .sub rD rP rM).exec e2
  let e4 := (Instr.bin .sub rT2 rM rP).exec e3
  let e5 := (Instr.bin .add rD rD rT2).exec e4
  have hbody : Runs vSeg3 s e5 13 := by
    have h := block_runs vStep3 s
    have he : execBlock vStep3 s = e5 := rfl
    rw [he] at h
    have hl : vStep3.length = 6 := rfl
    rw [hl] at h
    exact h
  have p0T1 : regVal e0 rT1 = (if P < M then 1 else 0) := bin_lt_val s rT1 rP rM P M hP hM hw1
  have p1T1 : regVal e1 rT1 = (if P < M then 1 else 0) := by
    simpa [e1, Instr.exec, at_put_other] using p0T1
  have p0P : regVal e0 rP = P := by simpa [e0, Instr.exec, at_put_other] using hP
  have p0M : regVal e0 rM = M := by simpa [e0, Instr.exec, at_put_other] using hM
  have p1T2 : regVal e1 rT2 = (if P = M then 1 else 0) :=
    bin_eq_val e0 rT2 rP rM P M p0P p0M hw1
  have p2T1 : regVal e2 rT1 = (if P < M then 1 else 0) + (if P = M then 1 else 0) :=
    bin_add_val e1 rT1 rT1 rT2 _ _ p1T1 p1T2 (bit_add_lt hw2 _ _)
  have p2P : regVal e2 rP = P := by
    simpa [e2, e1, e0, Instr.exec, at_put_other] using hP
  have p2M : regVal e2 rM = M := by
    simpa [e2, e1, e0, Instr.exec, at_put_other] using hM
  have p3D : regVal e3 rD = P - M := bin_sub_val e2 rD rP rM P M p2P p2M
  have p2T2 : regVal e2 rT2 = (if P = M then 1 else 0) := by
    simpa [e2, Instr.exec, at_put_other] using p1T2
  have p3T2 : regVal e3 rT2 = (if P = M then 1 else 0) := by
    simpa [e3, Instr.exec, at_put_other] using p2T2
  have p3P : regVal e3 rP = P := by simpa [e3, Instr.exec, at_put_other] using p2P
  have p3M : regVal e3 rM = M := by simpa [e3, Instr.exec, at_put_other] using p2M
  have p4T2 : regVal e4 rT2 = M - P := bin_sub_val e3 rT2 rM rP M P p3M p3P
  have p4D : regVal e4 rD = P - M := by simpa [e4, Instr.exec, at_put_other] using p3D
  have p5D : regVal e5 rD = (P - M) + (M - P) :=
    bin_add_val e4 rD rD rT2 (P - M) (M - P) p4D p4T2 (by omega)
  have p5T1 : regVal e5 rT1 = (if P < M then 1 else 0) + (if P = M then 1 else 0) := by
    simpa [e5, e4, e3, Instr.exec, at_put_other] using p2T1
  have p5T2 : regVal e5 rT2 = M - P := by simpa [e5, Instr.exec, at_put_other] using p4T2
  have p5P : regVal e5 rP = P := by simpa [e5, e4, e3, Instr.exec, at_put_other] using p2P
  have p5M : regVal e5 rM = M := by simpa [e5, e4, e3, Instr.exec, at_put_other] using p2M
  exact ⟨e5, hbody, p5T1, p5T2, p5D, p5P, p5M, rfl,
    fun rr h1 h2 h3 => regVal_of_preserves hbody (vSeg3_preserves h1 h2 h3)⟩

set_option maxHeartbeats 400000 in
theorem vSeg4_runs {w : ℕ} (s : State w) (D b5 rv le : ℕ)
    (hD : regVal s rD = D) (h5N : regVal s r5N = b5) (hRHS : regVal s rRHSv = rv)
    (hT1 : regVal s rT1 = le)
    (hDD : D * D < 2 ^ w) (hD5 : D * D * b5 < 2 ^ w)
    (hw1 : 1 < 2 ^ w) (hw2 : 2 < 2 ^ w) (hle1 : le ≤ 1) :
    ∃ t sq, Runs vSeg4 s t 17 ∧ regVal t rD = D * D * b5 ∧
      sq = (if D * D * b5 < rv then 1 else 0) + (if D * D * b5 = rv then 1 else 0) ∧
      regVal t rM = (if D * D * b5 = rv then 1 else 0) ∧ regVal t rP = 0 ∧
      regVal t rT1 = (if 0 < le + sq then 1 else 0) ∧ t.mem = s.mem ∧
      (∀ rr, rr ≠ rD → rr ≠ rT2 → rr ≠ rM → rr ≠ rP → rr ≠ rT1 →
        regVal t rr = regVal s rr) := by
  let d0 := (Instr.bin .mul rD rD rD).exec s
  let d1 := (Instr.bin .mul rD rD r5N).exec d0
  let d2 := (Instr.bin .lt rT2 rD rRHSv).exec d1
  let d3 := (Instr.bin .eq rM rD rRHSv).exec d2
  let d4 := (Instr.bin .add rT2 rT2 rM).exec d3
  let d5 := (Instr.bin .sub rP rP rP).exec d4
  let d6 := (Instr.bin .add rT2 rT1 rT2).exec d5
  let d7 := (Instr.bin .lt rT1 rP rT2).exec d6
  let sq := (if D * D * b5 < rv then 1 else 0) + (if D * D * b5 = rv then 1 else 0)
  have hbody : Runs vSeg4 s d7 17 := by
    have h := block_runs vStep4 s
    have he : execBlock vStep4 s = d7 := rfl
    rw [he] at h
    have hl : vStep4.length = 8 := rfl
    rw [hl] at h
    exact h
  have p0D : regVal d0 rD = D * D := bin_mul_val s rD rD rD D D hD hD hDD
  have p0_5N : regVal d0 r5N = b5 := by simpa [d0, Instr.exec, at_put_other] using h5N
  have p1D : regVal d1 rD = D * D * b5 :=
    bin_mul_val d0 rD rD r5N (D * D) b5 p0D p0_5N hD5
  have p0RHS : regVal d0 rRHSv = rv := by simpa [d0, Instr.exec, at_put_other] using hRHS
  have p1RHS : regVal d1 rRHSv = rv := by simpa [d1, Instr.exec, at_put_other] using p0RHS
  have pd2 : regVal d2 rD = D * D * b5 := by simpa [d2, Instr.exec, at_put_other] using p1D
  have p2T2 : regVal d2 rT2 = (if D * D * b5 < rv then 1 else 0) :=
    bin_lt_val d1 rT2 rD rRHSv (D * D * b5) rv p1D p1RHS hw1
  have p2RHS : regVal d2 rRHSv = rv := by simpa [d2, Instr.exec, at_put_other] using p1RHS
  have p3M : regVal d3 rM = (if D * D * b5 = rv then 1 else 0) :=
    bin_eq_val d2 rM rD rRHSv (D * D * b5) rv pd2 p2RHS hw1
  have p3T2 : regVal d3 rT2 = (if D * D * b5 < rv then 1 else 0) := by
    simpa [d3, Instr.exec, at_put_other] using p2T2
  have p4T2 : regVal d4 rT2 = sq :=
    bin_add_val d3 rT2 rT2 rM _ _ p3T2 p3M (bit_add_lt hw2 _ _)
  have p4T1 : regVal d4 rT1 = le := by
    have h : regVal d1 rT1 = le := by simpa [d1, d0, Instr.exec, at_put_other] using hT1
    simpa [d4, d3, d2, Instr.exec, at_put_other] using h
  have p5P : regVal d5 rP = 0 := by
    have h := bin_sub_val d4 rP rP rP (regVal d4 rP) (regVal d4 rP) rfl rfl
    rw [h, Nat.sub_self]
  have p5T2 : regVal d5 rT2 = sq := by simpa [d5, Instr.exec, at_put_other] using p4T2
  have p5T1 : regVal d5 rT1 = le := by simpa [d5, Instr.exec, at_put_other] using p4T1
  have hsum : le + sq < 2 ^ w := by
    have hsq1 : sq ≤ 1 := by
      show (if D * D * b5 < rv then 1 else 0) + (if D * D * b5 = rv then 1 else 0) ≤ 1
      split_ifs <;> omega
    omega
  have p6T2 : regVal d6 rT2 = le + sq :=
    bin_add_val d5 rT2 rT1 rT2 le sq p5T1 p5T2 hsum
  have p6P : regVal d6 rP = 0 := by simpa [d6, Instr.exec, at_put_other] using p5P
  have p7T1 : regVal d7 rT1 = (if 0 < le + sq then 1 else 0) :=
    bin_lt_val d6 rT1 rP rT2 0 (le + sq) p6P p6T2 hw1
  exact ⟨d7, sq, hbody, p1D, rfl, p3M,
    by simpa [d7, d6, Instr.exec, at_put_other] using p5P, p7T1, rfl,
    fun rr h1 h2 h3 h4 h5 => regVal_of_preserves hbody (vSeg4_preserves h1 h2 h3 h4 h5)⟩

/-! ## 9. `vCode_runs` -/

set_option maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
theorem vCode_runs {L n u : ℕ} (s : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) (hn : 0 < n) (hfits : VumFits n L u r g)
    (hN : regVal s rN = n)
    (hS : regVal s rS = letterSum r a) (hQ : regVal s rQ = letterSqSum r a)
    (hC : regVal s rC = readCount g a)
    (h5N : regVal s r5N = 5 * n) (h59L : regVal s r59L = 59 * L)
    (hRHSv : regVal s rRHSv = 9 * L ^ 3 * (u + 2) * (3600 * n ^ 2) ^ 2) :
    ∃ t, Runs vCode s t 57 ∧
      regVal t rT1 = (if varOK hn (u + 2) g r a then 1 else 0) ∧
      (∀ rr, rr ≠ rP → rr ≠ rM → rr ≠ rD → rr ≠ rT1 → rr ≠ rT2 →
        regVal t rr = regVal s rr) ∧ t.mem = s.mem := by
  let P : ℕ := 3600 * (n * letterSqSum r a)
  let M : ℕ := 3600 * (letterSum r a * letterSum r a) +
    n * n * (112 * readCount g a + 59 * L)
  let D : ℕ := (P - M) + (M - P)
  let le : ℕ := (if P < M then 1 else 0) + (if P = M then 1 else 0)
  have hW : 35 ≤ W n L := hfits.hW
  have hw1 : 1 < 2 ^ (width n L) := hfits.hw1
  have hw2 : 2 < 2 ^ (width n L) := two_lt_width hW
  have h3600 : 3600 < 2 ^ (width n L) := const_lt_width hW (by norm_num)
  have h112 : 112 < 2 ^ (width n L) := const_lt_width hW (by norm_num)
  have hP6 : P ≤ Pw n L ^ 6 := by
    dsimp only [P]
    exact le_pw_of_le (by norm_num) (hfits.hPle a)
  have hM6 : M ≤ Pw n L ^ 6 := by
    dsimp only [M]
    exact hfits.hMle a
  obtain ⟨t1, hR1, hP1, hM1, hT1_1, hmem1, hfr1⟩ :=
    vSeg1_runs s (letterSum r a) (letterSqSum r a) hN hS hQ h3600 (hfits.hnq a)
      (hfits.hP a) (hfits.hss a) (hfits.hM1 a)
  have q1N : regVal t1 rN = n := (hfr1 rN (by decide) (by decide) (by decide)).trans hN
  have q1C : regVal t1 rC = readCount g a :=
    (hfr1 rC (by decide) (by decide) (by decide)).trans hC
  have q1_59 : regVal t1 r59L = 59 * L :=
    (hfr1 r59L (by decide) (by decide) (by decide)).trans h59L
  have q1_5N : regVal t1 r5N = 5 * n :=
    (hfr1 r5N (by decide) (by decide) (by decide)).trans h5N
  have q1RHS : regVal t1 rRHSv = 9 * L ^ 3 * (u + 2) * (3600 * n ^ 2) ^ 2 :=
    (hfr1 rRHSv (by decide) (by decide) (by decide)).trans hRHSv
  obtain ⟨t2, hR2, hT2_2, hT1_2, hM2', hmem2, hfr2⟩ :=
    vSeg2_runs t1 (readCount g a) (3600 * (letterSum r a * letterSum r a))
      q1C q1_59 q1N hM1 h112 (hfits.hc112 a) (hfits.hT a) hfits.hn2 (hfits.hM2 a)
      (hfits.hM a)
  have hP2 : regVal t2 rP = P :=
    (hfr2 rP (by decide) (by decide) (by decide)).trans hP1
  have hM2 : regVal t2 rM = M := hM2'
  obtain ⟨t3, hR3, hT1_3, hT2_3, hD3, hP3, hM3, hmem3, hfr3⟩ :=
    vSeg3_runs t2 P M hP2 hM2 hw1 hw2 (hfits.hP a) (hfits.hM a)
  have q3_5N : regVal t3 r5N = 5 * n :=
    (hfr3 r5N (by decide) (by decide) (by decide)).trans
      ((hfr2 r5N (by decide) (by decide) (by decide)).trans q1_5N)
  have q3RHS : regVal t3 rRHSv = 9 * L ^ 3 * (u + 2) * (3600 * n ^ 2) ^ 2 :=
    (hfr3 rRHSv (by decide) (by decide) (by decide)).trans
      ((hfr2 rRHSv (by decide) (by decide) (by decide)).trans q1RHS)
  have hDle : D ≤ Pw n L ^ 6 := by
    have h1 : P ≤ Pw n L ^ 6 := hP6
    have h2 : M ≤ Pw n L ^ 6 := hM6
    show (P - M) + (M - P) ≤ Pw n L ^ 6
    omega
  have hD5 : D * D * (5 * n) < 2 ^ (width n L) := hfits.hd5 D hDle
  have hle1 : le ≤ 1 := by
    show (if P < M then 1 else 0) + (if P = M then 1 else 0) ≤ 1
    split_ifs <;> omega
  obtain ⟨t4, sq, hR4, hDsq, hsq4, hM4, hP4, hT1_4, hmem4, hfr4⟩ :=
    vSeg4_runs t3 D (5 * n) (9 * L ^ 3 * (u + 2) * (3600 * n ^ 2) ^ 2) le
      hD3 q3_5N q3RHS hT1_3 (hfits.hdd D hDle) hD5 hw1 hw2 hle1
  have hRuns : Runs vCode s t4 57 := Runs.seq hR1 (Runs.seq hR2 (Runs.seq hR3 hR4))
  have hsq1 : sq ≤ 1 := by rw [hsq4]; split_ifs <;> omega
  have hT1val : regVal t4 rT1 = le + sq * (1 - le) := by
    rw [hT1_4]
    exact or_bit le sq hle1 hsq1
  have hsqB : sq = (if D ^ 2 * (5 * n) < 9 * L ^ 3 * (u + 2) * (3600 * n ^ 2) ^ 2 then 1 else 0) +
      (if D ^ 2 * (5 * n) = 9 * L ^ 3 * (u + 2) * (3600 * n ^ 2) ^ 2 then 1 else 0) := by
    rw [hsq4]
    simp only [pow_two]
  have hbridge : le + sq * (1 - le) = (if varOK hn (u + 2) g r a then 1 else 0) :=
    vCastBridge hn (u + 2) g r a rfl rfl rfl rfl rfl hsqB
  refine ⟨t4, hRuns, hT1val.trans hbridge, ?_,
    hmem4.trans (hmem3.trans (hmem2.trans hmem1))⟩
  intro rr h1 h2 h3 h4 h5
  exact (hfr4 rr h3 h5 h2 h1 h4).trans ((hfr3 rr h4 h5 h3).trans
    ((hfr2 rr h5 h4 h2).trans (hfr1 rr h1 h4 h2)))


/-! ## 10. Segment `Runs` derivations for `(UM)` -/

theorem umSeg1_preserves {r : Reg} (h1 : r ≠ rOKV) (h2 : r ≠ rT1) (h3 : r ≠ rP)
    (h4 : r ≠ rT2) (h5 : r ≠ rM) : preserves r umSeg1 := by
  apply preserves_block
  intro i hi
  simp only [umStep1, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [preservesInstr] <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

set_option maxHeartbeats 600000 in
theorem umSeg1_runs {w n L : ℕ} (s : State w) (s0 c o vb : ℕ)
    (hS : regVal s rS = s0) (hC : regVal s rC = c) (hN : regVal s rN = n)
    (hLr : regVal s rL = L) (hOKV : regVal s rOKV = o) (hT1 : regVal s rT1 = vb)
    (h900 : 900 < 2 ^ w) (h840 : 840 < 2 ^ w) (h15 : 15 < 2 ^ w)
    (hovb : o * vb < 2 ^ w) (hA : 900 * s0 < 2 ^ w) (h840n : 840 * n < 2 ^ w)
    (h840c : 840 * n * c < 2 ^ w) (h15n : 15 * n < 2 ^ w)
    (h15nL : 15 * n * L < 2 ^ w) (hB : 840 * n * c + 15 * n * L < 2 ^ w) :
    ∃ t, Runs umSeg1 s t 21 ∧ regVal t rOKV = o * vb ∧ regVal t rP = 900 * s0 ∧
      regVal t rT2 = 840 * n * c + 15 * n * L ∧ regVal t rM = 15 * n * L ∧
      t.mem = s.mem ∧
      (∀ rr, rr ≠ rOKV → rr ≠ rT1 → rr ≠ rP → rr ≠ rT2 → rr ≠ rM →
        regVal t rr = regVal s rr) := by
  let u0 := (Instr.bin .mul rOKV rOKV rT1).exec s
  let u1 := (Instr.imm rT1 900).exec u0
  let u2 := (Instr.bin .mul rP rT1 rS).exec u1
  let u3 := (Instr.imm rT2 840).exec u2
  let u4 := (Instr.bin .mul rT2 rT2 rN).exec u3
  let u5 := (Instr.bin .mul rT2 rT2 rC).exec u4
  let u6 := (Instr.imm rM 15).exec u5
  let u7 := (Instr.bin .mul rM rM rN).exec u6
  let u8 := (Instr.bin .mul rM rM rL).exec u7
  let u9 := (Instr.bin .add rT2 rT2 rM).exec u8
  have hbody : Runs umSeg1 s u9 21 := by
    have h := block_runs umStep1 s
    have he : execBlock umStep1 s = u9 := rfl
    rw [he] at h
    have hl : umStep1.length = 10 := rfl
    rw [hl] at h
    exact h
  have p0OKV : regVal u0 rOKV = o * vb := bin_mul_val s rOKV rOKV rT1 o vb hOKV hT1 hovb
  have p1T1 : regVal u1 rT1 = 900 := imm_val u0 rT1 900 h900
  have p1S : regVal u1 rS = s0 := by simpa [u1, u0, Instr.exec, at_put_other] using hS
  have p2P : regVal u2 rP = 900 * s0 := bin_mul_val u1 rP rT1 rS 900 s0 p1T1 p1S hA
  have p3T2 : regVal u3 rT2 = 840 := imm_val u2 rT2 840 h840
  have p2N : regVal u2 rN = n := by simpa [u2, u1, u0, Instr.exec, at_put_other] using hN
  have p3N : regVal u3 rN = n := by simpa [u3, Instr.exec, at_put_other] using p2N
  have p4T2 : regVal u4 rT2 = 840 * n := bin_mul_val u3 rT2 rT2 rN 840 n p3T2 p3N h840n
  have p4C : regVal u4 rC = c := by
    have h : regVal u0 rC = c := by simpa [u0, Instr.exec, at_put_other] using hC
    simpa [u4, u3, u2, u1, Instr.exec, at_put_other] using h
  have p5T2 : regVal u5 rT2 = 840 * n * c :=
    bin_mul_val u4 rT2 rT2 rC (840 * n) c p4T2 p4C h840c
  have p6M : regVal u6 rM = 15 := imm_val u5 rM 15 h15
  have p6N : regVal u6 rN = n := by simpa [u6, u5, u4, u3, u2, u1, u0, Instr.exec,
    at_put_other] using hN
  have p7M : regVal u7 rM = 15 * n := bin_mul_val u6 rM rM rN 15 n p6M p6N h15n
  have p7L : regVal u7 rL = L := by
    have h : regVal u5 rL = L := by simpa [u5, u4, u3, u2, u1, u0, Instr.exec,
      at_put_other] using hLr
    simpa [u7, u6, Instr.exec, at_put_other] using h
  have p8M : regVal u8 rM = 15 * n * L := bin_mul_val u7 rM rM rL (15 * n) L p7M p7L h15nL
  have p8T2 : regVal u8 rT2 = 840 * n * c := by
    have h : regVal u5 rT2 = 840 * n * c := p5T2
    simpa [u8, u7, u6, Instr.exec, at_put_other] using h
  have p9T2 : regVal u9 rT2 = 840 * n * c + 15 * n * L :=
    bin_add_val u8 rT2 rT2 rM (840 * n * c) (15 * n * L) p8T2 p8M hB
  have p2OKV : regVal u2 rOKV = o * vb := by
    simpa [u2, u1, Instr.exec, at_put_other] using p0OKV
  have p5OKV : regVal u5 rOKV = o * vb := by
    simpa [u5, u4, u3, Instr.exec, at_put_other] using p2OKV
  have p9OKV : regVal u9 rOKV = o * vb := by
    simpa [u9, u8, u7, u6, Instr.exec, at_put_other] using p5OKV
  have p5P : regVal u5 rP = 900 * s0 := by
    simpa [u5, u4, u3, Instr.exec, at_put_other] using p2P
  have p9P : regVal u9 rP = 900 * s0 := by
    simpa [u9, u8, u7, u6, Instr.exec, at_put_other] using p5P
  have p9M : regVal u9 rM = 15 * n * L := by
    simpa [u9, Instr.exec, at_put_other] using p8M
  exact ⟨u9, hbody, p9OKV, p9P, p9T2, p9M, rfl,
    fun rr h1 h2 h3 h4 h5 => regVal_of_preserves hbody (umSeg1_preserves h1 h2 h3 h4 h5)⟩


theorem umSeg2_preserves {r : Reg} (h1 : r ≠ rM) (h2 : r ≠ rD) (h3 : r ≠ rT1)
    (h4 : r ≠ rT2) (h5 : r ≠ rOKU) : preserves r umSeg2 := by
  apply preserves_block
  intro i hi
  simp only [umStep2, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [preservesInstr] <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

set_option maxHeartbeats 600000 in
theorem umSeg2_runs {w : ℕ} (s : State w) (A B nL Ru ou : ℕ)
    (hP : regVal s rP = A) (hT2 : regVal s rT2 = B)
    (hNL : regVal s rNL = nL) (hRHS : regVal s rRHSu = Ru)
    (hOKU : regVal s rOKU = ou)
    (hAw : A < 2 ^ w) (hBw : B < 2 ^ w)
    (hdd : ((A - B) + (B - A)) * ((A - B) + (B - A)) < 2 ^ w)
    (hdnl : ((A - B) + (B - A)) * ((A - B) + (B - A)) * nL < 2 ^ w)
    (hw1 : 1 < 2 ^ w) (hw2 : 2 < 2 ^ w) (hou : ou ≤ 1) :
    ∃ t umb, Runs umSeg2 s t 19 ∧
      umb = (if ((A - B) + (B - A)) * ((A - B) + (B - A)) * nL < Ru then 1 else 0) +
        (if ((A - B) + (B - A)) * ((A - B) + (B - A)) * nL = Ru then 1 else 0) ∧
      regVal t rOKU = ou * umb ∧
      regVal t rM = ((A - B) + (B - A)) * ((A - B) + (B - A)) * nL ∧
      regVal t rT2 =
        (if ((A - B) + (B - A)) * ((A - B) + (B - A)) * nL = Ru then 1 else 0) ∧
      regVal t rT1 = umb ∧ t.mem = s.mem ∧
      (∀ rr, rr ≠ rM → rr ≠ rD → rr ≠ rT1 → rr ≠ rT2 → rr ≠ rOKU →
        regVal t rr = regVal s rr) := by
  let w0 := (Instr.bin .sub rM rP rT2).exec s
  let w1 := (Instr.bin .sub rD rT2 rP).exec w0
  let w2 := (Instr.bin .add rM rM rD).exec w1
  let w3 := (Instr.bin .mul rM rM rM).exec w2
  let w4 := (Instr.bin .mul rM rM rNL).exec w3
  let w5 := (Instr.bin .lt rT1 rM rRHSu).exec w4
  let w6 := (Instr.bin .eq rT2 rM rRHSu).exec w5
  let w7 := (Instr.bin .add rT1 rT1 rT2).exec w6
  let w8 := (Instr.bin .mul rOKU rOKU rT1).exec w7
  let umb : ℕ := (if ((A - B) + (B - A)) * ((A - B) + (B - A)) * nL < Ru then 1 else 0) +
    (if ((A - B) + (B - A)) * ((A - B) + (B - A)) * nL = Ru then 1 else 0)
  have hbody : Runs umSeg2 s w8 19 := by
    have h := block_runs umStep2 s
    have he : execBlock umStep2 s = w8 := rfl
    rw [he] at h
    have hl : umStep2.length = 9 := rfl
    rw [hl] at h
    exact h
  have q0M : regVal w0 rM = A - B := bin_sub_val s rM rP rT2 A B hP hT2
  have q0T2 : regVal w0 rT2 = B := by simpa [w0, Instr.exec, at_put_other] using hT2
  have q0P : regVal w0 rP = A := by simpa [w0, Instr.exec, at_put_other] using hP
  have q1D : regVal w1 rD = B - A := bin_sub_val w0 rD rT2 rP B A q0T2 q0P
  have q1M : regVal w1 rM = A - B := by simpa [w1, Instr.exec, at_put_other] using q0M
  have q2M : regVal w2 rM = (A - B) + (B - A) :=
    bin_add_val w1 rM rM rD (A - B) (B - A) q1M q1D (by omega)
  have q3M : regVal w3 rM = ((A - B) + (B - A)) * ((A - B) + (B - A)) :=
    bin_mul_val w2 rM rM rM _ _ q2M q2M hdd
  have q2NL : regVal w2 rNL = nL := by
    simpa [w2, w1, w0, Instr.exec, at_put_other] using hNL
  have q3NL : regVal w3 rNL = nL := by simpa [w3, Instr.exec, at_put_other] using q2NL
  have q4M : regVal w4 rM =
      ((A - B) + (B - A)) * ((A - B) + (B - A)) * nL :=
    bin_mul_val w3 rM rM rNL _ _ q3M q3NL hdnl
  have q2RHS : regVal w2 rRHSu = Ru := by
    simpa [w2, w1, w0, Instr.exec, at_put_other] using hRHS
  have q4RHS : regVal w4 rRHSu = Ru := by
    simpa [w4, w3, Instr.exec, at_put_other] using q2RHS
  have q5T1 : regVal w5 rT1 =
      (if ((A - B) + (B - A)) * ((A - B) + (B - A)) * nL < Ru then 1 else 0) :=
    bin_lt_val w4 rT1 rM rRHSu _ _ q4M q4RHS hw1
  have q5M : regVal w5 rM =
      ((A - B) + (B - A)) * ((A - B) + (B - A)) * nL := by
    simpa [w5, Instr.exec, at_put_other] using q4M
  have q5RHS : regVal w5 rRHSu = Ru := by simpa [w5, Instr.exec, at_put_other] using q4RHS
  have q6T2 : regVal w6 rT2 =
      (if ((A - B) + (B - A)) * ((A - B) + (B - A)) * nL = Ru then 1 else 0) :=
    bin_eq_val w5 rT2 rM rRHSu _ _ q5M q5RHS hw1
  have q6T1 : regVal w6 rT1 =
      (if ((A - B) + (B - A)) * ((A - B) + (B - A)) * nL < Ru then 1 else 0) := by
    simpa [w6, Instr.exec, at_put_other] using q5T1
  have q7T1 : regVal w7 rT1 = umb := by
    have h := bin_add_val w6 rT1 rT1 rT2 _ _ q6T1 q6T2 (bit_add_lt hw2 _ _)
    rw [h]
  have q2OKU : regVal w2 rOKU = ou := by
    simpa [w2, w1, w0, Instr.exec, at_put_other] using hOKU
  have q5OKU : regVal w5 rOKU = ou := by
    simpa [w5, w4, w3, Instr.exec, at_put_other] using q2OKU
  have q7OKU : regVal w7 rOKU = ou := by
    simpa [w7, w6, Instr.exec, at_put_other] using q5OKU
  have humb1 : umb ≤ 1 := by
    show (if ((A - B) + (B - A)) * ((A - B) + (B - A)) * nL < Ru then 1 else 0) +
      (if ((A - B) + (B - A)) * ((A - B) + (B - A)) * nL = Ru then 1 else 0) ≤ 1
    split_ifs <;> omega
  have hounb : ou * umb < 2 ^ w := by
    have h : ou * umb ≤ 1 := by
      calc ou * umb ≤ 1 * 1 := Nat.mul_le_mul hou humb1
        _ = 1 := by norm_num
    exact lt_of_le_of_lt h hw1
  have q8OKU : regVal w8 rOKU = ou * umb :=
    bin_mul_val w7 rOKU rOKU rT1 ou umb q7OKU q7T1 hounb
  have q8M : regVal w8 rM =
      ((A - B) + (B - A)) * ((A - B) + (B - A)) * nL := by
    simpa [w8, w7, w6, Instr.exec, at_put_other] using q5M
  have q8T2 : regVal w8 rT2 =
      (if ((A - B) + (B - A)) * ((A - B) + (B - A)) * nL = Ru then 1 else 0) := by
    simpa [w8, w7, Instr.exec, at_put_other] using q6T2
  have q8T1 : regVal w8 rT1 = umb := by simpa [w8, Instr.exec, at_put_other] using q7T1
  exact ⟨w8, umb, hbody, rfl, q8OKU, q8M, q8T2, q8T1, rfl,
    fun rr h1 h2 h3 h4 h5 => regVal_of_preserves hbody (umSeg2_preserves h1 h2 h3 h4 h5)⟩

/-! ## 11. `(UM)` cast bridge and `umCode_runs` -/

theorem umDiff_num_eq {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) :
    (umDiff hn hL g r a).num = (900 * letterSum r a : ℤ) -
      (840 * n * readCount g a + 15 * n * L) := by
  unfold umDiff
  push_cast
  ring

theorem um_lhs_eq {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) {D nL : ℕ}
    (hD : (D : ℤ) = ((umDiff hn hL g r a).num).natAbs) (hnL : nL = n * L) :
    ((D * D * nL : ℕ) : ℤ) =
      (umDiff hn hL g r a).num ^ 2 * (tauUMSq L n u hn hL).den := by
  have hden : (tauUMSq L n u hn hL).den = n * L := rfl
  have hsq : (D : ℤ) * (D : ℤ) = (umDiff hn hL g r a).num ^ 2 := by
    rw [hD, ← pow_two, ← int_sq_natAbs]
  calc ((D * D * nL : ℕ) : ℤ) = (D : ℤ) * (D : ℤ) * (nL : ℤ) := by push_cast; ring
    _ = (umDiff hn hL g r a).num ^ 2 * (tauUMSq L n u hn hL).den := by
        rw [hsq, hnL, hden]

theorem um_rhs_eq {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) {Ru : ℕ}
    (hRu : Ru = 256 * (u + 3) * (900 * (n * L)) ^ 2) :
    (Ru : ℤ) = (tauUMSq L n u hn hL).num * (umDiff hn hL g r a).den ^ 2 := by
  rw [hRu]
  unfold tauUMSq umDiff
  push_cast
  ring

theorem ubit_eq {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) {lhs Rv sq : ℕ}
    (hlhs : (lhs : ℤ) = (umDiff hn hL g r a).num ^ 2 * (tauUMSq L n u hn hL).den)
    (hRv : (Rv : ℤ) = (tauUMSq L n u hn hL).num * (umDiff hn hL g r a).den ^ 2)
    (hsq : sq = (if lhs < Rv then 1 else 0) + (if lhs = Rv then 1 else 0)) :
    sq = (if umOK hn hL u g r a then 1 else 0) := by
  have hsqEq : sq = if lhs ≤ Rv then 1 else 0 := by
    rw [hsq]; exact le_bit lhs Rv
  have hcross : lhs ≤ Rv ↔ (umDiff hn hL g r a).sqLe (tauUMSq L n u hn hL) = true := by
    unfold Frac.sqLe
    rw [decide_eq_true_eq]
    constructor
    · intro h; rw [← hlhs, ← hRv]; exact_mod_cast h
    · intro h; rw [← hlhs, ← hRv] at h; exact_mod_cast h
  unfold umOK Frac.absLeSqrt
  rw [hsqEq]
  by_cases h : lhs ≤ Rv
  · rw [ite_eq_left h, ite_eq_left (hcross.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h (hcross.mpr hc))]

/-- The `(UM)` bit as computed by `umCode` equals the exact decision
`umOK`, with `A`, `B`, `D`, `Ru` as atoms. -/
theorem umCastBridge {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) {A B D Ru sq : ℕ}
    (hA : A = 900 * letterSum r a)
    (hB : B = 840 * n * readCount g a + 15 * n * L)
    (hD : D = (A - B) + (B - A))
    (hRu : Ru = 256 * (u + 3) * (900 * (n * L)) ^ 2)
    (hsq : sq = (if D * D * (n * L) < Ru then 1 else 0) +
      (if D * D * (n * L) = Ru then 1 else 0)) :
    sq = (if umOK hn hL u g r a then 1 else 0) := by
  have hnum : (umDiff hn hL g r a).num = (A : ℤ) - B := by
    rw [hA, hB]
    exact umDiff_num_eq hn hL g r a
  have hD' : (D : ℤ) = ((umDiff hn hL g r a).num).natAbs := by
    rw [hnum, natAbs_sub_add, ← hD]
  exact ubit_eq hn hL u g r a (um_lhs_eq hn hL u g r a hD' rfl) (um_rhs_eq hn hL u g r a hRu) hsq

set_option maxHeartbeats 800000 in
theorem umCode_runs {L n u : ℕ} (s : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) (hn : 0 < n) (hL : 2 ≤ L) (_hu : 3 ≤ u)
    (hfits : VumFits n L u r g)
    (hS : regVal s rS = letterSum r a) (hC : regVal s rC = readCount g a)
    (hN : regVal s rN = n) (hLr : regVal s rL = L) (hNL : regVal s rNL = n * L)
    (hRHSu : regVal s rRHSu = 256 * (u + 3) * (900 * (n * L)) ^ 2)
    (hOKV : regVal s rOKV ≤ 1) (hOKU : regVal s rOKU ≤ 1) (hT1 : regVal s rT1 ≤ 1) :
    ∃ t, Runs umCode s t 41 ∧
      regVal t rOKV = regVal s rOKV * regVal s rT1 ∧
      regVal t rOKU = regVal s rOKU * (if umOK hn (by omega : 0 < L) u g r a then 1 else 0) ∧
      (∀ rr, rr ≠ rOKV → rr ≠ rOKU → rr ≠ rT1 → rr ≠ rT2 → rr ≠ rP → rr ≠ rM
        → rr ≠ rD → regVal t rr = regVal s rr) ∧ t.mem = s.mem := by
  let A : ℕ := 900 * letterSum r a
  let B : ℕ := 840 * n * readCount g a + 15 * n * L
  have hW : 35 ≤ W n L := hfits.hW
  have hw1 : 1 < 2 ^ (width n L) := hfits.hw1
  have hw2 : 2 < 2 ^ (width n L) := two_lt_width hW
  have h900 : 900 < 2 ^ (width n L) := const_lt_width hW (by norm_num)
  have h840 : 840 < 2 ^ (width n L) := const_lt_width hW (by norm_num)
  have h15 : 15 < 2 ^ (width n L) := const_lt_width hW (by norm_num)
  have hovb : regVal s rOKV * regVal s rT1 < 2 ^ (width n L) := by
    have h : regVal s rOKV * regVal s rT1 ≤ 1 := by
      calc regVal s rOKV * regVal s rT1 ≤ 1 * 1 := Nat.mul_le_mul hOKV hT1
        _ = 1 := by norm_num
    exact lt_of_le_of_lt h hw1
  have hAle : A ≤ Pw n L ^ 2 := by
    dsimp only [A]
    exact hfits.hAle a
  have hBle : B ≤ Pw n L ^ 4 := by
    dsimp only [B]
    exact hfits.hBle a
  obtain ⟨t1, hR1, hOKV1, hP1, hT2_1, hM1, hmem1, hfr1⟩ :=
    umSeg1_runs s (letterSum r a) (readCount g a) (regVal s rOKV) (regVal s rT1)
      hS hC hN hLr rfl rfl h900 h840 h15 hovb
      (lt_of_le_of_lt hAle (hfits.hlt 2 (by norm_num))) (hfits.h840n) (hfits.h840c a)
      (hfits.h15n) (hfits.h15nL) (hfits.hB a)
  have hP1' : regVal t1 rP = A := hP1
  have hT2' : regVal t1 rT2 = B := hT2_1
  have hNL1 : regVal t1 rNL = n * L :=
    (hfr1 rNL (by decide) (by decide) (by decide) (by decide) (by decide)).trans hNL
  have hRHSu1 : regVal t1 rRHSu = 256 * (u + 3) * (900 * (n * L)) ^ 2 :=
    (hfr1 rRHSu (by decide) (by decide) (by decide) (by decide) (by decide)).trans hRHSu
  have hOKU1 : regVal t1 rOKU ≤ 1 :=
    (hfr1 rOKU (by decide) (by decide) (by decide) (by decide) (by decide)).trans_le hOKU
  have hdle : ((A - B) + (B - A)) ≤ Pw n L ^ 4 := by
    have h1 : A ≤ Pw n L ^ 4 := le_pw_of_le (by norm_num) hAle
    have h2 : B ≤ Pw n L ^ 4 := hBle
    omega
  obtain ⟨t2, umb, hR2, humb, hOKU2, hM2, hT2_2, hT1_2, hmem2, hfr2⟩ :=
    umSeg2_runs t1 A B (n * L) (256 * (u + 3) * (900 * (n * L)) ^ 2) (regVal t1 rOKU)
      hP1' hT2' hNL1 hRHSu1 rfl
      (lt_of_le_of_lt hAle (hfits.hlt 2 (by norm_num))) (hfits.hB a)
      (hfits.hdd4 _ hdle) (hfits.hd2nl _ hdle) hw1 hw2 hOKU1
  have hOKUeq : regVal t1 rOKU = regVal s rOKU :=
    hfr1 rOKU (by decide) (by decide) (by decide) (by decide) (by decide)
  have hOKUval : regVal t2 rOKU =
      regVal s rOKU * (if umOK hn (by omega : 0 < L) u g r a then 1 else 0) := by
    rw [hOKU2, hOKUeq, humb.trans (umCastBridge hn (by omega) u g r a rfl rfl rfl rfl rfl)]
  have hRuns : Runs umCode s t2 41 := Runs.seq hR1 hR2
  refine ⟨t2, hRuns, ?_, hOKUval, ?_, hmem2.trans hmem1⟩
  · rw [hfr2 rOKV (by decide) (by decide) (by decide) (by decide) (by decide), hOKV1]
  · intro rr h1 h2 h3 h4 h5 h6 h7
    exact (hfr2 rr h6 h7 h3 h4 h2).trans (hfr1 rr h1 h3 h5 h4 h6)


/-! ## 12. The per-letter body and the four-letter loop -/

/-- Registers outside a list keep their values. -/
def AgreeExcept {w : ℕ} (s t : State w) (rs : List Reg) : Prop :=
  ∀ rr, rr ∉ rs → regVal t rr = regVal s rr

theorem readCode_preserves {r : Reg} (h1 : r ≠ rA2) (h2 : r ≠ rAdr2) (h3 : r ≠ rS)
    (h4 : r ≠ rQ) (h5 : r ≠ rC) : preserves r readCode := by
  apply preserves_block
  intro i hi
  simp only [readStep, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [preservesInstr] <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

set_option maxHeartbeats 1000000 in
theorem vumBody_runs {L n u : ℕ} (s : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hfits : VumFits n L u r g)
    (hA2 : regVal s rA2 = a.val + 1)
    (hN : regVal s rN = n) (hLr : regVal s rL = L)
    (h5N : regVal s r5N = 5 * n) (h59L : regVal s r59L = 59 * L)
    (hNL : regVal s rNL = n * L)
    (hRHSv : regVal s rRHSv = 9 * L ^ 3 * (u + 2) * (3600 * n ^ 2) ^ 2)
    (hRHSu : regVal s rRHSu = 256 * (u + 3) * (900 * (n * L)) ^ 2)
    (hOKV : regVal s rOKV ≤ 1) (hOKU : regVal s rOKU ≤ 1)
    (hOne : regVal s rOne = 1)
    (hSumB : regVal s rSumBase = n * L + 4) (hSqB : regVal s rSqBase = n * L + 8)
    (hCntG : regVal s rCntG = cb) (hcb4 : cb + 4 ≤ 2 ^ (width n L))
    (hCnt : CntMem s cb (fun a => readCount g a))
    (hAcc : AccMem s (n * L + 4) (n * L + 8) (letterSum r) (letterSqSum r)) :
    ∃ t, Runs vumBody s t 115 ∧
      regVal t rA2 = a.val ∧
      regVal t rOKV = regVal s rOKV * (if varOK hn (u + 2) g r a then 1 else 0) ∧
      regVal t rOKU = regVal s rOKU * (if umOK hn (by omega) u g r a then 1 else 0) ∧
      regVal t rOKV ≤ 1 ∧ regVal t rOKU ≤ 1 ∧
      AgreeExcept s t [rOKV, rOKU, rT1, rT2, rP, rM, rD, rS, rQ, rC, rA2, rAdr2] ∧
      t.mem = s.mem := by
  have hsb : n * L + 4 + a.val < 2 ^ (width n L) := by
    have h := hfits.hsb4; have ha := a.isLt; omega
  have hqb : n * L + 8 + a.val < 2 ^ (width n L) := by
    have h := hfits.hqb4; have ha := a.isLt; omega
  have hcb : cb + a.val < 2 ^ (width n L) := by have ha := a.isLt; omega
  obtain ⟨t1, hread, hA2_1, hS1, hQ1, hC1, hOne1, hmem1⟩ :=
    readCode_runs s a (n * L + 4) (n * L + 8) cb (letterSum r) (letterSqSum r)
      (fun a => readCount g a) hA2 hSumB hSqB hCntG hOne
      (hAcc.1 a) (hAcc.2 a) (hCnt a) (hfits.hs a) (hfits.hq a) (hfits.hc a)
      hsb hqb hcb
  have hpres1 : ∀ rr, rr ≠ rA2 → rr ≠ rAdr2 → rr ≠ rS → rr ≠ rQ → rr ≠ rC →
      regVal t1 rr = regVal s rr :=
    fun rr h1 h2 h3 h4 h5 => regVal_of_preserves hread (readCode_preserves h1 h2 h3 h4 h5)
  have hN1 : regVal t1 rN = n := (hpres1 rN (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN
  have h5N1 : regVal t1 r5N = 5 * n :=
    (hpres1 r5N (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5N
  have h59L1 : regVal t1 r59L = 59 * L :=
    (hpres1 r59L (by decide) (by decide) (by decide) (by decide) (by decide)).trans h59L
  have hRHSv1 : regVal t1 rRHSv = 9 * L ^ 3 * (u + 2) * (3600 * n ^ 2) ^ 2 :=
    (hpres1 rRHSv (by decide) (by decide) (by decide) (by decide) (by decide)).trans hRHSv
  have hOKV1 : regVal t1 rOKV ≤ 1 :=
    (hpres1 rOKV (by decide) (by decide) (by decide) (by decide) (by decide)).trans_le hOKV
  have hOKU1 : regVal t1 rOKU ≤ 1 :=
    (hpres1 rOKU (by decide) (by decide) (by decide) (by decide) (by decide)).trans_le hOKU
  obtain ⟨t2, hv, hT1_2, hfr2, hmem2⟩ :=
    vCode_runs t1 g r a hn hfits hN1 hS1 hQ1 hC1 h5N1 h59L1 hRHSv1
  have hT1le : regVal t2 rT1 ≤ 1 := by rw [hT1_2]; split_ifs <;> omega
  have hOKV2 : regVal t2 rOKV = regVal s rOKV :=
    (hfr2 rOKV (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hpres1 rOKV (by decide) (by decide) (by decide) (by decide) (by decide))
  have hOKU2 : regVal t2 rOKU = regVal s rOKU :=
    (hfr2 rOKU (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hpres1 rOKU (by decide) (by decide) (by decide) (by decide) (by decide))
  have hS2 : regVal t2 rS = letterSum r a := by
    rw [hfr2 rS (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hS1
  have hC2 : regVal t2 rC = readCount g a := by
    rw [hfr2 rC (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hC1
  have hN2 : regVal t2 rN = n := by
    rw [hfr2 rN (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hN1
  have hL2 : regVal t2 rL = L := by
    rw [hfr2 rL (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact (hpres1 rL (by decide) (by decide) (by decide) (by decide) (by decide)).trans hLr
  have hNL2 : regVal t2 rNL = n * L := by
    rw [hfr2 rNL (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact (hpres1 rNL (by decide) (by decide) (by decide) (by decide) (by decide)).trans hNL
  have hRHSu2 : regVal t2 rRHSu = 256 * (u + 3) * (900 * (n * L)) ^ 2 := by
    rw [hfr2 rRHSu (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact (hpres1 rRHSu (by decide) (by decide) (by decide) (by decide) (by decide)).trans hRHSu
  obtain ⟨t3, hum, hOKV3, hOKU3, hfr3, hmem3⟩ :=
    umCode_runs t2 g r a hn hL hu hfits hS2 hC2 hN2 hL2 hNL2 hRHSu2
      (by rw [hOKV2]; exact hOKV) (by rw [hOKU2]; exact hOKU) hT1le
  refine ⟨t3, Runs.seq hread (Runs.seq hv hum), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr3 rA2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hfr2 rA2 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hA2_1
  · rw [hOKV3, hOKV2, hT1_2]
  · rw [hOKU3, hOKU2]
  · rw [hOKV3, hOKV2, hT1_2]
    have h1 : regVal s rOKV ≤ 1 := hOKV
    have h2 : (if varOK hn (u + 2) g r a then 1 else 0) ≤ 1 := by split_ifs <;> omega
    calc regVal s rOKV * (if varOK hn (u + 2) g r a then 1 else 0) ≤ 1 * 1 :=
          Nat.mul_le_mul h1 h2
      _ = 1 := by norm_num
  · rw [hOKU3, hOKU2]
    have h1 : regVal s rOKU ≤ 1 := hOKU
    have h2 : (if umOK hn (by omega) u g r a then 1 else 0) ≤ 1 := by split_ifs <;> omega
    calc regVal s rOKU * (if umOK hn (by omega) u g r a then 1 else 0) ≤ 1 * 1 :=
          Nat.mul_le_mul h1 h2
      _ = 1 := by norm_num
  · intro rr hr
    simp only [List.mem_cons, List.mem_nil_iff, not_or, not_false_eq_true, and_true] at hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hr
    exact (hfr3 rr h1 h2 h3 h4 h5 h6 h7).trans ((hfr2 rr h5 h6 h7 h3 h4).trans
      (hpres1 rr h11 h12 h8 h9 h10))
  · exact hmem3.trans (hmem2.trans hmem1)


/-- The invariant of the `(V)`/`(UM)` letter loop: input memory layout,
precomputed thresholds, and the two 0/1 accumulators. -/
structure VumInv (L n u : ℕ) (s : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (cb : ℕ) : Prop where
  hN : regVal s rN = n
  hLr : regVal s rL = L
  h5N : regVal s r5N = 5 * n
  h59L : regVal s r59L = 59 * L
  hNL : regVal s rNL = n * L
  hRHSv : regVal s rRHSv = 9 * L ^ 3 * (u + 2) * (3600 * n ^ 2) ^ 2
  hRHSu : regVal s rRHSu = 256 * (u + 3) * (900 * (n * L)) ^ 2
  hSumB : regVal s rSumBase = n * L + 4
  hSqB : regVal s rSqBase = n * L + 8
  hCntG : regVal s rCntG = cb
  hcb4 : cb + 4 ≤ 2 ^ (width n L)
  hOne : regVal s rOne = 1
  hCnt : CntMem s cb (fun a => readCount g a)
  hAcc : AccMem s (n * L + 4) (n * L + 8) (letterSum r) (letterSqSum r)
  hOKV : regVal s rOKV ≤ 1
  hOKU : regVal s rOKU ≤ 1

theorem AgreeExcept.trans {w : ℕ} {s t u : State w} {l : List Reg}
    (h1 : AgreeExcept s t l) (h2 : AgreeExcept t u l) : AgreeExcept s u l :=
  fun r hr => (h2 r hr).trans (h1 r hr)

set_option maxHeartbeats 1000000 in
theorem vumBody_inv {L n u : ℕ} (s : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hfits : VumFits n L u r g) (hA2 : regVal s rA2 = a.val + 1)
    (inv : VumInv L n u s g r cb) :
    ∃ t, Runs vumBody s t 115 ∧ regVal t rA2 = a.val ∧
      regVal t rOKV = regVal s rOKV * (if varOK hn (u + 2) g r a then 1 else 0) ∧
      regVal t rOKU = regVal s rOKU * (if umOK hn (by omega) u g r a then 1 else 0) ∧
      VumInv L n u t g r cb ∧
      AgreeExcept s t [rOKV, rOKU, rT1, rT2, rP, rM, rD, rS, rQ, rC, rA2, rAdr2] ∧
      t.mem = s.mem := by
  obtain ⟨hN, hLr, h5N, h59L, hNL, hRHSv, hRHSu, hSumB, hSqB, hCntG, hcb4,
    hOne, hCnt, hAcc, hOKV, hOKU⟩ := inv
  obtain ⟨t, hRuns, hA2t, hOKVt, hOKUt, hOKVb, hOKUb, hfr, hmem⟩ :=
    vumBody_runs s g r a cb hn hL hu hfits hA2 hN hLr h5N h59L hNL hRHSv hRHSu
      hOKV hOKU hOne hSumB hSqB hCntG hcb4 hCnt hAcc
  refine ⟨t, hRuns, hA2t, hOKVt, hOKUt, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcb4,
    ?_, ?_, ?_, hOKVb, hOKUb⟩, hfr, hmem⟩
  · exact (hfr rN (by decide)).trans hN
  · exact (hfr rL (by decide)).trans hLr
  · exact (hfr r5N (by decide)).trans h5N
  · exact (hfr r59L (by decide)).trans h59L
  · exact (hfr rNL (by decide)).trans hNL
  · exact (hfr rRHSv (by decide)).trans hRHSv
  · exact (hfr rRHSu (by decide)).trans hRHSu
  · exact (hfr rSumBase (by decide)).trans hSumB
  · exact (hfr rSqBase (by decide)).trans hSqB
  · exact (hfr rCntG (by decide)).trans hCntG
  · exact (hfr rOne (by decide)).trans hOne
  · intro b
    rw [hmem]
    exact hCnt b
  · refine ⟨fun b => ?_, fun b => ?_⟩
    · rw [hmem]; exact hAcc.1 b
    · rw [hmem]; exact hAcc.2 b

theorem prod_bit_eq (b : DNA → ℕ) (hb : ∀ a, b a ≤ 1) :
    b 3 * b 2 * b 1 * b 0 = if ∀ a, b a = 1 then 1 else 0 := by
  by_cases h : ∀ a, b a = 1
  · rw [ite_eq_left h, h 3, h 2, h 1, h 0]
  · rw [ite_eq_right h]
    have hcases : ∀ a : DNA, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
      intro a; fin_cases a <;> simp
    push Not at h
    obtain ⟨a, ha⟩ := h
    have ha0 : b a = 0 := by have := hb a; omega
    rcases hcases a with h0 | h0 | h0 | h0 <;> rw [h0] at ha0 <;> simp [ha0]

set_option maxHeartbeats 1200000 in
theorem vumLoop_runs {L n u : ℕ} (s : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hfits : VumFits n L u r g)
    (hA2 : regVal s rA2 = 4) (hOKV : regVal s rOKV = 1) (hOKU : regVal s rOKU = 1)
    (inv : VumInv L n u s g r cb) :
    ∃ t, Runs vumLoop s t 465 ∧
      regVal t rOKV = (if vConjOK hn (u + 2) g r then 1 else 0) ∧
      regVal t rOKU = (if umConjOK hn (by omega) u g r then 1 else 0) ∧
      regVal t rA2 = 0 ∧
      AgreeExcept s t [rOKV, rOKU, rT1, rT2, rP, rM, rD, rS, rQ, rC, rA2, rAdr2] ∧
      t.mem = s.mem := by
  obtain ⟨t1, hR1, hA2_1, hOKV_1, hOKU_1, hinv1, hag1, hmem1⟩ :=
    vumBody_inv s g r (3 : DNA) cb hn hL hu hfits (by rw [hA2]; rfl) inv
  obtain ⟨t2, hR2, hA2_2, hOKV_2, hOKU_2, hinv2, hag2, hmem2⟩ :=
    vumBody_inv t1 g r (2 : DNA) cb hn hL hu hfits (by rw [hA2_1]; rfl) hinv1
  obtain ⟨t3, hR3, hA2_3, hOKV_3, hOKU_3, hinv3, hag3, hmem3⟩ :=
    vumBody_inv t2 g r (1 : DNA) cb hn hL hu hfits (by rw [hA2_2]; rfl) hinv2
  obtain ⟨t4, hR4, hA2_4, hOKV_4, hOKU_4, hinv4, hag4, hmem4⟩ :=
    vumBody_inv t3 g r (0 : DNA) cb hn hL hu hfits (by rw [hA2_3]; rfl) hinv3
  have hne1 : (s.get rA2).val ≠ 0 := by
    intro hh; have h0 : regVal s rA2 = 0 := hh; rw [hA2] at h0; norm_num at h0
  have hne2 : (t1.get rA2).val ≠ 0 := by
    intro hh; have h0 : regVal t1 rA2 = 0 := hh; rw [hA2_1] at h0; norm_num at h0
  have hne3 : (t2.get rA2).val ≠ 0 := by
    intro hh; have h0 : regVal t2 rA2 = 0 := hh; rw [hA2_2] at h0; norm_num at h0
  have hne4 : (t3.get rA2).val ≠ 0 := by
    intro hh; have h0 : regVal t3 rA2 = 0 := hh; rw [hA2_3] at h0; norm_num at h0
  have hdone : (t4.get rA2).val = 0 := hA2_4
  have hloop : Runs vumLoop s t4 (1 + 115 + (1 + 115 + (1 + 115 + (1 + 115 + 1)))) :=
    Runs.more hne1 hR1 (Runs.more hne2 hR2 (Runs.more hne3 hR3
      (Runs.more hne4 hR4 (Runs.done hdone))))
  have hloop' : Runs vumLoop s t4 465 := by
    have hc : 1 + 115 + (1 + 115 + (1 + 115 + (1 + 115 + 1))) = 465 := by norm_num
    rwa [hc] at hloop
  let bV : DNA → ℕ := fun a => if varOK hn (u + 2) g r a then 1 else 0
  let bU : DNA → ℕ := fun a => if umOK hn (by omega) u g r a then 1 else 0
  have hVfin : regVal t4 rOKV = bV 3 * bV 2 * bV 1 * bV 0 := by
    rw [hOKV_4, hOKV_3, hOKV_2, hOKV_1, hOKV, one_mul]
  have hUfin : regVal t4 rOKU = bU 3 * bU 2 * bU 1 * bU 0 := by
    rw [hOKU_4, hOKU_3, hOKU_2, hOKU_1, hOKU, one_mul]
  have hconjV : (if ∀ a, bV a = 1 then 1 else 0) =
      (if vConjOK hn (u + 2) g r then 1 else 0) := by
    have hiff : (∀ a, bV a = 1) ↔ ∀ a, varOK hn (u + 2) g r a = true := by
      constructor
      · intro h a
        have hh := h a
        change (if varOK hn (u + 2) g r a then 1 else 0) = 1 at hh
        by_cases hc : varOK hn (u + 2) g r a = true
        · exact hc
        · rw [ite_eq_right hc] at hh
          exact absurd hh Nat.zero_ne_one
      · intro h a
        change (if varOK hn (u + 2) g r a then 1 else 0) = 1
        rw [h a]
        rfl
    have hdec : vConjOK hn (u + 2) g r =
        decide (∀ a, varOK hn (u + 2) g r a = true) := rfl
    rw [hdec]
    by_cases h : ∀ a, varOK hn (u + 2) g r a = true
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left (decide_eq_true h)]
    · rw [ite_eq_right (fun hh => h (hiff.mp hh)),
        ite_eq_right (fun hh => h (of_decide_eq_true hh))]
  have hconjU : (if ∀ a, bU a = 1 then 1 else 0) =
      (if umConjOK hn (by omega) u g r then 1 else 0) := by
    have hiff : (∀ a, bU a = 1) ↔ ∀ a, umOK hn (by omega) u g r a = true := by
      constructor
      · intro h a
        have hh := h a
        change (if umOK hn (by omega) u g r a then 1 else 0) = 1 at hh
        by_cases hc : umOK hn (by omega) u g r a = true
        · exact hc
        · rw [ite_eq_right hc] at hh
          exact absurd hh Nat.zero_ne_one
      · intro h a
        change (if umOK hn (by omega) u g r a then 1 else 0) = 1
        rw [h a]
        rfl
    have hdec : umConjOK hn (by omega) u g r =
        decide (∀ a, umOK hn (by omega) u g r a = true) := rfl
    rw [hdec]
    by_cases h : ∀ a, umOK hn (by omega) u g r a = true
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left (decide_eq_true h)]
    · rw [ite_eq_right (fun hh => h (hiff.mp hh)),
        ite_eq_right (fun hh => h (of_decide_eq_true hh))]
  refine ⟨t4, hloop', ?_, ?_, hA2_4, ?_, hmem4.trans (hmem3.trans (hmem2.trans hmem1))⟩
  · rw [hVfin, prod_bit_eq bV (fun a => by dsimp only [bV]; split_ifs <;> omega)]
    exact hconjV
  · rw [hUfin, prod_bit_eq bU (fun a => by dsimp only [bU]; split_ifs <;> omega)]
    exact hconjU
  · exact hag1.trans (hag2.trans (hag3.trans hag4))

/-! ## 13. The prelude, the epilogue and the composed `(V)`/`(UM)` stage -/

theorem vumPre_length : vumPre.length = 26 := rfl

/-- State after the first `k` instructions of the prelude. -/
def preState {w : ℕ} (s : State w) (k : ℕ) : State w := execBlock (vumPre.take k) s

theorem preState_zero {w : ℕ} (s : State w) : preState s 0 = s := rfl

theorem preState_succ {w : ℕ} (s : State w) (k : ℕ) (hk : k < 26) :
    preState s (k + 1) =
      (vumPre.get ⟨k, by simpa [vumPre_length] using hk⟩).exec (preState s k) := by
  show execBlock (vumPre.take (k + 1)) s = _
  rw [List.take_add_one]
  simp only [execBlock, List.foldl_append]
  rw [List.getElem?_eq_getElem (by simpa [vumPre_length] using hk), List.get_eq_getElem]
  rfl

theorem execBlock_take_drop {w : ℕ} (l : List Instr) (m : ℕ) (s : State w) :
    execBlock (l.drop m) (execBlock (l.take m) s) = execBlock l s := by
  unfold execBlock
  rw [← List.foldl_append, List.take_append_drop]

instance decPreservesInstr (r : Reg) (i : Instr) : Decidable (preservesInstr r i) := by
  cases i <;> simp only [preservesInstr] <;> infer_instance

theorem preserves_of_all {is : List Instr} {r : Reg}
    (h : is.all (fun i => decide (preservesInstr r i)) = true) :
    ∀ i ∈ is, preservesInstr r i := by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp h i hi)

theorem regVal_execBlock_of_preserves {w : ℕ} (is : List Instr) (s : State w) (r : Reg)
    (h : ∀ i ∈ is, preservesInstr r i) : regVal (execBlock is s) r = regVal s r := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    have hi : preservesInstr r i := h i (by simp)
    have h1 : regVal (i.exec s) r = regVal s r := congrArg Fin.val (instr_frame r i s hi)
    have h2 : regVal (execBlock is (i.exec s)) r = regVal (i.exec s) r :=
      ih (i.exec s) (fun j hj => h j (by simp [hj]))
    exact h2.trans h1

theorem preState_fold {w : ℕ} (s : State w) {j k : ℕ} (hjk : j ≤ k) :
    execBlock ((vumPre.take k).drop j) (preState s j) = preState s k := by
  have h := execBlock_take_drop (vumPre.take k) j s
  rwa [List.take_take, min_eq_left hjk] at h

theorem preState_carry {w : ℕ} (s : State w) {r : Reg} {j k x : ℕ}
    (h : regVal (preState s j) r = x) (hjk : j ≤ k) (_hk : k ≤ 26)
    (hpres : ((vumPre.take k).drop j).all (fun i => decide (preservesInstr r i)) = true) :
    regVal (preState s k) r = x := by
  rw [← preState_fold s hjk, regVal_execBlock_of_preserves _ _ _ (preserves_of_all hpres), h]

def memSafe : Instr → Bool
  | .store _ _ => false
  | _ => true

theorem mem_execBlock_of_all {w : ℕ} (is : List Instr) (s : State w)
    (h : is.all memSafe = true) : (execBlock is s).mem = s.mem := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    have hi : memSafe i = true := List.all_eq_true.mp h i (by simp)
    have h2 : (execBlock is (i.exec s)).mem = (i.exec s).mem :=
      ih (i.exec s) (List.all_eq_true.mpr (fun j hj => List.all_eq_true.mp h j (by simp [hj])))
    have hmem : (i.exec s).mem = s.mem := by
      cases i with
      | imm d k => rfl
      | mov d src => rfl
      | bin op d a b => rfl
      | load d a => rfl
      | store a src => simp [memSafe] at hi
      | readBit d ok =>
        cases hs : s.bits with
        | nil => simp only [Instr.exec, hs, State.put]
        | cons b bs => simp only [Instr.exec, hs, State.put]
    exact h2.trans hmem

theorem vumPre_runs {L n u : ℕ} (s : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hfits : VumFits n L u r g)
    (hN : regVal s rN = n) (hLr : regVal s rL = L) (hV : regVal s rV = u + 2)
    (hOne : regVal s rOne = 1)
    (hSumB : regVal s rSumBase = n * L + 4)
    (hSqB : regVal s rSqBase = n * L + 8)
    (hCntG : regVal s rCntG = cb) (hcb4 : cb + 4 ≤ 2 ^ (width n L))
    (hCnt : CntMem s cb (fun a => readCount g a))
    (hAcc : AccMem s (n * L + 4) (n * L + 8) (letterSum r) (letterSqSum r)) :
    ∃ t, Runs (block vumPre) s t 53 ∧ regVal t rA2 = 4 ∧ regVal t rOKV = 1 ∧
      regVal t rOKU = 1 ∧ VumInv L n u t g r cb := by
  have hW : 35 ≤ W n L := hfits.hW
  have hw1 : 1 < 2 ^ (width n L) := hfits.hw1
  have hn1 : 1 ≤ n := by omega
  have hL1 : 1 ≤ L := by omega
  have hv1 : 1 ≤ u + 2 := by omega
  have hmul1 : ∀ a b : ℕ, 1 ≤ b → a ≤ a * b := by
    intro a b hb
    calc a = a * 1 := by ring
      _ ≤ a * b := Nat.mul_le_mul_left _ hb
  have h9L : 9 * L < 2 ^ (width n L) := by
    have h2 : 1 ≤ L * L * (u + 2) := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul hL1 hL1) hv1
      simpa using h
    have h1 : 9 * L ≤ 9 * L * L * L * (u + 2) := by
      calc 9 * L ≤ (9 * L) * (L * L * (u + 2)) := hmul1 _ _ h2
        _ = 9 * L * L * L * (u + 2) := by ring
    exact lt_of_le_of_lt h1 hfits.h9L3v
  have h9LL : (9 * L) * L < 2 ^ (width n L) := by
    have h2 : 1 ≤ L * (u + 2) := by
      have h := Nat.mul_le_mul hL1 hv1
      simpa using h
    have h1 : (9 * L) * L ≤ 9 * L * L * L * (u + 2) := by
      calc (9 * L) * L ≤ ((9 * L) * L) * (L * (u + 2)) := hmul1 _ _ h2
        _ = 9 * L * L * L * (u + 2) := by ring
    exact lt_of_le_of_lt h1 hfits.h9L3v
  have h9LLL : ((9 * L) * L) * L < 2 ^ (width n L) := by
    have h2 : 1 ≤ u + 2 := hv1
    have h1 : ((9 * L) * L) * L ≤ 9 * L * L * L * (u + 2) := by
      calc ((9 * L) * L) * L ≤ (((9 * L) * L) * L) * (u + 2) := hmul1 _ _ h2
        _ = 9 * L * L * L * (u + 2) := by ring
    exact lt_of_le_of_lt h1 hfits.h9L3v
  have hdenVsq : (3600 * n * n) * (3600 * n * n) < 2 ^ (width n L) := by
    have h1 : (3600 * n * n) * (3600 * n * n) ≤
        9 * L * L * L * (u + 2) * ((3600 * n * n) * (3600 * n * n)) := by
      have hc : 1 ≤ 9 * L * L * L * (u + 2) := by
        have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (by norm_num : 1 ≤ 9) hL1) hL1) hL1) hv1
        simpa using h
      calc (3600 * n * n) * (3600 * n * n)
          = (3600 * n * n) * (3600 * n * n) * 1 := by ring
        _ ≤ (3600 * n * n) * (3600 * n * n) * (9 * L * L * L * (u + 2)) :=
            Nat.mul_le_mul_left _ hc
        _ = 9 * L * L * L * (u + 2) * ((3600 * n * n) * (3600 * n * n)) := by ring
    exact lt_of_le_of_lt h1 hfits.hRHSv
  have hdenV : 3600 * n * n < 2 ^ (width n L) := by
    have hx1 : 1 ≤ 3600 * n * n := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul (by norm_num : 1 ≤ 3600) hn1) hn1
      simpa using h
    have hx : 3600 * n * n ≤ (3600 * n * n) * (3600 * n * n) := by
      calc 3600 * n * n = (3600 * n * n) * 1 := by ring
        _ ≤ (3600 * n * n) * (3600 * n * n) := Nat.mul_le_mul_left _ hx1
    exact lt_of_le_of_lt hx hdenVsq
  have hdenV2 : ((3600 * n) * n) * ((3600 * n) * n) < 2 ^ (width n L) := by
    have h := hdenVsq
    rw [show 3600 * n * n = (3600 * n) * n by ring] at h
    exact h
  have h3600n : 3600 * n < 2 ^ (width n L) := by
    have h := hdenV
    have h2 : 3600 * n ≤ 3600 * n * n := by
      calc 3600 * n = 3600 * n * 1 := by ring
        _ ≤ 3600 * n * n := Nat.mul_le_mul_left _ hn1
    exact lt_of_le_of_lt h2 h
  have hT1 : (u + 2) + 1 < 2 ^ (width n L) := by
    have h := hfits.h256u3
    have h2 : (u + 2) + 1 = u + 3 := by omega
    rw [h2]
    omega
  have h256u3 : 256 * ((u + 2) + 1) < 2 ^ (width n L) := by
    have h := hfits.h256u3
    have h2 : (u + 2) + 1 = u + 3 := by omega
    rwa [h2]
  have hRHSu : 256 * ((u + 2) + 1) * ((900 * (n * L)) * (900 * (n * L))) <
      2 ^ (width n L) := by
    have h := hfits.hRHSu
    have h2 : (u + 2) + 1 = u + 3 := by omega
    rwa [h2] at h
  have hN0 : regVal (preState s 0) rN = n := hN
  have hL0 : regVal (preState s 0) rL = L := hLr
  have hV0 : regVal (preState s 0) rV = u + 2 := hV
  have hOne0 : regVal (preState s 0) rOne = 1 := hOne
  have q1 : regVal (preState s 2) rT1 = 5 := by
    rw [preState_succ s 1 (by norm_num)]
    exact imm_val (preState s 1) rT1 5 (const_lt_width hW (by norm_num))
  have q2 : regVal (preState s 3) r5N = 5 * n := by
    rw [preState_succ s 2 (by norm_num)]
    exact bin_mul_val (preState s 2) r5N rT1 rN 5 n q1
      (preState_carry s hN0 (by decide) (by decide) (by decide)) hfits.h5n
  have q3 : regVal (preState s 4) rT1 = 59 := by
    rw [preState_succ s 3 (by norm_num)]
    exact imm_val (preState s 3) rT1 59 (const_lt_width hW (by norm_num))
  have q4 : regVal (preState s 5) r59L = 59 * L := by
    rw [preState_succ s 4 (by norm_num)]
    exact bin_mul_val (preState s 4) r59L rT1 rL 59 L q3
      (preState_carry s hL0 (by decide) (by decide) (by decide)) hfits.h59L
  have q5 : regVal (preState s 6) rNL = n * L := by
    rw [preState_succ s 5 (by norm_num)]
    exact bin_mul_val (preState s 5) rNL rN rL n L
      (preState_carry s hN0 (by decide) (by decide) (by decide))
      (preState_carry s hL0 (by decide) (by decide) (by decide)) hfits.hNL
  have q6 : regVal (preState s 7) rT1 = 9 := by
    rw [preState_succ s 6 (by norm_num)]
    exact imm_val (preState s 6) rT1 9 (const_lt_width hW (by norm_num))
  have q7 : regVal (preState s 8) rTauV = 9 * L := by
    rw [preState_succ s 7 (by norm_num)]
    exact bin_mul_val (preState s 7) rTauV rT1 rL 9 L q6
      (preState_carry s hL0 (by decide) (by decide) (by decide)) h9L
  have q8 : regVal (preState s 9) rTauV = (9 * L) * L := by
    rw [preState_succ s 8 (by norm_num)]
    exact bin_mul_val (preState s 8) rTauV rTauV rL (9 * L) L q7
      (preState_carry s hL0 (by decide) (by decide) (by decide)) h9LL
  have q9 : regVal (preState s 10) rTauV = ((9 * L) * L) * L := by
    rw [preState_succ s 9 (by norm_num)]
    exact bin_mul_val (preState s 9) rTauV rTauV rL ((9 * L) * L) L q8
      (preState_carry s hL0 (by decide) (by decide) (by decide)) h9LLL
  have q10 : regVal (preState s 11) rTauV = ((9 * L) * L) * L * (u + 2) := by
    rw [preState_succ s 10 (by norm_num)]
    exact bin_mul_val (preState s 10) rTauV rTauV rV (((9 * L) * L) * L) (u + 2) q9
      (preState_carry s hV0 (by decide) (by decide) (by decide)) hfits.h9L3v
  have q11 : regVal (preState s 12) rT1 = 3600 := by
    rw [preState_succ s 11 (by norm_num)]
    exact imm_val (preState s 11) rT1 3600 (const_lt_width hW (by norm_num))
  have q12 : regVal (preState s 13) rDenV = 3600 * n := by
    rw [preState_succ s 12 (by norm_num)]
    exact bin_mul_val (preState s 12) rDenV rT1 rN 3600 n q11
      (preState_carry s hN0 (by decide) (by decide) (by decide)) h3600n
  have q13 : regVal (preState s 14) rDenV = (3600 * n) * n := by
    rw [preState_succ s 13 (by norm_num)]
    exact bin_mul_val (preState s 13) rDenV rDenV rN (3600 * n) n q12
      (preState_carry s hN0 (by decide) (by decide) (by decide)) hdenV
  have q14 : regVal (preState s 15) rDenV2 =
      ((3600 * n) * n) * ((3600 * n) * n) := by
    rw [preState_succ s 14 (by norm_num)]
    exact bin_mul_val (preState s 14) rDenV2 rDenV rDenV ((3600 * n) * n) ((3600 * n) * n)
      q13 q13 hdenV2
  have q15 : regVal (preState s 16) rRHSv =
      (((9 * L) * L) * L * (u + 2)) * (((3600 * n) * n) * ((3600 * n) * n)) := by
    rw [preState_succ s 15 (by norm_num)]
    exact bin_mul_val (preState s 15) rRHSv rTauV rDenV2
      (((9 * L) * L) * L * (u + 2)) (((3600 * n) * n) * ((3600 * n) * n))
      (preState_carry s q10 (by decide) (by decide) (by decide))
      (preState_carry s q14 (by decide) (by decide) (by decide)) hfits.hRHSv
  have q16 : regVal (preState s 17) rT1 = (u + 2) + 1 := by
    rw [preState_succ s 16 (by norm_num)]
    exact bin_add_val (preState s 16) rT1 rV rOne (u + 2) 1
      (preState_carry s hV0 (by decide) (by decide) (by decide))
      (preState_carry s hOne0 (by decide) (by decide) (by decide)) hT1
  have q17 : regVal (preState s 18) rT2 = 256 := by
    rw [preState_succ s 17 (by norm_num)]
    exact imm_val (preState s 17) rT2 256 (const_lt_width hW (by norm_num))
  have q18 : regVal (preState s 19) rTauUM = 256 * ((u + 2) + 1) := by
    rw [preState_succ s 18 (by norm_num)]
    exact bin_mul_val (preState s 18) rTauUM rT2 rT1 256 ((u + 2) + 1) q17
      (preState_carry s q16 (by decide) (by decide) (by decide)) h256u3
  have q19 : regVal (preState s 20) rT1 = 900 := by
    rw [preState_succ s 19 (by norm_num)]
    exact imm_val (preState s 19) rT1 900 (const_lt_width hW (by norm_num))
  have q20 : regVal (preState s 21) rDenUM = 900 * (n * L) := by
    rw [preState_succ s 20 (by norm_num)]
    exact bin_mul_val (preState s 20) rDenUM rT1 rNL 900 (n * L) q19
      (preState_carry s q5 (by decide) (by decide) (by decide)) hfits.h900nL
  have q21 : regVal (preState s 22) rDenUM2 =
      (900 * (n * L)) * (900 * (n * L)) := by
    rw [preState_succ s 21 (by norm_num)]
    exact bin_mul_val (preState s 21) rDenUM2 rDenUM rDenUM (900 * (n * L)) (900 * (n * L))
      q20 q20 hfits.hDenUM
  have q22 : regVal (preState s 23) rRHSu =
      (256 * ((u + 2) + 1)) * ((900 * (n * L)) * (900 * (n * L))) := by
    rw [preState_succ s 22 (by norm_num)]
    exact bin_mul_val (preState s 22) rRHSu rTauUM rDenUM2
      (256 * ((u + 2) + 1)) ((900 * (n * L)) * (900 * (n * L)))
      (preState_carry s q18 (by decide) (by decide) (by decide))
      (preState_carry s q21 (by decide) (by decide) (by decide)) hRHSu
  have q23 : regVal (preState s 24) rOKV = 1 := by
    rw [preState_succ s 23 (by norm_num)]
    exact imm_val (preState s 23) rOKV 1 hw1
  have q24 : regVal (preState s 25) rOKU = 1 := by
    rw [preState_succ s 24 (by norm_num)]
    exact imm_val (preState s 24) rOKU 1 hw1
  have q25 : regVal (preState s 26) rA2 = 4 := by
    rw [preState_succ s 25 (by norm_num)]
    exact imm_val (preState s 25) rA2 4 (const_lt_width hW (by norm_num))
  have q15' : regVal (preState s 16) rRHSv =
      9 * L ^ 3 * (u + 2) * (3600 * n ^ 2) ^ 2 := by
    rw [q15]; ring
  have q22' : regVal (preState s 23) rRHSu =
      256 * (u + 3) * (900 * (n * L)) ^ 2 := by
    rw [q22]
    have h2 : (u + 2) + 1 = u + 3 := by omega
    rw [h2]; ring
  have hbody : Runs (block vumPre) s (preState s 26) 53 := by
    have h := block_runs vumPre s
    have he : execBlock vumPre s = preState s 26 := rfl
    rw [he, vumPre_length] at h
    norm_num at h
    exact h
  have hmem : (preState s 26).mem = s.mem :=
    mem_execBlock_of_all (vumPre.take 26) s (by decide)
  have hOKV26 : regVal (preState s 26) rOKV = 1 :=
    preState_carry s q23 (by decide) (by decide) (by decide)
  have hOKU26 : regVal (preState s 26) rOKU = 1 :=
    preState_carry s q24 (by decide) (by decide) (by decide)
  refine ⟨preState s 26, hbody, q25, hOKV26, hOKU26, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hcb4, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact preState_carry s hN0 (by decide) (by decide) (by decide)
  · exact preState_carry s hL0 (by decide) (by decide) (by decide)
  · exact preState_carry s q2 (by decide) (by decide) (by decide)
  · exact preState_carry s q4 (by decide) (by decide) (by decide)
  · exact preState_carry s q5 (by decide) (by decide) (by decide)
  · exact preState_carry s q15' (by decide) (by decide) (by decide)
  · exact preState_carry s q22' (by decide) (by decide) (by decide)
  · exact preState_carry s (j := 0) hSumB (by decide) (by decide) (by decide)
  · exact preState_carry s (j := 0) hSqB (by decide) (by decide) (by decide)
  · exact preState_carry s (j := 0) hCntG (by decide) (by decide) (by decide)
  · exact preState_carry s (j := 0) hOne0 (by decide) (by decide) (by decide)
  · intro a; rw [hmem]; exact hCnt a
  · exact ⟨fun a => by rw [hmem]; exact hAcc.1 a, fun a => by rw [hmem]; exact hAcc.2 a⟩
  · rw [hOKV26]
  · rw [hOKU26]

/-- Epilogue: normalise the two accumulators to 0/1 (they are already 0/1). -/
def vumEpi : List Instr :=
  [.bin .eq rOKV rOKV rOne, .bin .eq rOKU rOKU rOne]

theorem vumEpi_runs {w : ℕ} (s : State w) (hw1 : 1 < 2 ^ w)
    (hOKV : regVal s rOKV ≤ 1) (hOKU : regVal s rOKU ≤ 1) (hOne : regVal s rOne = 1) :
    ∃ t, Runs (block vumEpi) s t 5 ∧ regVal t rOKV = regVal s rOKV ∧
      regVal t rOKU = regVal s rOKU ∧
      (∀ rr, rr ≠ rOKV → rr ≠ rOKU → regVal t rr = regVal s rr) ∧ t.mem = s.mem := by
  let a0 := (Instr.bin .eq rOKV rOKV rOne).exec s
  let a1 := (Instr.bin .eq rOKU rOKU rOne).exec a0
  have hbody : Runs (block vumEpi) s a1 5 := by
    have h := block_runs vumEpi s
    have he : execBlock vumEpi s = a1 := rfl
    rw [he] at h
    norm_num [vumEpi] at h
    exact h
  have p0V : regVal a0 rOKV = regVal s rOKV := by
    have h := bin_eq_val s rOKV rOKV rOne (regVal s rOKV) 1 rfl hOne hw1
    rw [h]
    split_ifs with hc
    · exact hc.symm
    · omega
  have p0U : regVal a0 rOKU = regVal s rOKU := by
    simp [a0, Instr.exec, at_put_other]
  have p1V : regVal a1 rOKV = regVal a0 rOKV := by
    simp [a1, Instr.exec, at_put_other]
  have p1U : regVal a1 rOKU = regVal a0 rOKU := by
    have h := bin_eq_val a0 rOKU rOKU rOne (regVal a0 rOKU) 1 rfl
      (by simpa [a0, Instr.exec, at_put_other] using hOne) hw1
    rw [h]
    have h0 : regVal a0 rOKU ≤ 1 := by rw [p0U]; exact hOKU
    split_ifs with hc
    · exact hc.symm
    · omega
  refine ⟨a1, hbody, p1V.trans p0V, p1U.trans p0U, ?_, rfl⟩
  intro rr h1 h2
  have h0 : regVal a0 rr = regVal s rr :=
    at_put_other s rOKV rr (Bin.eq.eval (s.get rOKV) (s.get rOne)) h1
  have h1' : regVal a1 rr = regVal a0 rr :=
    at_put_other a0 rOKU rr (Bin.eq.eval (a0.get rOKU) (a0.get rOne)) h2
  exact h1'.trans h0

theorem vumCode_runs {L n u : ℕ} (s : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hgate : gate L u n = true)
    (hN : regVal s rN = n) (hLr : regVal s rL = L) (hV : regVal s rV = u + 2)
    (hOne : regVal s rOne = 1)
    (hSumB : regVal s rSumBase = n * L + 4)
    (hSqB : regVal s rSqBase = n * L + 8)
    (hCntG : regVal s rCntG = cb) (hcb4 : cb + 4 ≤ 2 ^ (width n L))
    (hCnt : CntMem s cb (fun a => readCount g a))
    (hAcc : AccMem s (n * L + 4) (n * L + 8) (letterSum r) (letterSqSum r)) :
    ∃ t, Runs vumCode s t 525 ∧
      regVal t rOKV = (if vConjOK hn (u + 2) g r then 1 else 0) ∧
      regVal t rOKU = (if umConjOK hn (by omega : 0 < L) u g r then 1 else 0) ∧
      525 ≤ 256 * (n * L) + 64 := by
  have hfits : VumFits n L u r g := vumFits_of_gate hgate hL hu r g
  obtain ⟨t1, hR1, hA21, hOKV1, hOKU1, hinv1⟩ :=
    vumPre_runs s g r cb hn hL hu hfits hN hLr hV hOne hSumB hSqB hCntG hcb4 hCnt hAcc
  obtain ⟨t2, hR2, hKV, hKU, _hA22, hag2, _hmem2⟩ :=
    vumLoop_runs t1 g r cb hn hL hu hfits hA21 hOKV1 hOKU1 hinv1
  have hOne2 : regVal t2 rOne = 1 :=
    (hag2 rOne (by decide)).trans hinv1.hOne
  obtain ⟨t3, hR3, hOKV3, hOKU3, _hfr3, _hmem3⟩ :=
    vumEpi_runs t2 hfits.hw1 (by rw [hKV]; split_ifs <;> omega)
      (by rw [hKU]; split_ifs <;> omega) hOne2
  refine ⟨t3, Runs.seq hR1 (Runs.seq hR2 hR3), ?_, ?_, ?_⟩
  · rw [hOKV3, hKV]
  · rw [hOKU3, hKU]
  · have h2 : 2 ≤ n * L := by
      have h := Nat.mul_le_mul (by omega : 1 ≤ n) hL
      simpa using h
    omega


end AssemblyP1.Noisy5BLGuardRAM2
