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

Both stages consume the accumulator memory produced by the letter pass
(`letterSum r a`, `letterSqSum r a`) and the candidate's letter counts
(`readCount g a`), and produce two 0/1 decision registers equal to the
`(V)` and `(UM)` components of `psiOK`.  The program is a fixed
`CleanRAMMachine.Code` with a `Runs` derivation and a constant cost
bound (the loop is over the four letters only, so the cost does not
depend on `n` or `L`).

This is an operational refinement of named stages only, not of the whole
guard; the remaining stages are listed in
`docs/research/lean-506-guard-q10-506.md`, and E43 stays OPEN.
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

end AssemblyP1.Noisy5BLGuardRAM2
