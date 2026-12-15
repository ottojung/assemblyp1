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
  rT1 rT2 rAdr2 rN2 rNL rTauV rDenV rDenV2 rTauUM rDenUM rDenUM2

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

/-- One letter of the two comparison stages.  The loop counter `rA2`
runs `4,3,2,1`; the body decrements it first so the letter is `3,2,1,0`.
Every decision is computed with unsigned words only: the `(V)` bit is
the disjunction `num <= 0 or num^2 * (5n) <= 9 L^3 v (3600 n^2)^2`
computed as `le + sq * (1 - le)` on 0/1 words, and the `(UM)` bit is
`num^2 * (n L) <= 256 (u+3) (900 n L)^2`; `|num|` is `(P-M) + (M-P)`
with truncated subtraction. -/
def vumStep : List Instr :=
  [.bin .sub rA2 rA2 rOne,               -- 1  next letter
   .bin .add rAdr2 rSumBase rA2,         -- 2
   .load rS rAdr2,                      -- 3  s = letterSum a
   .bin .add rAdr2 rSqBase rA2,          -- 4
   .load rQ rAdr2,                      -- 5  q = letterSqSum a
   .bin .add rAdr2 rCntG rA2,            -- 6
   .load rC rAdr2,                      -- 7  c = readCount g a
   .bin .mul rP rN rQ,                  -- 8  n q
   .imm rT1 3600,                       -- 9
   .bin .mul rP rT1 rP,                 -- 10 P = 3600 n q
   .bin .mul rM rS rS,                  -- 11 s^2
   .bin .mul rM rT1 rM,                 -- 12 3600 s^2
   .imm rT2 112,                       -- 13
   .bin .mul rT2 rT2 rC,                -- 14 112 c
   .bin .add rT2 rT2 r59L,              -- 15 112 c + 59 L
   .bin .mul rT1 rN rN,                 -- 16 n^2
   .bin .mul rT2 rT1 rT2,               -- 17 n^2 (112 c + 59 L)
   .bin .add rM rM rT2,                 -- 18 M
   .bin .lt rT1 rP rM,                  -- 19 P < M
   .bin .eq rT2 rP rM,                  -- 20 P = M
   .bin .add rT1 rT1 rT2,               -- 21 le
   .bin .sub rD rP rM,                  -- 22 P - M
   .bin .sub rT2 rM rP,                 -- 23 M - P
   .bin .add rD rD rT2,                 -- 24 |P - M|
   .bin .mul rD rD rD,                  -- 25 d^2
   .bin .mul rD rD r5N,                 -- 26 d^2 * 5n
   .bin .lt rT2 rD rRHSv,               -- 27
   .bin .eq rM rD rRHSv,                -- 28
   .bin .add rT2 rT2 rM,                -- 29 sq
   .bin .sub rM rOne rT1,               -- 30 1 - le
   .bin .mul rM rT2 rM,                 -- 31 sq * (1 - le)
   .bin .add rT1 rT1 rM,                -- 32 V bit
   .bin .mul rOKV rOKV rT1,             -- 33 accumulate
   .imm rT1 900,                       -- 34
   .bin .mul rP rT1 rS,                 -- 35 A = 900 s
   .imm rT2 840,                       -- 36
   .bin .mul rT2 rT2 rN,                -- 37 840 n
   .bin .mul rT2 rT2 rC,                -- 38 840 n c
   .imm rM 15,                         -- 39
   .bin .mul rM rM rN,                  -- 40 15 n
   .bin .mul rM rM rL,                  -- 41 15 n L
   .bin .add rT2 rT2 rM,                -- 42 B
   .bin .sub rM rP rT2,                 -- 43 A - B
   .bin .sub rD rT2 rP,                 -- 44 B - A
   .bin .add rM rM rD,                  -- 45 |A - B|
   .bin .mul rM rM rM,                  -- 46 d^2
   .bin .mul rM rM rNL,                 -- 47 d^2 * n L
   .bin .lt rT1 rM rRHSu,               -- 48
   .bin .eq rT2 rM rRHSu,               -- 49
   .bin .add rT1 rT1 rT2,               -- 50 UM bit
   .bin .mul rOKU rOKU rT1]             -- 51 accumulate

theorem vumStep_length : vumStep.length = 51 := rfl

/-- The letter loop body. -/
def vumBody : Code := block vumStep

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
  hd5 : ∀ x : ℕ, x ≤ Pw n L ^ 6 → x * x * 5 * n < 2 ^ (width n L)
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
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    have h14 : x * x * 5 * n ≤ Pw n L ^ 14 := by
      have h : x * x * (5 * n) ≤ Pw n L ^ (12 + 2) := mulPle hxx h5n
      rw [show x * x * 5 * n = x * x * (5 * n) from by ring]
      rwa [show (12 + 2 : ℕ) = 14 from rfl] at h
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

end AssemblyP1.Noisy5BLGuardRAM2
