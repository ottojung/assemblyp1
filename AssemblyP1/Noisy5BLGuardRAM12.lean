import AssemblyP1.Noisy5BLGuardRAM11

/-!
# Operational word-RAM refinement of the `(S)` linear test `smallLinOK`
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`psiOK`'s `(S)` branch is the small-`L` test `SconjSmall`
(`gateSmall`, `UMsmall`, and `smallLinOK` over `suppSmall`).
`AssemblyP1/Noisy5BLGuardRAM11.lean` refined the first two conjuncts
operationally.  This module starts the third, the linear test

`|fhat_w - F_w| <= tau_w` for every support word `w in supp_{L-1}(g)`,

where `fhat_w` is the average over the reads of the inverse-channel product
`T_w` and `tau_w^2 = 10^5 (F_w + 1/L) (u + B_w) / n`:

* `smallOK_eq_linPass`: the exact `Frac.absLeSqrt` decision of one support
  word is the natural-number comparison
  `d^2 * (L n) <= t * den^2`, where `d = |num|`, `t = tauLinSq.num` and
  `den = diffSmall.den`; this is the form a word-RAM can execute;
* `linCmp_runs`: the seven-instruction comparison block of
  `AssemblyP1/Noisy5BLGuardRAM7.lean` (reused unchanged) executed on the
  four prepared words gives the `smallOK` bit at cost `15`, using the word
  fits of `Noisy5BLGuardCost.smallFit`;
* `bsmallPrep`/`bsmallCode_runs`: `B_w = Nat.clog 2 ((2 L + c - 1)/c)` is
  computed from the window multiplicity `c` by the bounded division and
  `AssemblyP1/Noisy5BLGuardRAM4.lean`'s ceil-halving loop, at cost
  `10 * Nat.clog 2 ((2 L + c - 1)/c) + 19` (at most `79` for `L <= 17`);
* `tauNumStage_runs`/`linDenPrep_spec`: the threshold numerator
  `10^5 (c+1) (u+B)` and denominator `L n (2 * 56^(L-1))` are computed from
  `c`, `u`, `B` and from `L`, `n`, the prepared `2 * 56^(L-1)`.

What is **not** done: the per-read accumulation of `fhatInt` (the products of
`M5R` over the reads), the support/multiplicity enumeration `countSmall`, the
signed absolute numerator `d`, the `(S)` assembly and the short-circuit
assembly of the whole guard.  E43 therefore stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM12

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val bin_add_val bin_mul_val bin_sub_val bin_lt_val)
open AssemblyP1.Noisy5BLGuardRAM4 (clogLoop clogLoop_runs ClogInv execBlock_succ regVal_carry
  bin_div_val mov_val)
open AssemblyP1.Noisy5BLGuardQ7 (Kmer countSmall Bsmall)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.Noisy5BLGuardRAM11 (if_eq_if)
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanScoreWidth

/-! ## 1. The natural-number form of one support word -/

/-- The absolute numerator `d = |diffSmall.num|` of one support word. -/
def linD {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L)
    (g : DNARead L) (w : Kmer L) (r : Fin n → DNARead L) : ℕ :=
  (diffSmall hn hL hL2 g w r).num.natAbs

/-- The threshold numerator `t = tauLinSq.num` of one support word. -/
def linT {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (w : Kmer L) : ℕ :=
  (tauLinSq hn hL u g w).num.natAbs

/-- The denominator `den = diffSmall.den` of one support word. -/
def linDen {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L)
    (g : DNARead L) (w : Kmer L) (r : Fin n → DNARead L) : ℕ :=
  (diffSmall hn hL hL2 g w r).den

/-- The word-RAM comparison `d^2 * (L n) <= t * den^2` of one support word. -/
def linPass {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ)
    (g : DNARead L) (w : Kmer L) (r : Fin n → DNARead L) : Bool :=
  decide (linD hn hL hL2 g w r ^ 2 * (L * n) ≤ linT hn hL u g w * linDen hn hL hL2 g w r ^ 2)

/-- The threshold numerator is nonnegative. -/
theorem tauLinSq_num_nonneg {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ)
    (g : DNARead L) (w : Kmer L) : 0 ≤ (tauLinSq hn hL u g w).num := by
  unfold tauLinSq
  positivity

/-- **The arithmetic bridge.**  The exact `Frac` decision `smallOK` of one
support word is the natural-number comparison `linPass` the word RAM can
execute. -/
theorem smallOK_eq_linPass {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L)
    (u : ℕ) (g : DNARead L) (w : Kmer L) (r : Fin n → DNARead L) :
    smallOK hn hL hL2 u g w r = linPass hn hL hL2 u g w r := by
  unfold smallOK linPass
  rw [Frac.absLeSqrt, Frac.sqLe]
  have ht : 0 ≤ (tauLinSq hn hL u g w).num := tauLinSq_num_nonneg hn hL u g w
  have hden : (tauLinSq hn hL u g w).den = L * n := rfl
  have hnum : (diffSmall hn hL hL2 g w r).num ^ 2 =
      ((linD hn hL hL2 g w r : ℕ) : ℤ) ^ 2 := by
    unfold linD
    exact (Int.natAbs_pow_two _).symm
  have htn : ((tauLinSq hn hL u g w).num.natAbs : ℤ) = (tauLinSq hn hL u g w).num :=
    Int.natAbs_of_nonneg ht
  have hiff :
      ((diffSmall hn hL hL2 g w r).num ^ 2 * ((tauLinSq hn hL u g w).den : ℤ) ≤
        (tauLinSq hn hL u g w).num * ((diffSmall hn hL hL2 g w r).den : ℤ) ^ 2) ↔
      (linD hn hL hL2 g w r ^ 2 * (L * n) ≤
        linT hn hL u g w * linDen hn hL hL2 g w r ^ 2) := by
    rw [hnum, hden, ← htn]
    show (((linD hn hL hL2 g w r : ℕ) : ℤ) ^ 2 * ((L * n : ℕ) : ℤ) ≤
        ((tauLinSq hn hL u g w).num.natAbs : ℤ) *
          (((diffSmall hn hL hL2 g w r).den : ℕ) : ℤ) ^ 2) ↔
      (linD hn hL hL2 g w r ^ 2 * (L * n) ≤
        linT hn hL u g w * linDen hn hL hL2 g w r ^ 2)
    exact Int.ofNat_le
  by_cases h : linD hn hL hL2 g w r ^ 2 * (L * n) ≤
      linT hn hL u g w * linDen hn hL hL2 g w r ^ 2
  · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
  · rw [decide_eq_false (fun hh => h (hiff.mp hh)), decide_eq_false h]

/-- The pass bit as a `0/1` word. -/
theorem linPass_bit {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ)
    (g : DNARead L) (w : Kmer L) (r : Fin n → DNARead L) :
    (if linPass hn hL hL2 u g w r = true then 1 else 0) =
      (if linD hn hL hL2 g w r ^ 2 * (L * n) ≤
        linT hn hL u g w * linDen hn hL hL2 g w r ^ 2 then 1 else 0) := by
  unfold linPass
  exact if_eq_if (decide_eq_true_iff)

/-! ## 2. The comparison stage on prepared words -/

open AssemblyP1.Noisy5BLGuardRAM7 (bndCmp bndCmp_runs rD rN rT rDen rBit rA rB rTmp rTmp2)

/-- **The comparison stage.**  From the four prepared words
`d = |num|`, `L n`, `t = tauLinSq.num`, `den = diffSmall.den`, the reused
seven-instruction comparison block leaves the `smallOK` bit, at cost `15`. -/
theorem linCmp_runsW {L n u : ℕ} (s : State (width n L))
    (hF : GateFacts n L u) (hL : 2 ≤ L) (_hu : 3 ≤ u) (hn : 0 < n)
    (h17 : L ≤ 17) (g : DNARead L) (w : Kmer L) (r : Fin n → DNARead L)
    (hD : regVal s rD = linD hn (by omega) hL g w r)
    (hN : regVal s rN = L * n)
    (hT : regVal s rT = linT hn (by omega) u g w)
    (hDen : regVal s rDen = linDen hn (by omega) hL g w r) :
    ∃ t, Runs (block bndCmp) s t 15 ∧
      regVal t rBit = (if smallOK hn (by omega) hL u g w r then 1 else 0) := by
  obtain ⟨hnum, hden, htnum, htden, hcross1, hcross2⟩ :=
    smallFit_of_gateFacts hF hL hn (by omega) h17 g w r
  have hw1 : 1 < 2 ^ width n L := by
    have hW : 35 ≤ W n L := hF.hW
    unfold width
    exact lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2 ^ 1)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : linD hn (by omega) hL g w r * linD hn (by omega) hL g w r * (L * n) <
      2 ^ width n L := by
    have h := hcross1
    rw [show (tauLinSq hn (by omega) u g w).den = L * n from rfl] at h
    rw [show linD hn (by omega) hL g w r = (diffSmall hn (by omega) hL g w r).num.natAbs from rfl]
    rw [← pow_two]
    exact h
  have h4 : linT hn (by omega) u g w * linDen hn (by omega) hL g w r *
      linDen hn (by omega) hL g w r < 2 ^ width n L := by
    have h := hcross2
    change (tauLinSq hn (by omega) u g w).num.natAbs *
      (diffSmall hn (by omega) hL g w r).den * (diffSmall hn (by omega) hL g w r).den <
      2 ^ width n L
    rw [mul_assoc, ← pow_two]
    exact h
  have h1 : linD hn (by omega) hL g w r * linD hn (by omega) hL g w r < 2 ^ width n L :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hn)) h2
  have h3 : linT hn (by omega) u g w * linDen hn (by omega) hL g w r < 2 ^ width n L :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _
      (diffSmall hn (by omega) hL g w r).den_pos) h4
  obtain ⟨t, hrun, hbit, -⟩ :=
    bndCmp_runs s (linD hn (by omega) hL g w r) (L * n)
      (linT hn (by omega) u g w) (linDen hn (by omega) hL g w r)
      hD hN hT hDen h1 h2 h3 h4 hw1
  refine ⟨t, hrun, ?_⟩
  rw [hbit]
  rw [← linPass_bit hn (by omega) hL u g w r]
  exact if_eq_if (by rw [smallOK_eq_linPass hn (by omega) hL u g w r])

/-! ## 3. The constant `B_w = Nat.clog 2 ((2 L + c - 1)/c)` from the multiplicity -/

/-- Read length, shared with the ceil-halving loop. -/
abbrev bL : Reg := AssemblyP1.Noisy5BLGuardRAM4.rL
/-- Constant one, shared with the ceil-halving loop. -/
abbrev bOne : Reg := AssemblyP1.Noisy5BLGuardRAM4.rOne
/-- Constant two, shared with the ceil-halving loop. -/
abbrev bTwo : Reg := AssemblyP1.Noisy5BLGuardRAM4.rTwo
/-- The ceil-halving argument. -/
abbrev bX : Reg := AssemblyP1.Noisy5BLGuardRAM4.rX
/-- The ceil-halving count. -/
abbrev bC : Reg := AssemblyP1.Noisy5BLGuardRAM4.rC
/-- The ceil-halving loop condition. -/
abbrev bCond : Reg := AssemblyP1.Noisy5BLGuardRAM4.rCond
/-- Ceil-halving scratch. -/
abbrev bT : Reg := AssemblyP1.Noisy5BLGuardRAM4.rT
/-- The window multiplicity `c = countSmall` (a fresh register). -/
abbrev bCnt : Reg := 23

/-- Set the loop constants and `x = (2 L + c - 1)/c`, then enter the loop. -/
def bsmallPrep : List Instr :=
  [.imm bTwo 2,
   .imm bOne 1,
   .bin .mul bX bTwo bL,
   .bin .add bX bX bCnt,
   .bin .sub bX bX bOne,
   .bin .div bX bX bCnt,
   .imm bC 0,
   .bin .lt bCond bOne bX]

theorem bsmallPrep_length : bsmallPrep.length = 8 := rfl

/-- The `B_w` program: the bounded division followed by the ceil-halving loop. -/
def bsmallCode : Code := .seq (block bsmallPrep) clogLoop

/-! ### 3.1 The prep block -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- The prep block's register effects: `x = (2L+c-1)/c`, `c := 0` for the
counter, the loop condition and the constants. -/
theorem bsmallPrep_spec {w : ℕ} (s : State w) {c L : ℕ} (hc0 : 0 < c) (hcL : c ≤ L)
    (hCnt : regVal s bCnt = c) (hL : regVal s bL = L)
    (hw : 3 * L + 1 < 2 ^ w) (h1w : 1 < 2 ^ w) :
    regVal (execBlock bsmallPrep s) bX = (2 * L + c - 1) / c ∧
      regVal (execBlock bsmallPrep s) bC = 0 ∧
      regVal (execBlock bsmallPrep s) bCond =
        (if 1 < (2 * L + c - 1) / c then 1 else 0) ∧
      regVal (execBlock bsmallPrep s) bOne = 1 ∧
      regVal (execBlock bsmallPrep s) bTwo = 2 := by
  have hL1 : 1 ≤ L := by omega
  -- step 0: rTwo = 2
  have v0 : regVal (execBlock (bsmallPrep.take 1) s) bTwo = 2 := by
    rw [show execBlock (bsmallPrep.take 1) s =
      (Instr.imm bTwo 2).exec (execBlock (bsmallPrep.take 0) s) from
        execBlock_succ bsmallPrep s 0 (by decide)]
    exact imm_val _ _ _ (by omega)
  -- step 1: rOne = 1
  have v1 : regVal (execBlock (bsmallPrep.take 2) s) bOne = 1 := by
    rw [show execBlock (bsmallPrep.take 2) s =
      (Instr.imm bOne 1).exec (execBlock (bsmallPrep.take 1) s) from
        execBlock_succ bsmallPrep s 1 (by decide)]
    exact imm_val _ _ _ h1w
  -- step 2: rX = 2 * L
  have v2 : regVal (execBlock (bsmallPrep.take 3) s) bX = 2 * L := by
    rw [show execBlock (bsmallPrep.take 3) s =
      (Instr.bin .mul bX bTwo bL).exec (execBlock (bsmallPrep.take 2) s) from
        execBlock_succ bsmallPrep s 2 (by decide)]
    exact bin_mul_val _ bX bTwo bL 2 L
      (regVal_carry bsmallPrep s (j := 1) (k := 2) (by decide) v0 (by decide))
      (regVal_carry bsmallPrep s (j := 0) (k := 2) (by decide) hL (by decide))
      (by omega)
  -- step 3: rX = 2 * L + c
  have v3 : regVal (execBlock (bsmallPrep.take 4) s) bX = 2 * L + c := by
    rw [show execBlock (bsmallPrep.take 4) s =
      (Instr.bin .add bX bX bCnt).exec (execBlock (bsmallPrep.take 3) s) from
        execBlock_succ bsmallPrep s 3 (by decide)]
    exact bin_add_val _ bX bX bCnt _ _
      (regVal_carry bsmallPrep s (j := 3) (k := 3) (by decide) v2 (by decide))
      (regVal_carry bsmallPrep s (j := 0) (k := 3) (by decide) hCnt (by decide))
      (by omega)
  -- step 4: rX = 2 * L + c - 1
  have v4 : regVal (execBlock (bsmallPrep.take 5) s) bX = 2 * L + c - 1 := by
    rw [show execBlock (bsmallPrep.take 5) s =
      (Instr.bin .sub bX bX bOne).exec (execBlock (bsmallPrep.take 4) s) from
        execBlock_succ bsmallPrep s 4 (by decide)]
    exact bin_sub_val _ bX bX bOne _ _
      (regVal_carry bsmallPrep s (j := 4) (k := 4) (by decide) v3 (by decide))
      (regVal_carry bsmallPrep s (j := 2) (k := 4) (by decide) v1 (by decide))
  -- step 5: rX = (2 * L + c - 1) / c
  have v5 : regVal (execBlock (bsmallPrep.take 6) s) bX = (2 * L + c - 1) / c := by
    rw [show execBlock (bsmallPrep.take 6) s =
      (Instr.bin .div bX bX bCnt).exec (execBlock (bsmallPrep.take 5) s) from
        execBlock_succ bsmallPrep s 5 (by decide)]
    exact bin_div_val _ bX bX bCnt _ _
      (regVal_carry bsmallPrep s (j := 5) (k := 5) (by decide) v4 (by decide))
      (regVal_carry bsmallPrep s (j := 0) (k := 5) (by decide) hCnt (by decide))
  -- step 6: rC = 0
  have v6 : regVal (execBlock (bsmallPrep.take 7) s) bC = 0 := by
    rw [show execBlock (bsmallPrep.take 7) s =
      (Instr.imm bC 0).exec (execBlock (bsmallPrep.take 6) s) from
        execBlock_succ bsmallPrep s 6 (by decide)]
    exact imm_val _ _ _ (by positivity)
  -- step 7: rCond = (1 < x)
  have v7 : regVal (execBlock (bsmallPrep.take 8) s) bCond =
      (if 1 < (2 * L + c - 1) / c then 1 else 0) := by
    rw [show execBlock (bsmallPrep.take 8) s =
      (Instr.bin .lt bCond bOne bX).exec (execBlock (bsmallPrep.take 7) s) from
        execBlock_succ bsmallPrep s 7 (by decide)]
    rw [bin_lt_val _ bCond bOne bX _ _
      (regVal_carry bsmallPrep s (j := 2) (k := 7) (by decide) v1 (by decide))
      (regVal_carry bsmallPrep s (j := 6) (k := 7) (by decide) v5 (by decide)) h1w]
  have ht : bsmallPrep.take 8 = bsmallPrep :=
    List.take_of_length_le (by rw [bsmallPrep_length])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← ht]; exact regVal_carry bsmallPrep s (j := 6) (k := 8) (by decide) v5 (by decide)
  · rw [← ht]; exact regVal_carry bsmallPrep s (j := 7) (k := 8) (by decide) v6 (by decide)
  · rw [← ht] at v7; exact v7
  · rw [← ht]; exact regVal_carry bsmallPrep s (j := 2) (k := 8) (by decide) v1 (by decide)
  · rw [← ht]; exact regVal_carry bsmallPrep s (j := 1) (k := 8) (by decide) v0 (by decide)

/-! ### 3.2 The stage -/

/-- `ceil(2L/c) - 1 <= 2L` for every positive `c`. -/
theorem div_bsmall_le (L c : ℕ) (hc : 0 < c) :
    (2 * L + c - 1) / c ≤ 2 * L := by
  rw [Nat.div_le_iff_le_mul hc]
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    omega
  · have h : 2 * L ≤ 2 * L * c := Nat.le_mul_of_pos_right _ hc
    omega

/-- `Bsmall` is the ceil-halving count of `(2L+c-1)/c`. -/
theorem Bsmall_eq_clog {L : ℕ} (hL : 0 < L) (g : DNARead L) (w : Kmer L) :
    Bsmall hL g w =
      Nat.clog 2 ((2 * L + countSmall hL g w - 1) / countSmall hL g w) := rfl

/-- **The `B_w` stage.**  From the multiplicity `c = countSmall hL g w` in a
register, the program computes `Bsmall hL g w` at cost
`10 * Nat.clog 2 ((2 L + c - 1)/c) + 19`. -/
theorem bsmallCode_runs {w : ℕ} (s : State w) {c L : ℕ} (hc0 : 0 < c) (hcL : c ≤ L)
    (hCnt : regVal s bCnt = c) (hL : regVal s bL = L)
    (hw : 3 * L + 1 < 2 ^ w) (h1w : 1 < 2 ^ w) :
    ∃ t K, Runs bsmallCode s t K ∧
      regVal t bC = Nat.clog 2 ((2 * L + c - 1) / c) ∧
      K = 10 * Nat.clog 2 ((2 * L + c - 1) / c) + 19 := by
  obtain ⟨hX, hC, hCond, hOne, hTwo⟩ := bsmallPrep_spec s hc0 hcL hCnt hL hw h1w
  have hprep : Runs (block bsmallPrep) s (execBlock bsmallPrep s) 17 := by
    have h := block_runs bsmallPrep s
    rw [show 2 * bsmallPrep.length + 1 = 17 by rw [bsmallPrep_length]] at h
    exact h
  have hx0 : 0 < (2 * L + c - 1) / c := by
    apply Nat.div_pos
    · omega
    · omega
  have hxX : (2 * L + c - 1) / c + 1 < 2 ^ w := by
    have hle := div_bsmall_le L c hc0
    omega
  have hinv : ClogInv (execBlock bsmallPrep s) (Nat.clog 2 ((2 * L + c - 1) / c)) := by
    refine ⟨hOne, hTwo, ?_, ?_, ?_⟩
    · change 1 ≤ regVal (execBlock bsmallPrep s) bX
      rw [hX]
      omega
    · change regVal (execBlock bsmallPrep s) bC +
        Nat.clog 2 (regVal (execBlock bsmallPrep s) bX) = Nat.clog 2 ((2 * L + c - 1) / c)
      rw [hC, hX]
      omega
    · change regVal (execBlock bsmallPrep s) bCond =
        (if 1 < regVal (execBlock bsmallPrep s) bX then 1 else 0)
      rw [hCond, hX]
  have hX' : regVal (execBlock bsmallPrep s) Noisy5BLGuardRAM4.rX = (2 * L + c - 1) / c := hX
  have hXw : regVal (execBlock bsmallPrep s) Noisy5BLGuardRAM4.rX + 1 < 2 ^ w := by
    rw [hX']
    exact hxX
  have hT : Nat.clog 2 ((2 * L + c - 1) / c) =
      Nat.clog 2 (regVal (execBlock bsmallPrep s) Noisy5BLGuardRAM4.rX) := by
    rw [hX']
  obtain ⟨t, K2, hloop, hC2, hK2⟩ :=
    clogLoop_runs (execBlock bsmallPrep s) (Nat.clog 2 ((2 * L + c - 1) / c))
      h1w hXw hT hinv
  refine ⟨t, 1 + 17 + K2, Runs.seq hprep hloop, hC2, ?_⟩
  rw [hK2]
  omega

/-- On `L <= 17` the `B_w` stage is a constant-cost stage: at most `79`. -/
theorem bsmallCode_cost_le {L c : ℕ} (hL : L ≤ 17) (hc0 : 0 < c) {K : ℕ}
    (hK : K = 10 * Nat.clog 2 ((2 * L + c - 1) / c) + 19) : K ≤ 79 := by
  have hle : (2 * L + c - 1) / c ≤ 2 * L := div_bsmall_le L c hc0
  have hcl : Nat.clog 2 ((2 * L + c - 1) / c) ≤ 6 := by
    apply (Nat.clog_le_iff_le_pow (by norm_num)).mpr
    calc (2 * L + c - 1) / c ≤ 2 * L := hle
      _ ≤ 34 := by omega
      _ ≤ 2 ^ 6 := by norm_num
  omega

/-! ## 4. The threshold numerator and denominator -/

/-- The multiplicity register. -/
abbrev tCnt : Reg := bCnt
/-- Constant one. -/
abbrev tOne : Reg := bOne
/-- The confidence exponent. -/
abbrev tU : Reg := AssemblyP1.Noisy5BLGuardRAM4.rU
/-- The computed `B_w`. -/
abbrev tB : Reg := bC
/-- The threshold numerator output (the comparison block's `rT`). -/
abbrev tT : Reg := AssemblyP1.Noisy5BLGuardRAM7.rT
/-- The denominator output (the comparison block's `rDen`). -/
abbrev tDen : Reg := AssemblyP1.Noisy5BLGuardRAM7.rDen
/-- Read length. -/
abbrev tL : Reg := bL
/-- Number of reads. -/
abbrev tN : Reg := AssemblyP1.Noisy5BLGuardRAM7.rN
/-- The prepared constant `2 * 56^(L-1)`. -/
abbrev tB2 : Reg := 26
/-- Scratch. -/
abbrev tTmp : Reg := 24
/-- Scratch. -/
abbrev tTmp2 : Reg := 25

/-- `t = 10^5 (c+1) (u+B)`, the numerator of `tau_w^2`. -/
def tauNumPrep : List Instr :=
  [.bin .add tTmp tCnt tOne,
   .bin .add tTmp2 tU tB,
   .bin .mul tTmp tTmp tTmp2,
   .imm tTmp2 100000,
   .bin .mul tT tTmp tTmp2]

/-- `den = L n (2 * 56^(L-1))`, the denominator of `fhat_w - F_w`. -/
def linDenPrep : List Instr :=
  [.bin .mul tDen tL tN,
   .bin .mul tDen tDen tB2]

theorem tauNumPrep_length : tauNumPrep.length = 5 := rfl
theorem linDenPrep_length : linDenPrep.length = 2 := rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- The numerator block computes `10^5 (c+1) (u+B)`. -/
theorem tauNumPrep_spec {w : ℕ} (s : State w) {c u B : ℕ}
    (hCnt : regVal s tCnt = c) (hOne : regVal s tOne = 1)
    (hU : regVal s tU = u) (hB : regVal s tB = B)
    (h1 : c + 1 < 2 ^ w) (h2 : u + B < 2 ^ w)
    (h3 : (c + 1) * (u + B) < 2 ^ w) (h4 : 100000 < 2 ^ w)
    (h5 : (c + 1) * (u + B) * 100000 < 2 ^ w) :
    regVal (execBlock tauNumPrep s) tT = 10 ^ 5 * (c + 1) * (u + B) := by
  -- step 0: rTmp = c+1
  have v0 : regVal (execBlock (tauNumPrep.take 1) s) tTmp = c + 1 := by
    rw [show execBlock (tauNumPrep.take 1) s =
      (Instr.bin .add tTmp tCnt tOne).exec (execBlock (tauNumPrep.take 0) s) from
        execBlock_succ tauNumPrep s 0 (by decide)]
    exact bin_add_val _ tTmp tCnt tOne c 1
      (regVal_carry tauNumPrep s (j := 0) (k := 0) (by decide) hCnt (by decide))
      (regVal_carry tauNumPrep s (j := 0) (k := 0) (by decide) hOne (by decide)) h1
  -- step 1: rTmp2 = u+B
  have v1 : regVal (execBlock (tauNumPrep.take 2) s) tTmp2 = u + B := by
    rw [show execBlock (tauNumPrep.take 2) s =
      (Instr.bin .add tTmp2 tU tB).exec (execBlock (tauNumPrep.take 1) s) from
        execBlock_succ tauNumPrep s 1 (by decide)]
    exact bin_add_val _ tTmp2 tU tB u B
      (regVal_carry tauNumPrep s (j := 0) (k := 1) (by decide) hU (by decide))
      (regVal_carry tauNumPrep s (j := 0) (k := 1) (by decide) hB (by decide)) h2
  -- step 2: rTmp = (c+1)(u+B)
  have v2 : regVal (execBlock (tauNumPrep.take 3) s) tTmp = (c + 1) * (u + B) := by
    rw [show execBlock (tauNumPrep.take 3) s =
      (Instr.bin .mul tTmp tTmp tTmp2).exec (execBlock (tauNumPrep.take 2) s) from
        execBlock_succ tauNumPrep s 2 (by decide)]
    exact bin_mul_val _ tTmp tTmp tTmp2 _ _
      (regVal_carry tauNumPrep s (j := 1) (k := 2) (by decide) v0 (by decide))
      (regVal_carry tauNumPrep s (j := 2) (k := 2) (by decide) v1 (by decide)) h3
  -- step 3: rTmp2 = 100000
  have v3 : regVal (execBlock (tauNumPrep.take 4) s) tTmp2 = 100000 := by
    rw [show execBlock (tauNumPrep.take 4) s =
      (Instr.imm tTmp2 100000).exec (execBlock (tauNumPrep.take 3) s) from
        execBlock_succ tauNumPrep s 3 (by decide)]
    exact imm_val _ _ _ h4
  -- step 4: rT = (c+1)(u+B) * 10^5
  have v4 : regVal (execBlock (tauNumPrep.take 5) s) tT = (c + 1) * (u + B) * 10 ^ 5 := by
    rw [show execBlock (tauNumPrep.take 5) s =
      (Instr.bin .mul tT tTmp tTmp2).exec (execBlock (tauNumPrep.take 4) s) from
        execBlock_succ tauNumPrep s 4 (by decide)]
    exact bin_mul_val _ tT tTmp tTmp2 _ _
      (regVal_carry tauNumPrep s (j := 3) (k := 4) (by decide) v2 (by decide))
      (regVal_carry tauNumPrep s (j := 4) (k := 4) (by decide) v3 (by decide))
      (by rw [show (10 ^ 5 : ℕ) = 100000 by norm_num]; exact h5)
  have ht : tauNumPrep.take 5 = tauNumPrep :=
    List.take_of_length_le (by rw [tauNumPrep_length])
  rw [ht] at v4
  rw [v4]
  ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- The denominator block computes `L n B2`. -/
theorem linDenPrep_spec {w : ℕ} (s : State w) {L n B2 : ℕ}
    (hL : regVal s tL = L) (hN : regVal s tN = n) (hB2 : regVal s tB2 = B2)
    (h1 : L * n < 2 ^ w) (h2 : L * n * B2 < 2 ^ w) :
    regVal (execBlock linDenPrep s) tDen = L * n * B2 := by
  -- step 0: rDen = L*n
  have v0 : regVal (execBlock (linDenPrep.take 1) s) tDen = L * n := by
    rw [show execBlock (linDenPrep.take 1) s =
      (Instr.bin .mul tDen tL tN).exec (execBlock (linDenPrep.take 0) s) from
        execBlock_succ linDenPrep s 0 (by decide)]
    exact bin_mul_val _ tDen tL tN L n
      (regVal_carry linDenPrep s (j := 0) (k := 0) (by decide) hL (by decide))
      (regVal_carry linDenPrep s (j := 0) (k := 0) (by decide) hN (by decide)) h1
  -- step 1: rDen = (L*n)*B2
  have v1 : regVal (execBlock (linDenPrep.take 2) s) tDen = L * n * B2 := by
    rw [show execBlock (linDenPrep.take 2) s =
      (Instr.bin .mul tDen tDen tB2).exec (execBlock (linDenPrep.take 1) s) from
        execBlock_succ linDenPrep s 1 (by decide)]
    exact bin_mul_val _ tDen tDen tB2 _ _
      (regVal_carry linDenPrep s (j := 1) (k := 1) (by decide) v0 (by decide))
      (regVal_carry linDenPrep s (j := 0) (k := 1) (by decide) hB2 (by decide)) h2
  have ht : linDenPrep.take 2 = linDenPrep :=
    List.take_of_length_le (by rw [linDenPrep_length])
  rw [ht] at v1
  exact v1

/-- Under the gate and `L <= 17`, every word of the threshold numerator fits:
the final `10^5 (c+1)(u+B)` is `tauLinSq.num`, and every intermediate is
smaller. -/
theorem tauNum_fitsW {L n u : ℕ} (hF : GateFacts n L u) (hL : 2 ≤ L)
    (hu : 3 ≤ u) (_hn : 0 < n) (_h17 : L ≤ 17) (g : DNARead L) (w : Kmer L) :
    countSmall (by omega : 0 < L) g w + 1 < 2 ^ width n L ∧
      u + Bsmall (by omega : 0 < L) g w < 2 ^ width n L ∧
      (countSmall (by omega : 0 < L) g w + 1) * (u + Bsmall (by omega : 0 < L) g w) <
        2 ^ width n L ∧
      100000 < 2 ^ width n L ∧
      (countSmall (by omega : 0 < L) g w + 1) * (u + Bsmall (by omega : 0 < L) g w) *
        100000 < 2 ^ width n L := by
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h35P⟩ := hF.toTuple
  have hc : ∀ c : ℕ, c ≤ 2 ^ 35 → c ≤ Pw n L ^ 1 := fun c hc => const_le_pw hc hW
  have hcc : countSmall (by omega : 0 < L) g w + 1 ≤ Pw n L ^ 2 := by
    calc countSmall (by omega : 0 < L) g w + 1 ≤ Pw n L + Pw n L := by
          apply Nat.add_le_add _ _
          · exact (countSmall_le (by omega) g w).trans hLP
          · exact le_trans (by norm_num : (1 : ℕ) ≤ 2 ^ 35) h35P
      _ = 2 * Pw n L ^ 1 := by rw [pow_one]; ring
      _ ≤ Pw n L ^ 2 := two_mul_pw_le hW
  have hB : Bsmall (by omega : 0 < L) g w ≤ Pw n L ^ 3 := by
    calc Bsmall (by omega : 0 < L) g w ≤ 3 * L + 3 := Bsmall_le (by omega) g w
      _ ≤ Pw n L ^ 2 + Pw n L ^ 2 := by
          apply Nat.add_le_add
          · calc 3 * L ≤ Pw n L ^ 1 * Pw n L ^ 1 :=
                  Nat.mul_le_mul (hc 3 (by norm_num)) (by rwa [pow_one] : L ≤ Pw n L ^ 1)
              _ = Pw n L ^ 2 := by rw [← pow_add]
          · exact le_pw_of_le (by norm_num) (hc 3 (by norm_num))
      _ ≤ Pw n L ^ 3 := add_le_pw_succ (a := 2) hW le_rfl le_rfl
  have huB : u + Bsmall (by omega : 0 < L) g w ≤ Pw n L ^ 4 := by
    have h1 : u ≤ Pw n L ^ 3 := le_pw_of_le (a := 1) (b := 3) (by norm_num) (by rwa [pow_one])
    calc u + Bsmall (by omega : 0 < L) g w ≤ Pw n L ^ 3 + Pw n L ^ 3 :=
          Nat.add_le_add h1 hB
      _ ≤ Pw n L ^ 4 := add_le_pw_succ (a := 3) hW le_rfl le_rfl
  have hmid : (countSmall (by omega : 0 < L) g w + 1) *
      (u + Bsmall (by omega : 0 < L) g w) ≤ Pw n L ^ 6 := by
    have h := mul_le_pw hcc huB
    rwa [show (2 + 4 : ℕ) = 6 by norm_num] at h
  have hfinal : 10 ^ 5 * ((countSmall (by omega : 0 < L) g w + 1) *
      (u + Bsmall (by omega : 0 < L) g w)) ≤ Pw n L ^ 7 := by
    have h := mul_le_pw (hc (10 ^ 5) (by norm_num)) hmid
    rwa [show (1 + 6 : ℕ) = 7 by norm_num] at h
  have hlt : Pw n L ^ 7 < 2 ^ width n L :=
    pw_pow_lt_width (n := n) (L := L) (a := 7) (by norm_num) (by omega : 1 ≤ W n L)
  have hfin : 10 ^ 5 * ((countSmall (by omega : 0 < L) g w + 1) *
      (u + Bsmall (by omega : 0 < L) g w)) < 2 ^ width n L := lt_of_le_of_lt hfinal hlt
  have ha : 1 ≤ countSmall (by omega : 0 < L) g w + 1 := by omega
  have hb : 1 ≤ u + Bsmall (by omega : 0 < L) g w := by omega
  have hab : 1 ≤ (countSmall (by omega : 0 < L) g w + 1) *
      (u + Bsmall (by omega : 0 < L) g w) := Nat.mul_pos (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc countSmall (by omega : 0 < L) g w + 1
        = (countSmall (by omega : 0 < L) g w + 1) * 1 := by ring
      _ ≤ (countSmall (by omega : 0 < L) g w + 1) * (u + Bsmall (by omega : 0 < L) g w) :=
          Nat.mul_le_mul_left _ hb
      _ ≤ 10 ^ 5 * ((countSmall (by omega : 0 < L) g w + 1) *
          (u + Bsmall (by omega : 0 < L) g w)) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ < 2 ^ width n L := hfin
  · calc u + Bsmall (by omega : 0 < L) g w
        = 1 * (u + Bsmall (by omega : 0 < L) g w) := by ring
      _ ≤ (countSmall (by omega : 0 < L) g w + 1) * (u + Bsmall (by omega : 0 < L) g w) :=
          Nat.mul_le_mul_right _ ha
      _ ≤ 10 ^ 5 * ((countSmall (by omega : 0 < L) g w + 1) *
          (u + Bsmall (by omega : 0 < L) g w)) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ < 2 ^ width n L := hfin
  · exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 10 ^ 5)) hfin
  · exact (Thresholds_fit hW).2.2.1
  · calc (countSmall (by omega : 0 < L) g w + 1) * (u + Bsmall (by omega : 0 < L) g w) * 100000
        = 10 ^ 5 * ((countSmall (by omega : 0 < L) g w + 1) *
            (u + Bsmall (by omega : 0 < L) g w)) := by ring
      _ < 2 ^ width n L := hfin

/-- **The threshold-numerator stage.**  From the multiplicity and the
computed `B_w`, the program computes `tauLinSq.num` at cost `11`. -/
theorem tauNumStage_runsW {L n u : ℕ} (s : State (width n L))
    (hF : GateFacts n L u) (hL : 2 ≤ L) (hu : 3 ≤ u) (hn : 0 < n)
    (h17 : L ≤ 17) (g : DNARead L) (w : Kmer L)
    (hCnt : regVal s tCnt = countSmall (by omega : 0 < L) g w)
    (hOne : regVal s tOne = 1)
    (hU : regVal s tU = u) (hB : regVal s tB = Bsmall (by omega : 0 < L) g w) :
    ∃ t, Runs (block tauNumPrep) s t 11 ∧
      regVal t tT = (tauLinSq hn (by omega) u g w).num := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tauNum_fitsW hF hL hu hn h17 g w
  have h := block_runs tauNumPrep s
  rw [show 2 * tauNumPrep.length + 1 = 11 by rw [tauNumPrep_length]] at h
  refine ⟨execBlock tauNumPrep s, h, ?_⟩
  rw [tauNumPrep_spec s hCnt hOne hU hB h1 h2 h3 h4 h5]
  rfl

/-! ## 4. Strong-gate wrappers (statements preserved) -/

theorem linCmp_runs {L n u : ℕ} (s : State (width n L))
    (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u) (hn : 0 < n)
    (h17 : L ≤ 17) (g : DNARead L) (w : Kmer L) (r : Fin n → DNARead L)
    (hD : regVal s rD = linD hn (by omega) hL g w r)
    (hN : regVal s rN = L * n)
    (hT : regVal s rT = linT hn (by omega) u g w)
    (hDen : regVal s rDen = linDen hn (by omega) hL g w r) :
    ∃ t, Runs (block bndCmp) s t 15 ∧
      regVal t rBit = (if smallOK hn (by omega) hL u g w r then 1 else 0) :=
  linCmp_runsW s (GateFacts.of_gate hgate hL hu) hL hu hn h17 g w r hD hN hT hDen

theorem tauNum_fits {L n u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L)
    (hu : 3 ≤ u) (hn : 0 < n) (h17 : L ≤ 17) (g : DNARead L) (w : Kmer L) :
    countSmall (by omega : 0 < L) g w + 1 < 2 ^ width n L ∧
      u + Bsmall (by omega : 0 < L) g w < 2 ^ width n L ∧
      (countSmall (by omega : 0 < L) g w + 1) * (u + Bsmall (by omega : 0 < L) g w) <
        2 ^ width n L ∧
      100000 < 2 ^ width n L ∧
      (countSmall (by omega : 0 < L) g w + 1) * (u + Bsmall (by omega : 0 < L) g w) *
        100000 < 2 ^ width n L :=
  tauNum_fitsW (GateFacts.of_gate hgate hL hu) hL hu hn h17 g w

theorem tauNumStage_runs {L n u : ℕ} (s : State (width n L))
    (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u) (hn : 0 < n)
    (h17 : L ≤ 17) (g : DNARead L) (w : Kmer L)
    (hCnt : regVal s tCnt = countSmall (by omega : 0 < L) g w)
    (hOne : regVal s tOne = 1)
    (hU : regVal s tU = u) (hB : regVal s tB = Bsmall (by omega : 0 < L) g w) :
    ∃ t, Runs (block tauNumPrep) s t 11 ∧
      regVal t tT = (tauLinSq hn (by omega) u g w).num :=
  tauNumStage_runsW s (GateFacts.of_gate hgate hL hu) hL hu hn h17 g w hCnt hOne hU hB

end AssemblyP1.Noisy5BLGuardRAM12
