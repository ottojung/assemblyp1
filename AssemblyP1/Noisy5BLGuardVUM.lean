import AssemblyP1.Noisy5BLGuardRAM11

/-!
# The `(V)`/`(UM)` stage at every exponent
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM2.lean` proves the operational refinement of
the `(V)`/`(UM)` stage (`vumPre_runs`, `vumLoop_runs`, `vumCode_runs`) under
the hypothesis `3 <= u`.  That hypothesis enters only through
`gate_facts`/`vumFits_of_gate` and an unused binder of `umCode_runs`; the
program itself is exponent-parametric.  This module removes it:

* `umCode_runs_any`, `vumBody_runs_any`, `vumBody_inv_any`,
  `vumLoop_runs_any`, `vumPre_runs_any`, `vumCode_runs_any` are the six
  theorems with the `3 <= u` binder dropped (same statements, same proofs,
  same costs: 41, 115, 115, 465, 53, 525 steps);
* `vumFits_of_gate_any` builds the `VumFits` bundle from the gate at every
  exponent: `vumFits_of_gate`'s proof with `gate_facts_any` in place of
  `gate_facts` (there is no monotonicity route from exponent 3 down to
  `u < 3`: `VumFits_mono` only lowers the exponent, and the gate is
  antitone in it).

This proves the `(V)`/`(UM)` stage at exponents `0, 1, 2` (the case
`u = u_outer - 3` of the `(S)` chain).  It does not by itself extend the
operational chain: the consumers above `Noisy5BLGuardRAM11` still carry
`6 <= u` binders (see the q61 note).  E43 stays OPEN.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardVUM

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardCore
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.ResearchQuestions
open AssemblyP1.Noisy5BLGuardRAM2
open AssemblyP1.Noisy5BLGuardRAM11
open AssemblyP1.Noisy5BLGuardRAM (rN rL rOne rSumBase rSqBase CntMem AccMem rA2
  regVal_of_preserves readCount_le)
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.CleanScoreWidth
open AssemblyP1.CleanTableCost (wordBits)
open AssemblyP1.CleanLinearRuntime (wordSize_sufficient)

/-! ## 1. The gate at every exponent -/

/-- `gate_facts` without the hypothesis `3 <= u`: for `L >= 2` the gate's
argument `u + ceilLog2 L + 3` is at least `4`, which already forces
`n * L >= 2^27` and hence a 35-bit word.  (Same proof as `gate_facts` with
`6` replaced by `4`.) -/
theorem gate_facts_any {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) :
    35 ≤ W n L ∧ 0 < n ∧ n ≤ Pw n L ∧ L ≤ Pw n L ∧ n * L ≤ Pw n L ∧
      u ≤ Pw n L ∧ (2 : ℕ) ^ 35 ≤ Pw n L := by
  have hg : 10 ^ 7 * L * (u + ceilLog2 L + 3) ≤ n := (gate_eq_true_iff L u n).mp hgate
  have hcl : 1 ≤ ceilLog2 L := Nat.clog_pos (by norm_num) (by omega)
  have hg4 : 10 ^ 7 * L * 4 ≤ n :=
    le_trans (Nat.mul_le_mul_left (10 ^ 7 * L) (by omega)) hg
  have hn0 : 0 < n := by nlinarith [hg4, hL]
  have hP : n * L + L + 2 < Pw n L := wordSize_sufficient n L
  have hW35 : 35 ≤ W n L := by
    have hnLge : (2 : ℕ) ^ 27 ≤ n * L := by
      have h1 : 10 ^ 7 * L * 4 * L ≤ n * L := Nat.mul_le_mul_right L hg4
      have h2 : (2 : ℕ) ^ 27 ≤ 10 ^ 7 * L * 4 * L := by
        have hLL : 4 ≤ L * L := Nat.mul_le_mul hL hL
        calc (2 : ℕ) ^ 27 ≤ 10 ^ 7 * 4 * 4 := by norm_num
          _ ≤ 10 ^ 7 * 4 * (L * L) := Nat.mul_le_mul_left _ hLL
          _ = 10 ^ 7 * L * 4 * L := by ring
      exact le_trans h2 h1
    have h27 : (2 : ℕ) ^ 27 ≤ n * L + L + 2 := le_trans hnLge (by omega)
    have hlog2 : 27 ≤ Nat.log2 (n * L + L + 2) := (Nat.le_log2 (by omega)).mpr h27
    have hlog : 27 ≤ Nat.log 2 (n * L + L + 2) := by
      rwa [Nat.log2_eq_log_two] at hlog2
    unfold W wordBits
    omega
  have hu_le : u ≤ n := by
    calc u ≤ u + ceilLog2 L + 3 := by omega
      _ ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ n := hg
  have hnle : n ≤ n * L := Nat.le_mul_of_pos_right n (by omega)
  have hLle : L ≤ n * L := Nat.le_mul_of_pos_left L hn0
  refine ⟨hW35, hn0, by omega, by omega, by omega, ?_, ?_⟩
  · exact hu_le.trans (by omega)
  · exact Nat.pow_le_pow_right (by norm_num) hW35

-- The `VumFits` bundle from the gate at every exponent (same proof as
-- `vumFits_of_gate`, with `gate_facts_any`).
set_option maxHeartbeats 800000 in
theorem vumFits_of_gate_any {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L)
    (r : Fin n → DNARead L) (g : DNARead L) : VumFits n L u r g := by
  obtain ⟨hW35, _hn0, hnP, hLP, hnLP, _huP, _⟩ := gate_facts_any hgate hL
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

/-! ## 2. The six stage theorems without `3 <= u` -/

set_option maxHeartbeats 800000 in
theorem umCode_runs_any {L n u : ℕ} (s : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) (hn : 0 < n) (hL : 2 ≤ L)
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

set_option maxHeartbeats 1000000 in
theorem vumBody_runs_any {L n u : ℕ} (s : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L)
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
    umCode_runs_any t2 g r a hn hL hfits hS2 hC2 hN2 hL2 hNL2 hRHSu2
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

set_option maxHeartbeats 1000000 in
theorem vumBody_inv_any {L n u : ℕ} (s : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L)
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
    vumBody_runs_any s g r a cb hn hL hfits hA2 hN hLr h5N h59L hNL hRHSv hRHSu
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

set_option maxHeartbeats 1200000 in
theorem vumLoop_runs_any {L n u : ℕ} (s : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L)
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
    vumBody_inv_any s g r (3 : DNA) cb hn hL hfits (by rw [hA2]; rfl) inv
  obtain ⟨t2, hR2, hA2_2, hOKV_2, hOKU_2, hinv2, hag2, hmem2⟩ :=
    vumBody_inv_any t1 g r (2 : DNA) cb hn hL hfits (by rw [hA2_1]; rfl) hinv1
  obtain ⟨t3, hR3, hA2_3, hOKV_3, hOKU_3, hinv3, hag3, hmem3⟩ :=
    vumBody_inv_any t2 g r (1 : DNA) cb hn hL hfits (by rw [hA2_2]; rfl) hinv2
  obtain ⟨t4, hR4, hA2_4, hOKV_4, hOKU_4, hinv4, hag4, hmem4⟩ :=
    vumBody_inv_any t3 g r (0 : DNA) cb hn hL hfits (by rw [hA2_3]; rfl) hinv3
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

theorem vumPre_runs_any {L n u : ℕ} (s : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L)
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

theorem vumCode_runs_any {L n u : ℕ} (s : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L)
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
  have hfits : VumFits n L u r g := vumFits_of_gate_any hgate hL r g
  obtain ⟨t1, hR1, hA21, hOKV1, hOKU1, hinv1⟩ :=
    vumPre_runs_any s g r cb hn hL hfits hN hLr hV hOne hSumB hSqB hCntG hcb4 hCnt hAcc
  obtain ⟨t2, hR2, hKV, hKU, _hA22, hag2, _hmem2⟩ :=
    vumLoop_runs_any t1 g r cb hn hL hfits hA21 hOKV1 hOKU1 hinv1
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

/-! ## 3. The `(S)` letter-mean stage at `3 <= u` -/

/-- `umSmallStage_runs` with `3 <= u` instead of `6 <= u`: the `(UM)` program
runs at exponent `u - 3`, which is non-negative for `u >= 3`, using the
every-exponent stage theorems above.  Cost `519`. -/
theorem umSmallStage_runs_any {L n u : ℕ} (s : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hfits : VumFits n L u r g)
    (hN : regVal s uN = n) (hLr : regVal s uL = L) (hV : regVal s uV = u - 1)
    (hOne : regVal s uOne = 1)
    (hSumB : regVal s uSumBase = n * L + 4) (hSqB : regVal s uSqBase = n * L + 8)
    (hCntG : regVal s uCntG = cb) (hcb4 : cb + 4 ≤ 2 ^ (width n L))
    (hCnt : CntMem s cb (fun a => readCount g a))
    (hAcc : AccMem s (n * L + 4) (n * L + 8) (letterSum r) (letterSqSum r)) :
    ∃ t, Runs (.seq (block vumPre) vumLoop) s t 519 ∧
      regVal t uOKU = (if umSmallConjOK hn (by omega : 0 < L) u g r then 1 else 0) := by
  have hfits' : VumFits n L (u - 3) r g := VumFits_mono (by omega) hfits
  have hV' : regVal s uV = (u - 3) + 2 := by
    rw [show (u - 3) + 2 = u - 1 by omega]
    exact hV
  obtain ⟨t1, hpre, hA2, hOKV1, hOKU1, hinv⟩ :=
    vumPre_runs_any s g r cb hn hL hfits' hN hLr hV' hOne hSumB hSqB hCntG hcb4 hCnt hAcc
  obtain ⟨t2, hloop, hOKV2, hOKU2, _, _, _⟩ :=
    vumLoop_runs_any t1 g r cb hn hL hfits' hA2 hOKV1 hOKU1 hinv
  refine ⟨t2, Runs.seq hpre hloop, ?_⟩
  have hbit : regVal t2 uOKU =
      (if umConjOK hn (by omega : 0 < L) (u - 3) g r then 1 else 0) := hOKU2
  rw [hbit]
  exact if_eq_if (by rw [umConjOK_sub_three hn (by omega) (by omega) g r])

end AssemblyP1.Noisy5BLGuardVUM
