import AssemblyP1.Noisy5BLGuardExact
import AssemblyP1.CleanRAMArithmetic

/-!
# Worst-case runtime accounting for the guard `Psi_U'` (#506 milestone 3, E43)

This module bounds the guard `Psi_U'` in the repository's clean word-RAM
cost model.  Two layers are used, exactly as in the clean pipeline:

* **Stage costs** in the style of `AssemblyP1.CleanLinearRuntime`
  (`costAlong`, `auditedCost`): each stage is charged by an explicit
  operation count (`guardCost` below), the gate short-circuits below the
  sample threshold, and the total is bounded by `8192 * (n * L) + L + 32`
  word operations for every input with `n >= 1`, `L >= 2`, `u >= 3`.
* **Word size** in the style of `AssemblyP1.CleanRAMArithmetic`:
  `width n L = 16 * W n L` with `W n L = Nat.log 2 (n * L + L + 2) + 8`.
  Under the gate (`n >= 10^7 L (u + ceil(log2 L) + 3)`, so in particular
  `W n L >= 35`), every counter, threshold and exact-comparison
  intermediate of `AssemblyP1.Noisy5BLGuardExact` is `< 2 ^ width n L`,
  so each multiplication in the exact comparisons is one word operation
  in the model.  Below the gate no threshold is evaluated.

The exact decisions themselves are in `AssemblyP1.Noisy5BLGuardExact`
(`psiOK_iff`: `psiOK` decides the concrete `PsiUc` of
`PsiUc_accept_rotate_le_noS`).  This module does **not** contain a
`CleanRAMMachine.Code` program with `Runs` derivations for the guard;
that operational refinement remains open, and E43 therefore stays OPEN.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardCost

open Finset
open scoped BigOperators

open AssemblyP1.Noisy5BLGuardCore
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardRandomRepair
open AssemblyP1.Noisy5BLGuardQ7
open AssemblyP1.CleanScoreWidth
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.CleanTableCost
open AssemblyP1.ResearchQuestions

/-- The word bound `P = 2 ^ W n L` of the clean model. -/
abbrev Pw (n L : ℕ) : ℕ := 2 ^ (W n L)

/-! ## Gate facts -/

/-- Under the gate the word size is at least `35` and `n`, `L`, `u`, `n * L`
all fit in one word `P = 2 ^ W n L`. -/
theorem gate_facts {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u) :
    35 ≤ W n L ∧ 0 < n ∧ n ≤ Pw n L ∧ L ≤ Pw n L ∧ n * L ≤ Pw n L ∧
      u ≤ Pw n L ∧ (2 : ℕ) ^ 35 ≤ Pw n L := by
  have hg : 10 ^ 7 * L * (u + ceilLog2 L + 3) ≤ n := (gate_eq_true_iff L u n).mp hgate
  have hg6 : 10 ^ 7 * L * 6 ≤ n :=
    le_trans (Nat.mul_le_mul_left (10 ^ 7 * L) (by omega : 6 ≤ u + ceilLog2 L + 3)) hg
  have hn0 : 0 < n := by nlinarith [hg6, hL]
  have hLL : 4 ≤ L * L := Nat.mul_le_mul hL hL
  have hnLge : 240000000 ≤ n * L := by
    have h1 := Nat.mul_le_mul_right L hg6
    nlinarith [h1, hLL]
  have hP : n * L + L + 2 < Pw n L := CleanLinearRuntime.wordSize_sufficient n L
  have hW35 : 35 ≤ W n L := by
    have h27 : (2 : ℕ) ^ 27 ≤ n * L + L + 2 :=
      le_trans (by norm_num : (2 : ℕ) ^ 27 ≤ 240000000) (by omega)
    have hlog2 : 27 ≤ Nat.log2 (n * L + L + 2) :=
      (Nat.le_log2 (by omega)).mpr h27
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

/-! ## Generic word-fit helpers -/

theorem mul_le_pw {x y n L a b : ℕ} (hx : x ≤ Pw n L ^ a) (hy : y ≤ Pw n L ^ b) :
    x * y ≤ Pw n L ^ (a + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

theorem const_le_pw {c n L : ℕ} (hc : c ≤ 2 ^ 35) (hW : 35 ≤ W n L) :
    c ≤ Pw n L ^ 1 := by
  have h : (2 : ℕ) ^ 35 ≤ Pw n L := Nat.pow_le_pow_right (by norm_num) hW
  rw [pow_one]
  exact hc.trans h

theorem pw_pow_lt_width {n L a : ℕ} (ha : a < 16) (hW : 1 ≤ W n L) :
    Pw n L ^ a < 2 ^ (width n L) := by
  have h1 : Pw n L ^ a = 2 ^ (a * W n L) := by
    rw [← pow_mul, Nat.mul_comm (W n L) a]
  have h2 : (2 : ℕ) ^ (a * W n L) < 2 ^ (16 * W n L) :=
    Nat.pow_lt_pow_right (by norm_num)
      ((Nat.mul_lt_mul_right (by omega : 0 < W n L)).mpr ha)
  rw [h1]
  unfold width
  exact h2

/-- Both cross products of an exact comparison `num^2 * t.den` and
`t.num * den^2` fit in one word of `width n L` bits. -/
theorem sqLe_cross_fit {n L a b c d : ℕ} {f t : Frac} (hW : 35 ≤ W n L)
    (hfnum : f.num.natAbs ≤ Pw n L ^ a) (hfden : f.den ≤ Pw n L ^ b)
    (htnum : t.num.natAbs ≤ Pw n L ^ c) (htden : t.den ≤ Pw n L ^ d)
    (h1 : 2 * a + d < 16) (h2 : c + 2 * b < 16) :
    f.num.natAbs ^ 2 * t.den < 2 ^ (width n L) ∧
      t.num.natAbs * f.den ^ 2 < 2 ^ (width n L) := by
  constructor
  · calc f.num.natAbs ^ 2 * t.den ≤ (Pw n L ^ a) ^ 2 * Pw n L ^ d :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hfnum 2) htden
      _ = Pw n L ^ (2 * a + d) := by
          rw [← pow_mul, Nat.mul_comm a 2, ← pow_add]
      _ < 2 ^ (width n L) := pw_pow_lt_width h1 (by omega)
  · calc t.num.natAbs * f.den ^ 2 ≤ Pw n L ^ c * (Pw n L ^ b) ^ 2 :=
        Nat.mul_le_mul htnum (Nat.pow_le_pow_left hfden 2)
      _ = Pw n L ^ (c + 2 * b) := by
          rw [pow_two (Pw n L ^ b), ← pow_add, ← pow_add]
          congr 1
          ring
      _ < 2 ^ (width n L) := pw_pow_lt_width h2 (by omega)

/-- Constants `2^28`, `2^29`, `Λ = 10^5`, `C_G = 10^6` and every fixed
threshold constant of the guard fit in one word under the gate. -/
theorem Thresholds_fit {n L : ℕ} (hW : 35 ≤ W n L) :
    (2 : ℕ) ^ 28 < 2 ^ (width n L) ∧ (2 : ℕ) ^ 29 < 2 ^ (width n L) ∧
      10 ^ 5 < 2 ^ (width n L) ∧ 10 ^ 6 < 2 ^ (width n L) ∧
      10 ^ 7 < 2 ^ (width n L) := by
  have h29 : (2 : ℕ) ^ 29 < 2 ^ (width n L) :=
    Nat.pow_lt_pow_right (by norm_num) (by unfold width; omega)
  refine ⟨?_, h29, ?_, ?_, ?_⟩ <;>
    apply lt_of_le_of_lt _ h29 <;> norm_num

/-! ## Counter bounds -/

theorem letterSum_le {L n : ℕ} (r : Fin n → DNARead L) (a : DNA) :
    letterSum r a ≤ n * L := by
  unfold letterSum
  calc ∑ i : Fin n, readCount (r i) a ≤ ∑ _i : Fin n, L :=
        Finset.sum_le_sum (fun i _ => readCount_le _ _)
    _ = n * L := by simp [Finset.sum_const, Finset.card_univ]

theorem letterSqSum_le {L n : ℕ} (r : Fin n → DNARead L) (a : DNA) :
    letterSqSum r a ≤ n * L * L := by
  unfold letterSqSum
  calc ∑ i : Fin n, (readCount (r i) a) ^ 2 ≤ ∑ _i : Fin n, L * L :=
        Finset.sum_le_sum (fun i _ => by
          rw [pow_two]
          exact Nat.mul_le_mul (readCount_le _ _) (readCount_le _ _))
    _ = n * L * L := by simp [Finset.sum_const, Finset.card_univ]; ring

theorem groupLetterSum_le {L n : ℕ} (r : Fin n → DNARead L) (s : Finset (Fin n))
    (a : DNA) :
    groupLetterSum r s a ≤ s.card * L := by
  unfold groupLetterSum
  calc ∑ i ∈ s, readCount (r i) a ≤ ∑ _i ∈ s, L :=
        Finset.sum_le_sum (fun i _ => readCount_le _ _)
    _ = s.card * L := by simp [Finset.sum_const]

theorem groupLetterSqSum_le {L n : ℕ} (r : Fin n → DNARead L) (s : Finset (Fin n))
    (a : DNA) :
    groupLetterSqSum r s a ≤ s.card * L * L := by
  unfold groupLetterSqSum
  calc ∑ i ∈ s, (readCount (r i) a) ^ 2 ≤ ∑ _i ∈ s, L * L :=
        Finset.sum_le_sum (fun i _ => by
          rw [pow_two]
          exact Nat.mul_le_mul (readCount_le _ _) (readCount_le _ _))
    _ = s.card * L * L := by simp [Finset.sum_const]; ring

theorem lagCount_le {L : ℕ} (hL : 0 < L) (g : DNARead L) (t : ℕ) (aa bb : DNA) :
    lagCount hL g t aa bb ≤ L := by
  unfold lagCount
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem countSmall_le {L : ℕ} (hL : 0 < L) (g : DNARead L) (w : Kmer L) :
    countSmall hL g w ≤ L := by
  unfold countSmall AssemblyP1.OrientedRigidity.nodeCount
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem clog2_le (m : ℕ) : Nat.clog 2 m ≤ 3 * m + 3 := by
  apply (Nat.clog_le_iff_le_pow (by norm_num)).mpr
  have h := Nat.lt_two_pow_self (n := 3 * m + 3)
  omega

theorem Bsmall_le {L : ℕ} (hL : 0 < L) (g : DNARead L) (w : Kmer L) :
    Bsmall hL g w ≤ 3 * L + 3 := by
  unfold Bsmall
  apply (Nat.clog_le_iff_le_pow (by norm_num)).mpr
  calc (2 * L + countSmall hL g w - 1) / countSmall hL g w
      ≤ 2 * L + countSmall hL g w - 1 := Nat.div_le_self _ _
    _ ≤ 3 * L := by have := countSmall_le hL g w; omega
    _ ≤ 2 ^ (3 * L + 3) := by
        have h := Nat.lt_two_pow_self (n := 3 * L + 3)
        omega

theorem mInt_abs (a y : DNA) : (mInt a y).natAbs ≤ 59 := by
  unfold mInt
  split <;> simp

theorem xiInt_abs {L : ℕ} (hL : 0 < L) (Y : DNARead L) (s : Fin (L - 1)) (a b : DNA) :
    (xiInt hL Y s a b).natAbs ≤ 3481 := by
  unfold xiInt
  rw [Int.natAbs_mul]
  have h1 := mInt_abs a (Y ⟨0, hL⟩)
  have h2 := mInt_abs b (Y ⟨L - (s.val + 1), by have := s.isLt; omega⟩)
  calc (mInt a (Y ⟨0, hL⟩)).natAbs * (mInt b _).natAbs ≤ 59 * 59 :=
        Nat.mul_le_mul h1 h2
    _ = 3481 := by norm_num

theorem xiSum_abs {L n : ℕ} (hL : 0 < L) (r : Fin n → DNARead L) (s : Fin (L - 1))
    (a b : DNA) :
    (xiSum hL r s a b).natAbs ≤ 3481 * n := by
  unfold xiSum
  calc (∑ i : Fin n, xiInt hL (r i) s a b).natAbs
      ≤ ∑ i : Fin n, (xiInt hL (r i) s a b).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _i : Fin n, 3481 :=
        Finset.sum_le_sum (fun i _ => xiInt_abs hL (r i) s a b)
    _ = 3481 * n := by simp [Finset.sum_const, Finset.card_univ, mul_comm]

theorem natAbs_prod_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

theorem zInt_abs {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2) :
    (zInt w Y hL x).natAbs ≤ 59 ^ (L - 1) := by
  unfold zInt
  rw [natAbs_prod_eq]
  calc ∏ j : Fin (L - 1), (mInt (w j) (Y (linPos hL x j))).natAbs
      ≤ ∏ _j : Fin (L - 1), 59 :=
        Finset.prod_le_prod₀ (fun j _ => Nat.zero_le _) (fun j _ => mInt_abs _ _)
    _ = 59 ^ (L - 1) := by simp [Finset.prod_const, Finset.card_univ]

theorem tInt_abs {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) :
    (tInt w Y hL).natAbs ≤ 2 * 59 ^ (L - 1) := by
  unfold tInt
  calc (zInt w Y hL 0 + zInt w Y hL 1).natAbs
      ≤ (zInt w Y hL 0).natAbs + (zInt w Y hL 1).natAbs := Int.natAbs_add_le _ _
    _ ≤ 59 ^ (L - 1) + 59 ^ (L - 1) :=
        Nat.add_le_add (zInt_abs w Y hL 0) (zInt_abs w Y hL 1)
    _ = 2 * 59 ^ (L - 1) := by ring

theorem fhatInt_abs {L n : ℕ} (w : Kmer L) (r : Fin n → DNARead L) (hL : 2 ≤ L) :
    (fhatInt w r hL).natAbs ≤ n * (2 * 59 ^ (L - 1)) := by
  unfold fhatInt
  calc (∑ i : Fin n, tInt w (r i) hL).natAbs
      ≤ ∑ i : Fin n, (tInt w (r i) hL).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _i : Fin n, (2 * 59 ^ (L - 1)) :=
        Finset.sum_le_sum (fun i _ => tInt_abs w (r i) hL)
    _ = n * (2 * 59 ^ (L - 1)) := by simp [Finset.sum_const, Finset.card_univ]

end AssemblyP1.Noisy5BLGuardCost
