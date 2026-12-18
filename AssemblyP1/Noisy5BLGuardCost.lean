import AssemblyP1.Noisy5BLGuardExact
import AssemblyP1.CleanRAMArithmetic

/-!
# Worst-case runtime accounting for the guard `Psi_U'` (#506 milestone 3, E43)

This module bounds the guard `Psi_U'` in the repository's clean word-RAM
cost model.  Two layers are used, exactly as in the clean pipeline:

* **Stage costs** in the style of `AssemblyP1.CleanLinearRuntime`
  (`costAlong`, `auditedCost`): each stage is charged by an explicit
  operation count (`guardCost` below), the gate short-circuits below the
  sample threshold, and the total is bounded by `1024 * (n * L) + L + 64`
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

/-- The width and size facts consumed by the `(S)` chain.  It is exactly
`gate_facts`' seven facts plus the three arithmetic consequences the chain
uses (`u ≤ n`, `L ≤ n`, `L (u + ceil(log2 L) + 3) ≤ n`).  It is implied both
by the strong gate at `u` (`GateFacts.of_gate`) and by the weak gate
`gateSmall` at `u` for `34 ≤ u` (`GateFacts.of_gateSmall`, in
`Noisy5BLGuardRAM24`). -/
structure GateFacts (n L u : ℕ) : Prop where
  hW : 35 ≤ W n L
  hn0 : 0 < n
  hnP : n ≤ Pw n L
  hLP : L ≤ Pw n L
  hnLP : n * L ≤ Pw n L
  huP : u ≤ Pw n L
  h235 : (2 : ℕ) ^ 35 ≤ Pw n L
  huN : u ≤ n
  hLN : L ≤ n
  hLc : L * (u + ceilLog2 L + 3) ≤ n

theorem GateFacts.toTuple {n L u : ℕ} (h : GateFacts n L u) :
    35 ≤ W n L ∧ 0 < n ∧ n ≤ Pw n L ∧ L ≤ Pw n L ∧ n * L ≤ Pw n L ∧
      u ≤ Pw n L ∧ (2 : ℕ) ^ 35 ≤ Pw n L :=
  ⟨h.hW, h.hn0, h.hnP, h.hLP, h.hnLP, h.huP, h.h235⟩

theorem GateFacts.of_gate {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L)
    (hu : 3 ≤ u) : GateFacts n L u := by
  have h7 := gate_facts hgate hL hu
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h235⟩ := h7
  have hg : 10 ^ 7 * L * (u + ceilLog2 L + 3) ≤ n := (gate_eq_true_iff L u n).mp hgate
  have huN : u ≤ n := by
    calc u ≤ u + ceilLog2 L + 3 := by omega
      _ ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) :=
          Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ n := hg
  have hLN : L ≤ n := by
    calc L = 1 * L := by ring
      _ ≤ 10 ^ 7 * L := Nat.mul_le_mul_right L (by norm_num)
      _ ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ n := hg
  have hLc : L * (u + ceilLog2 L + 3) ≤ n := by
    calc L * (u + ceilLog2 L + 3) = 1 * (L * (u + ceilLog2 L + 3)) := by ring
      _ ≤ 10 ^ 7 * (L * (u + ceilLog2 L + 3)) :=
          Nat.mul_le_mul_right _ (by norm_num)
      _ = 10 ^ 7 * L * (u + ceilLog2 L + 3) := by ring
      _ ≤ n := hg
  exact ⟨hW, hn0, hnP, hLP, hnLP, huP, h235, huN, hLN, hLc⟩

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

/-! ## Per-stage word-fit -/

theorem intNatAbs_sub_le (a b : ℤ) : (a - b).natAbs ≤ a.natAbs + b.natAbs := by
  rw [sub_eq_add_neg]
  calc (a + -b).natAbs ≤ a.natAbs + (-b).natAbs := Int.natAbs_add_le _ _
    _ = a.natAbs + b.natAbs := by rw [Int.natAbs_neg]

theorem two_le_pw {n L : ℕ} (hW : 35 ≤ W n L) : 2 ≤ Pw n L :=
  le_trans (by norm_num : (2 : ℕ) ≤ 2 ^ 35) (Nat.pow_le_pow_right (by norm_num) hW)

theorem two_mul_pw_le {n L k : ℕ} (hW : 35 ≤ W n L) :
    2 * Pw n L ^ k ≤ Pw n L ^ (k + 1) := by
  calc 2 * Pw n L ^ k ≤ Pw n L * Pw n L ^ k :=
        Nat.mul_le_mul_right _ (two_le_pw hW)
    _ = Pw n L ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]

theorem add_le_pw_succ {x y n L a : ℕ} (hW : 35 ≤ W n L)
    (hx : x ≤ Pw n L ^ a) (hy : y ≤ Pw n L ^ a) :
    x + y ≤ Pw n L ^ (a + 1) := by
  have h := Nat.add_le_add hx hy
  have he : Pw n L ^ a + Pw n L ^ a = 2 * Pw n L ^ a := by ring
  exact h.trans (he ▸ two_mul_pw_le hW (k := a))

theorem le_pw_of_le {x n L a b : ℕ} (h : a ≤ b) (hx : x ≤ Pw n L ^ a) :
    x ≤ Pw n L ^ b :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) h)

theorem varInnerAbs_le {L n u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (r : Fin n → DNARead L) (a : DNA) :
    ((n : ℤ) * (letterSqSum r a : ℤ) - (letterSum r a : ℤ) ^ 2).natAbs ≤ Pw n L ^ 4 := by
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h35P⟩ := gate_facts hgate hL hu
  have hn1 : n ≤ Pw n L ^ 1 := by rwa [pow_one]
  have hs1 : letterSum r a ≤ Pw n L := (letterSum_le r a).trans hnLP
  have hsq2 : letterSqSum r a ≤ Pw n L ^ 2 := by
    calc letterSqSum r a ≤ n * L * L := letterSqSum_le r a
      _ ≤ Pw n L ^ 1 * Pw n L ^ 1 := Nat.mul_le_mul (by rwa [pow_one]) (by rwa [pow_one])
      _ = Pw n L ^ 2 := by rw [← pow_add]
  calc ((n : ℤ) * (letterSqSum r a : ℤ) - (letterSum r a : ℤ) ^ 2).natAbs
      ≤ ((n : ℤ) * (letterSqSum r a : ℤ)).natAbs + ((letterSum r a : ℤ) ^ 2).natAbs :=
        intNatAbs_sub_le _ _
    _ = n * letterSqSum r a + (letterSum r a) ^ 2 := by
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast,
          Int.natAbs_natCast]
    _ ≤ Pw n L ^ 3 + Pw n L ^ 2 :=
        Nat.add_le_add (mul_le_pw hn1 hsq2) (Nat.pow_le_pow_left hs1 2)
    _ ≤ Pw n L ^ 3 + Pw n L ^ 3 :=
        Nat.add_le_add_left (le_pw_of_le (a := 2) (b := 3) (by norm_num) le_rfl) _
    _ ≤ Pw n L ^ 4 := add_le_pw_succ (a := 3) hW le_rfl le_rfl

theorem varLinAbs_le {L n : ℕ} (hW : 35 ≤ W n L) (hLP : L ≤ Pw n L)
    (g : DNARead L) (a : DNA) :
    (112 * (readCount g a : ℤ) + 59 * (L : ℤ)).natAbs ≤ Pw n L ^ 3 := by
  have hc1 : readCount g a ≤ Pw n L ^ 1 := by
    rw [pow_one]
    exact (readCount_le g a).trans hLP
  have hL1 : L ≤ Pw n L ^ 1 := by rwa [pow_one]
  calc (112 * (readCount g a : ℤ) + 59 * (L : ℤ)).natAbs
      ≤ (112 * (readCount g a : ℤ)).natAbs + (59 * (L : ℤ)).natAbs :=
        Int.natAbs_add_le _ _
    _ = 112 * readCount g a + 59 * L := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        rfl
    _ ≤ Pw n L ^ 2 + Pw n L ^ 2 := by
        apply Nat.add_le_add
        · exact le_pw_of_le (by norm_num)
            (mul_le_pw (const_le_pw (by norm_num) hW) hc1)
        · exact le_pw_of_le (by norm_num)
            (mul_le_pw (const_le_pw (by norm_num) hW) hL1)
    _ ≤ Pw n L ^ 3 := add_le_pw_succ (a := 2) hW le_rfl le_rfl

set_option maxHeartbeats 1000000 in
/-- `(V)` fit: `varDiff` numerator `≤ Pw^6`, denominator `≤ Pw^3`;
`tauVSq` numerator `≤ Pw^6`, denominator `≤ Pw^2`; both cross products
fit in `width`. -/
theorem varFit {L n u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hn : 0 < n) (g : DNARead L) (r : Fin n → DNARead L) (a : DNA) :
    (varDiff hn g r a).num.natAbs ≤ Pw n L ^ 6 ∧ (varDiff hn g r a).den ≤ Pw n L ^ 3 ∧
      (tauVSq L n (u + 2) hn).num.natAbs ≤ Pw n L ^ 6 ∧
      (tauVSq L n (u + 2) hn).den ≤ Pw n L ^ 2 ∧
      (varDiff hn g r a).num.natAbs ^ 2 * (tauVSq L n (u + 2) hn).den <
        2 ^ (width n L) ∧
      (tauVSq L n (u + 2) hn).num.natAbs * (varDiff hn g r a).den ^ 2 <
        2 ^ (width n L) := by
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h35P⟩ := gate_facts hgate hL hu
  have hc : ∀ c : ℕ, c ≤ 2 ^ 35 → c ≤ Pw n L ^ 1 := fun c hc => const_le_pw hc hW
  have hn1 : n ≤ Pw n L ^ 1 := by rwa [pow_one]
  have hterm1 : (3600 * ((n : ℤ) * (letterSqSum r a : ℤ) -
      (letterSum r a : ℤ) ^ 2)).natAbs ≤ Pw n L ^ 5 := by
    calc (3600 * ((n : ℤ) * (letterSqSum r a : ℤ) - (letterSum r a : ℤ) ^ 2)).natAbs
        = 3600 * ((n : ℤ) * (letterSqSum r a : ℤ) - (letterSum r a : ℤ) ^ 2).natAbs := by
          rw [Int.natAbs_mul]
          rfl
      _ ≤ Pw n L ^ 1 * Pw n L ^ 4 :=
          Nat.mul_le_mul (hc 3600 (by norm_num)) (varInnerAbs_le hgate hL hu r a)
      _ = Pw n L ^ 5 := by rw [← pow_add]
  have hterm2 : ((n : ℤ) ^ 2 * (112 * (readCount g a : ℤ) + 59 * (L : ℤ))).natAbs ≤
      Pw n L ^ 5 := by
    calc ((n : ℤ) ^ 2 * (112 * (readCount g a : ℤ) + 59 * (L : ℤ))).natAbs
        = n ^ 2 * (112 * (readCount g a : ℤ) + 59 * (L : ℤ)).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      _ ≤ Pw n L ^ 2 * Pw n L ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hnP 2) (varLinAbs_le hW hLP g a)
      _ = Pw n L ^ 5 := by rw [← pow_add]
  have hnum : (varDiff hn g r a).num.natAbs ≤ Pw n L ^ 6 := by
    have h : (varDiff hn g r a).num =
        3600 * ((n : ℤ) * (letterSqSum r a : ℤ) - (letterSum r a : ℤ) ^ 2) -
          (n : ℤ) ^ 2 * (112 * (readCount g a : ℤ) + 59 * (L : ℤ)) := rfl
    rw [h]
    calc (3600 * ((n : ℤ) * (letterSqSum r a : ℤ) - (letterSum r a : ℤ) ^ 2) -
          (n : ℤ) ^ 2 * (112 * (readCount g a : ℤ) + 59 * (L : ℤ))).natAbs
        ≤ (3600 * ((n : ℤ) * (letterSqSum r a : ℤ) - (letterSum r a : ℤ) ^ 2)).natAbs +
          ((n : ℤ) ^ 2 * (112 * (readCount g a : ℤ) + 59 * (L : ℤ))).natAbs :=
          intNatAbs_sub_le _ _
      _ ≤ Pw n L ^ 5 + Pw n L ^ 5 := Nat.add_le_add hterm1 hterm2
      _ ≤ Pw n L ^ 6 := add_le_pw_succ (a := 5) hW le_rfl le_rfl
  have hden : (varDiff hn g r a).den ≤ Pw n L ^ 3 := by
    have h : (varDiff hn g r a).den = 3600 * n ^ 2 := rfl
    rw [h]
    calc 3600 * n ^ 2 ≤ Pw n L ^ 1 * Pw n L ^ 2 :=
          Nat.mul_le_mul (hc 3600 (by norm_num)) (Nat.pow_le_pow_left hnP 2)
      _ = Pw n L ^ 3 := by rw [← pow_add]
  have htnum : (tauVSq L n (u + 2) hn).num.natAbs ≤ Pw n L ^ 6 := by
    have h : (tauVSq L n (u + 2) hn).num = 9 * (L : ℤ) ^ 3 * ((u + 2 : ℕ) : ℤ) := rfl
    rw [h]
    have hv : u + 2 ≤ Pw n L ^ 2 := by
      calc u + 2 ≤ Pw n L + Pw n L := Nat.add_le_add huP (two_le_pw hW)
        _ = 2 * Pw n L ^ 1 := by rw [pow_one]; ring
        _ ≤ Pw n L ^ 2 := two_mul_pw_le hW
    calc (9 * (L : ℤ) ^ 3 * ((u + 2 : ℕ) : ℤ)).natAbs
        = 9 * L ^ 3 * (u + 2) := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
            Int.natAbs_natCast]
          rfl
      _ ≤ Pw n L ^ 1 * Pw n L ^ 3 * Pw n L ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (hc 9 (by norm_num))
            (Nat.pow_le_pow_left hLP 3)) hv
      _ = Pw n L ^ 6 := by rw [← pow_add, ← pow_add]
  have htden : (tauVSq L n (u + 2) hn).den ≤ Pw n L ^ 2 := by
    have h : (tauVSq L n (u + 2) hn).den = 5 * n := rfl
    rw [h]
    calc 5 * n ≤ Pw n L ^ 1 * Pw n L ^ 1 :=
          Nat.mul_le_mul (hc 5 (by norm_num)) hn1
      _ = Pw n L ^ 2 := by rw [← pow_add]
  obtain ⟨hc1, hc2⟩ := sqLe_cross_fit hW hnum hden htnum htden (by norm_num) (by norm_num)
  exact ⟨hnum, hden, htnum, htden, hc1, hc2⟩

set_option maxHeartbeats 1000000 in
/-- `(UM)` fit. -/
theorem umFit {L n u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hn : 0 < n) (hL0 : 0 < L) (g : DNARead L) (r : Fin n → DNARead L) (a : DNA) :
    (umDiff hn hL0 g r a).num.natAbs ≤ Pw n L ^ 5 ∧ (umDiff hn hL0 g r a).den ≤ Pw n L ^ 2 ∧
      (tauUMSq L n u hn hL0).num.natAbs ≤ Pw n L ^ 3 ∧
      (tauUMSq L n u hn hL0).den ≤ Pw n L ^ 1 ∧
      (umDiff hn hL0 g r a).num.natAbs ^ 2 * (tauUMSq L n u hn hL0).den <
        2 ^ (width n L) ∧
      (tauUMSq L n u hn hL0).num.natAbs * (umDiff hn hL0 g r a).den ^ 2 <
        2 ^ (width n L) := by
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h35P⟩ := gate_facts hgate hL hu
  have hc : ∀ c : ℕ, c ≤ 2 ^ 35 → c ≤ Pw n L ^ 1 := fun c hc => const_le_pw hc hW
  have hn1 : n ≤ Pw n L ^ 1 := by rwa [pow_one]
  have hL1 : L ≤ Pw n L ^ 1 := by rwa [pow_one]
  have hs1 : letterSum r a ≤ Pw n L ^ 1 :=
    (letterSum_le r a).trans (by rwa [pow_one])
  have hc1 : readCount g a ≤ Pw n L ^ 1 := by
    rw [pow_one]
    exact (readCount_le g a).trans hLP
  have ht1 : (900 * (letterSum r a : ℤ)).natAbs ≤ Pw n L ^ 2 := by
    calc (900 * (letterSum r a : ℤ)).natAbs = 900 * letterSum r a := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          rfl
      _ ≤ Pw n L ^ 1 * Pw n L ^ 1 := Nat.mul_le_mul (hc 900 (by norm_num)) hs1
      _ = Pw n L ^ 2 := by rw [← pow_add]
  have ht2 : (840 * (n : ℤ) * (readCount g a : ℤ)).natAbs ≤ Pw n L ^ 3 := by
    calc (840 * (n : ℤ) * (readCount g a : ℤ)).natAbs
        = 840 * n * readCount g a := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
          rfl
      _ ≤ Pw n L ^ 1 * Pw n L ^ 1 * Pw n L ^ 1 :=
          Nat.mul_le_mul (Nat.mul_le_mul (hc 840 (by norm_num)) hn1) hc1
      _ = Pw n L ^ 3 := by rw [← pow_add, ← pow_add]
  have ht3 : (15 * (n : ℤ) * (L : ℤ)).natAbs ≤ Pw n L ^ 3 := by
    calc (15 * (n : ℤ) * (L : ℤ)).natAbs = 15 * n * L := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
          rfl
      _ ≤ Pw n L ^ 1 * Pw n L ^ 1 * Pw n L ^ 1 :=
          Nat.mul_le_mul (Nat.mul_le_mul (hc 15 (by norm_num)) hn1) hL1
      _ = Pw n L ^ 3 := by rw [← pow_add, ← pow_add]
  have hd1 : (900 * (letterSum r a : ℤ) - 840 * (n : ℤ) * (readCount g a : ℤ)).natAbs ≤
      Pw n L ^ 4 := by
    calc (900 * (letterSum r a : ℤ) - 840 * (n : ℤ) * (readCount g a : ℤ)).natAbs
        ≤ (900 * (letterSum r a : ℤ)).natAbs +
          (840 * (n : ℤ) * (readCount g a : ℤ)).natAbs := intNatAbs_sub_le _ _
      _ ≤ Pw n L ^ 3 + Pw n L ^ 3 :=
          Nat.add_le_add (le_pw_of_le (a := 2) (b := 3) (by norm_num) ht1) ht2
      _ ≤ Pw n L ^ 4 := add_le_pw_succ (a := 3) hW le_rfl le_rfl
  have hnum : (umDiff hn hL0 g r a).num.natAbs ≤ Pw n L ^ 5 := by
    have h : (umDiff hn hL0 g r a).num =
        900 * (letterSum r a : ℤ) - 840 * (n : ℤ) * (readCount g a : ℤ) -
          15 * (n : ℤ) * (L : ℤ) := rfl
    rw [h]
    calc (900 * (letterSum r a : ℤ) - 840 * (n : ℤ) * (readCount g a : ℤ) -
          15 * (n : ℤ) * (L : ℤ)).natAbs
        ≤ (900 * (letterSum r a : ℤ) - 840 * (n : ℤ) * (readCount g a : ℤ)).natAbs +
          (15 * (n : ℤ) * (L : ℤ)).natAbs := intNatAbs_sub_le _ _
      _ ≤ Pw n L ^ 4 + Pw n L ^ 4 :=
          Nat.add_le_add hd1 (le_pw_of_le (a := 3) (b := 4) (by norm_num) ht3)
      _ ≤ Pw n L ^ 5 := add_le_pw_succ (a := 4) hW le_rfl le_rfl
  have hden : (umDiff hn hL0 g r a).den ≤ Pw n L ^ 2 := by
    have h : (umDiff hn hL0 g r a).den = 900 * n * L := rfl
    rw [h]
    have he : 900 * n * L = 900 * (n * L) := by ring
    rw [he]
    calc 900 * (n * L) ≤ Pw n L ^ 1 * Pw n L ^ 1 :=
          Nat.mul_le_mul (hc 900 (by norm_num)) (by rwa [pow_one])
      _ = Pw n L ^ 2 := by rw [← pow_add]
  have htnum : (tauUMSq L n u hn hL0).num.natAbs ≤ Pw n L ^ 3 := by
    have h : (tauUMSq L n u hn hL0).num = 256 * ((u : ℤ) + 3) := rfl
    rw [h]
    have hv : ((u : ℤ) + 3).natAbs ≤ Pw n L ^ 2 := by
      calc ((u : ℤ) + 3).natAbs ≤ (u : ℤ).natAbs + (3 : ℤ).natAbs :=
            Int.natAbs_add_le _ _
        _ = u + 3 := by
            rw [Int.natAbs_natCast]
            rfl
        _ ≤ Pw n L + Pw n L := Nat.add_le_add huP (by
            calc (3 : ℕ) ≤ 2 ^ 35 := by norm_num
              _ ≤ Pw n L := Nat.pow_le_pow_right (by norm_num) hW)
        _ = 2 * Pw n L ^ 1 := by rw [pow_one]; ring
        _ ≤ Pw n L ^ 2 := two_mul_pw_le hW
    calc (256 * ((u : ℤ) + 3)).natAbs = 256 * ((u : ℤ) + 3).natAbs := by
          rw [Int.natAbs_mul]
          rfl
      _ ≤ Pw n L ^ 1 * Pw n L ^ 2 := Nat.mul_le_mul (hc 256 (by norm_num)) hv
      _ = Pw n L ^ 3 := by rw [← pow_add]
  have htden : (tauUMSq L n u hn hL0).den ≤ Pw n L ^ 1 := by
    have h : (tauUMSq L n u hn hL0).den = n * L := rfl
    rw [h, pow_one]
    exact hnLP
  obtain ⟨hc1, hc2⟩ := sqLe_cross_fit hW hnum hden htnum htden (by norm_num) (by norm_num)
  exact ⟨hnum, hden, htnum, htden, hc1, hc2⟩

set_option maxHeartbeats 1000000 in
/-- `(BND)` fit. -/
theorem bndFit {L n u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hn : 0 < n) (hL0 : 0 < L) (g : DNARead L) (r : Fin n → DNARead L)
    (s : Fin (L - 1)) (a b : DNA) :
    (bndDiff hn hL0 g r s a b).num.natAbs ≤ Pw n L ^ 5 ∧
      (bndDiff hn hL0 g r s a b).den ≤ Pw n L ^ 2 ∧
      (tauBSq L n u hn).num.natAbs ≤ Pw n L ^ 5 ∧ (tauBSq L n u hn).den ≤ Pw n L ^ 1 ∧
      (bndDiff hn hL0 g r s a b).num.natAbs ^ 2 * (tauBSq L n u hn).den <
        2 ^ (width n L) ∧
      (tauBSq L n u hn).num.natAbs * (bndDiff hn hL0 g r s a b).den ^ 2 <
        2 ^ (width n L) := by
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h35P⟩ := gate_facts hgate hL hu
  have hc : ∀ c : ℕ, c ≤ 2 ^ 35 → c ≤ Pw n L ^ 1 := fun c hc => const_le_pw hc hW
  have hn1 : n ≤ Pw n L ^ 1 := by rwa [pow_one]
  have hL1 : L ≤ Pw n L ^ 1 := by rwa [pow_one]
  have hxi : (xiSum hL0 r s a b).natAbs ≤ Pw n L ^ 2 := by
    calc (xiSum hL0 r s a b).natAbs ≤ 3481 * n := xiSum_abs hL0 r s a b
      _ ≤ Pw n L ^ 1 * Pw n L ^ 1 := Nat.mul_le_mul (hc 3481 (by norm_num)) hn1
      _ = Pw n L ^ 2 := by rw [← pow_add]
  have hlag : lagCount hL0 g (s.val + 1) b a ≤ Pw n L ^ 1 := by
    rw [pow_one]
    exact (lagCount_le hL0 g _ b a).trans hLP
  have ht1 : ((L : ℤ) * xiSum hL0 r s a b).natAbs ≤ Pw n L ^ 3 := by
    calc ((L : ℤ) * xiSum hL0 r s a b).natAbs = L * (xiSum hL0 r s a b).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ Pw n L ^ 1 * Pw n L ^ 2 := Nat.mul_le_mul hL1 hxi
      _ = Pw n L ^ 3 := by rw [← pow_add]
  have ht2 : (3136 * (n : ℤ) * (lagCount hL0 g (s.val + 1) b a : ℤ)).natAbs ≤ Pw n L ^ 3 := by
    calc (3136 * (n : ℤ) * (lagCount hL0 g (s.val + 1) b a : ℤ)).natAbs
        = 3136 * n * lagCount hL0 g (s.val + 1) b a := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
          rfl
      _ ≤ Pw n L ^ 1 * Pw n L ^ 1 * Pw n L ^ 1 :=
          Nat.mul_le_mul (Nat.mul_le_mul (hc 3136 (by norm_num)) hn1) hlag
      _ = Pw n L ^ 3 := by rw [← pow_add, ← pow_add]
  have hnum : (bndDiff hn hL0 g r s a b).num.natAbs ≤ Pw n L ^ 5 := by
    have h : (bndDiff hn hL0 g r s a b).num =
        (L : ℤ) * xiSum hL0 r s a b -
          3136 * (n : ℤ) * (lagCount hL0 g (s.val + 1) b a : ℤ) := rfl
    rw [h]
    calc ((L : ℤ) * xiSum hL0 r s a b -
          3136 * (n : ℤ) * (lagCount hL0 g (s.val + 1) b a : ℤ)).natAbs
        ≤ ((L : ℤ) * xiSum hL0 r s a b).natAbs +
          (3136 * (n : ℤ) * (lagCount hL0 g (s.val + 1) b a : ℤ)).natAbs :=
          intNatAbs_sub_le _ _
      _ ≤ Pw n L ^ 3 + Pw n L ^ 3 := Nat.add_le_add ht1 ht2
      _ ≤ Pw n L ^ 4 := add_le_pw_succ (a := 3) hW le_rfl le_rfl
      _ ≤ Pw n L ^ 5 := le_pw_of_le (by norm_num) le_rfl
  have hden : (bndDiff hn hL0 g r s a b).den ≤ Pw n L ^ 2 := by
    have h : (bndDiff hn hL0 g r s a b).den = 3136 * n * L := rfl
    have he : 3136 * n * L = 3136 * (n * L) := by ring
    rw [h, he]
    calc 3136 * (n * L) ≤ Pw n L ^ 1 * Pw n L ^ 1 :=
          Nat.mul_le_mul (hc 3136 (by norm_num)) (by rwa [pow_one])
      _ = Pw n L ^ 2 := by rw [← pow_add]
  have hclog : ceilLog2 (16 * L) ≤ Pw n L ^ 3 := by
    have h1 : Nat.clog 2 (16 * L) ≤ 48 * L + 3 := by
      have h := clog2_le (16 * L)
      calc Nat.clog 2 (16 * L) ≤ 3 * (16 * L) + 3 := h
        _ = 48 * L + 3 := by ring
    calc ceilLog2 (16 * L) = Nat.clog 2 (16 * L) := rfl
      _ ≤ 48 * L + 3 := h1
      _ ≤ Pw n L ^ 2 + Pw n L ^ 2 := by
          apply Nat.add_le_add
          · calc 48 * L ≤ Pw n L ^ 1 * Pw n L ^ 1 :=
                  Nat.mul_le_mul (hc 48 (by norm_num)) hL1
              _ = Pw n L ^ 2 := by rw [← pow_add]
          · exact le_pw_of_le (by norm_num) (hc 3 (by norm_num))
      _ ≤ Pw n L ^ 3 := add_le_pw_succ (a := 2) hW le_rfl le_rfl
  have htnum : (tauBSq L n u hn).num.natAbs ≤ Pw n L ^ 5 := by
    have h : (tauBSq L n u hn).num = 64 * ((u + 4 + ceilLog2 (16 * L) : ℕ) : ℤ) := rfl
    rw [h]
    have hsum : u + 4 + ceilLog2 (16 * L) ≤ Pw n L ^ 4 := by
      calc u + 4 + ceilLog2 (16 * L) ≤ Pw n L ^ 3 + Pw n L ^ 3 + Pw n L ^ 3 := by
            apply Nat.add_le_add (Nat.add_le_add _ _) hclog
            · exact le_pw_of_le (by norm_num) (by rwa [pow_one] : u ≤ Pw n L ^ 1)
            · exact le_pw_of_le (by norm_num) (hc 4 (by norm_num))
        _ = 3 * Pw n L ^ 3 := by ring
        _ ≤ Pw n L ^ 1 * Pw n L ^ 3 :=
            Nat.mul_le_mul (hc 3 (by norm_num)) le_rfl
        _ = Pw n L ^ 4 := by rw [← pow_add]
    calc (64 * ((u + 4 + ceilLog2 (16 * L) : ℕ) : ℤ)).natAbs
        = 64 * (u + 4 + ceilLog2 (16 * L)) := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          rfl
      _ ≤ Pw n L ^ 1 * Pw n L ^ 4 := Nat.mul_le_mul (hc 64 (by norm_num)) hsum
      _ = Pw n L ^ 5 := by rw [← pow_add]
  have htden : (tauBSq L n u hn).den ≤ Pw n L ^ 1 := by
    have h : (tauBSq L n u hn).den = n := rfl
    rw [h]
    exact hn1
  obtain ⟨hc1, hc2⟩ := sqLe_cross_fit hW hnum hden htnum htden (by norm_num) (by norm_num)
  exact ⟨hnum, hden, htnum, htden, hc1, hc2⟩

theorem prod_le_pw {x y n L a b : ℕ} (hx : x ≤ Pw n L ^ a) (hy : y ≤ Pw n L ^ b) :
    x * y ≤ Pw n L ^ (a + b) := mul_le_pw hx hy

theorem sq_le_pw {x n L a : ℕ} (hx : x ≤ Pw n L ^ a) : x ^ 2 ≤ Pw n L ^ (2 * a) := by
  calc x ^ 2 ≤ (Pw n L ^ a) ^ 2 := Nat.pow_le_pow_left hx 2
    _ = Pw n L ^ (2 * a) := by rw [← pow_mul, Nat.mul_comm a 2]

theorem groupInnerAbs_le {L n u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (r : Fin n → DNARead L) (s : Finset (Fin n)) (a : DNA) :
    ((s.card : ℤ) * (groupLetterSqSum r s a : ℤ) - (groupLetterSum r s a : ℤ) ^ 2).natAbs ≤
      Pw n L ^ 5 := by
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h35P⟩ := gate_facts hgate hL hu
  have hcard : s.card ≤ n :=
    (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
  have hcard1 : s.card ≤ Pw n L ^ 1 := by
    rw [pow_one]
    exact hcard.trans hnP
  have hL1 : L ≤ Pw n L ^ 1 := by rwa [pow_one]
  have hsq3 : groupLetterSqSum r s a ≤ Pw n L ^ 3 := by
    calc groupLetterSqSum r s a ≤ s.card * L * L := groupLetterSqSum_le r s a
      _ ≤ Pw n L ^ 1 * Pw n L ^ 1 * Pw n L ^ 1 :=
          Nat.mul_le_mul (Nat.mul_le_mul hcard1 hL1) hL1
      _ = Pw n L ^ 3 := by rw [← pow_add, ← pow_add]
  have hsum2 : groupLetterSum r s a ≤ Pw n L ^ 2 := by
    calc groupLetterSum r s a ≤ s.card * L := groupLetterSum_le r s a
      _ ≤ Pw n L ^ 1 * Pw n L ^ 1 := Nat.mul_le_mul hcard1 hL1
      _ = Pw n L ^ 2 := by rw [← pow_add]
  have hmul4 : s.card * groupLetterSqSum r s a ≤ Pw n L ^ 4 := by
    have h := prod_le_pw hcard1 hsq3
    rwa [show (1 + 3 : ℕ) = 4 by norm_num] at h
  have hsq4 : groupLetterSum r s a ^ 2 ≤ Pw n L ^ 4 := by
    have h := sq_le_pw hsum2
    rwa [show (2 * 2 : ℕ) = 4 by norm_num] at h
  calc ((s.card : ℤ) * (groupLetterSqSum r s a : ℤ) - (groupLetterSum r s a : ℤ) ^ 2).natAbs
      ≤ ((s.card : ℤ) * (groupLetterSqSum r s a : ℤ)).natAbs +
        ((groupLetterSum r s a : ℤ) ^ 2).natAbs := intNatAbs_sub_le _ _
    _ = s.card * groupLetterSqSum r s a + (groupLetterSum r s a) ^ 2 := by
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast,
          Int.natAbs_natCast]
    _ ≤ Pw n L ^ 4 + Pw n L ^ 4 := Nat.add_le_add hmul4 hsq4
    _ ≤ Pw n L ^ 5 := add_le_pw_succ (a := 4) hW le_rfl le_rfl

theorem sumGroupInnerAbs_le {L n u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (r : Fin n → DNARead L) (s : Finset (Fin n)) :
    (∑ a : DNA, ((s.card : ℤ) * (groupLetterSqSum r s a : ℤ) -
      (groupLetterSum r s a : ℤ) ^ 2)).natAbs ≤ 4 * Pw n L ^ 5 := by
  calc (∑ a : DNA, ((s.card : ℤ) * (groupLetterSqSum r s a : ℤ) -
        (groupLetterSum r s a : ℤ) ^ 2)).natAbs
      ≤ ∑ a : DNA,
          ((s.card : ℤ) * (groupLetterSqSum r s a : ℤ) -
            (groupLetterSum r s a : ℤ) ^ 2).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _a : DNA, Pw n L ^ 5 :=
        Finset.sum_le_sum (fun a _ => groupInnerAbs_le hgate hL hu r s a)
    _ = 4 * Pw n L ^ 5 := by simp [Finset.sum_const, Finset.card_univ]

set_option maxHeartbeats 1000000 in
/-- `(Q)` group fit. -/
theorem qFit {L n u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hn : 0 < n) (r : Fin n → DNARead L) (s : Finset (Fin n)) (hs : 0 < s.card) :
    (groupDiff r s hs).num.natAbs ≤ Pw n L ^ 7 ∧ (groupDiff r s hs).den ≤ Pw n L ^ 3 ∧
      (tauQSq L n u hn).num.natAbs ≤ Pw n L ^ 5 ∧ (tauQSq L n u hn).den ≤ Pw n L ^ 1 ∧
      (groupDiff r s hs).num.natAbs ^ 2 * (tauQSq L n u hn).den < 2 ^ (width n L) ∧
      (tauQSq L n u hn).num.natAbs * (groupDiff r s hs).den ^ 2 < 2 ^ (width n L) := by
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h35P⟩ := gate_facts hgate hL hu
  have hc : ∀ c : ℕ, c ≤ 2 ^ 35 → c ≤ Pw n L ^ 1 := fun c hc => const_le_pw hc hW
  have hcard : s.card ≤ n := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
  have hcard1 : s.card ≤ Pw n L ^ 1 := by
    rw [pow_one]
    exact hcard.trans hnP
  have hL1 : L ≤ Pw n L ^ 1 := by rwa [pow_one]
  have ht1 : (300 * ∑ a : DNA, ((s.card : ℤ) * (groupLetterSqSum r s a : ℤ) -
      (groupLetterSum r s a : ℤ) ^ 2)).natAbs ≤ Pw n L ^ 6 := by
    calc (300 * ∑ a : DNA, ((s.card : ℤ) * (groupLetterSqSum r s a : ℤ) -
          (groupLetterSum r s a : ℤ) ^ 2)).natAbs
        = 300 * (∑ a : DNA, ((s.card : ℤ) * (groupLetterSqSum r s a : ℤ) -
            (groupLetterSum r s a : ℤ) ^ 2)).natAbs := by
          rw [Int.natAbs_mul]
          rfl
      _ ≤ 300 * (4 * Pw n L ^ 5) :=
          Nat.mul_le_mul_left 300 (sumGroupInnerAbs_le hgate hL hu r s)
      _ = 1200 * Pw n L ^ 5 := by ring
      _ ≤ Pw n L ^ 1 * Pw n L ^ 5 := Nat.mul_le_mul (hc 1200 (by norm_num)) le_rfl
      _ = Pw n L ^ 6 := by rw [← pow_add]
  have ht2 : (29 * (L : ℤ) * (s.card : ℤ) ^ 2).natAbs ≤ Pw n L ^ 4 := by
    calc (29 * (L : ℤ) * (s.card : ℤ) ^ 2).natAbs = 29 * L * s.card ^ 2 := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
            Int.natAbs_natCast]
          rfl
      _ ≤ Pw n L ^ 1 * Pw n L ^ 1 * Pw n L ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (hc 29 (by norm_num)) hL1)
            (Nat.pow_le_pow_left (hcard.trans hnP) 2)
      _ = Pw n L ^ 4 := by rw [← pow_add, ← pow_add]
  have hnum : (groupDiff r s hs).num.natAbs ≤ Pw n L ^ 7 := by
    have h : (groupDiff r s hs).num =
        300 * ∑ a : DNA, ((s.card : ℤ) * (groupLetterSqSum r s a : ℤ) -
          (groupLetterSum r s a : ℤ) ^ 2) - 29 * (L : ℤ) * (s.card : ℤ) ^ 2 := rfl
    rw [h]
    calc (300 * ∑ a : DNA, ((s.card : ℤ) * (groupLetterSqSum r s a : ℤ) -
          (groupLetterSum r s a : ℤ) ^ 2) - 29 * (L : ℤ) * (s.card : ℤ) ^ 2).natAbs
        ≤ (300 * ∑ a : DNA, ((s.card : ℤ) * (groupLetterSqSum r s a : ℤ) -
            (groupLetterSum r s a : ℤ) ^ 2)).natAbs +
          (29 * (L : ℤ) * (s.card : ℤ) ^ 2).natAbs := intNatAbs_sub_le _ _
      _ ≤ Pw n L ^ 6 + Pw n L ^ 6 :=
          Nat.add_le_add ht1 (le_pw_of_le (a := 4) (b := 6) (by norm_num) ht2)
      _ ≤ Pw n L ^ 7 := add_le_pw_succ (a := 6) hW le_rfl le_rfl
  have hden : (groupDiff r s hs).den ≤ Pw n L ^ 3 := by
    have h : (groupDiff r s hs).den = 300 * s.card ^ 2 := rfl
    rw [h]
    calc 300 * s.card ^ 2 ≤ Pw n L ^ 1 * Pw n L ^ 2 :=
          Nat.mul_le_mul (hc 300 (by norm_num))
            (Nat.pow_le_pow_left (hcard.trans hnP) 2)
      _ = Pw n L ^ 3 := by rw [← pow_add]
  have htnum : (tauQSq L n u hn).num.natAbs ≤ Pw n L ^ 5 := by
    have h : (tauQSq L n u hn).num = 49 * (L : ℤ) ^ 2 * ((u : ℤ) + 2) := rfl
    rw [h]
    have hv : ((u : ℤ) + 2).natAbs ≤ Pw n L ^ 2 := by
      calc ((u : ℤ) + 2).natAbs ≤ (u : ℤ).natAbs + (2 : ℤ).natAbs :=
            Int.natAbs_add_le _ _
        _ = u + 2 := by
            rw [Int.natAbs_natCast]
            rfl
        _ ≤ Pw n L + Pw n L := Nat.add_le_add huP (two_le_pw hW)
        _ = 2 * Pw n L ^ 1 := by rw [pow_one]; ring
        _ ≤ Pw n L ^ 2 := two_mul_pw_le hW
    calc (49 * (L : ℤ) ^ 2 * ((u : ℤ) + 2)).natAbs
        = 49 * L ^ 2 * ((u : ℤ) + 2).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          rfl
      _ ≤ Pw n L ^ 1 * Pw n L ^ 2 * Pw n L ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (hc 49 (by norm_num))
            (Nat.pow_le_pow_left hLP 2)) hv
      _ = Pw n L ^ 5 := by rw [← pow_add, ← pow_add]
  have htden : (tauQSq L n u hn).den ≤ Pw n L ^ 1 := by
    have h : (tauQSq L n u hn).den = n := rfl
    rw [h]
    rwa [pow_one]
  obtain ⟨hc1, hc2⟩ := sqLe_cross_fit hW hnum hden htnum htden (by norm_num) (by norm_num)
  exact ⟨hnum, hden, htnum, htden, hc1, hc2⟩

theorem pow59_le_pw {n L : ℕ} (hW : 35 ≤ W n L) (h17 : L ≤ 17) :
    59 ^ (L - 1) ≤ Pw n L ^ 3 ∧ 2 * 56 ^ (L - 1) ≤ Pw n L ^ 3 ∧
      2 * 59 ^ (L - 1) ≤ Pw n L ^ 3 := by
  have h96 : ∀ x : ℕ, x ≤ 64 → x ^ 16 ≤ 2 ^ 96 := by
    intro x hx
    calc x ^ 16 ≤ 64 ^ 16 := Nat.pow_le_pow_left hx 16
      _ = 2 ^ 96 := by
          show ((2 : ℕ) ^ 6) ^ 16 = 2 ^ 96
          rw [← pow_mul]
  have hle3 : ∀ k : ℕ, k ≤ 97 → (2 : ℕ) ^ k ≤ Pw n L ^ 3 := by
    intro k hk
    calc (2 : ℕ) ^ k ≤ 2 ^ (W n L * 3) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = Pw n L ^ 3 := by rw [pow_mul]
  refine ⟨?_, ?_, ?_⟩
  · calc 59 ^ (L - 1) ≤ 59 ^ 16 :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ Pw n L ^ 3 := (h96 59 (by norm_num)).trans (hle3 96 (by norm_num))
  · calc 2 * 56 ^ (L - 1) ≤ 2 * 56 ^ 16 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ 2 ^ 97 := by
          have h := h96 56 (by norm_num)
          calc 2 * 56 ^ 16 ≤ 2 * 2 ^ 96 := Nat.mul_le_mul_left 2 h
            _ = 2 ^ 97 := by rw [← pow_succ']
      _ ≤ Pw n L ^ 3 := hle3 97 le_rfl
  · calc 2 * 59 ^ (L - 1) ≤ 2 * 59 ^ 16 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ 2 ^ 97 := by
          have h := h96 59 (by norm_num)
          calc 2 * 59 ^ 16 ≤ 2 * 2 ^ 96 := Nat.mul_le_mul_left 2 h
            _ = 2 ^ 97 := by rw [← pow_succ']
      _ ≤ Pw n L ^ 3 := hle3 97 le_rfl

set_option maxHeartbeats 1000000 in
/-- Small-`L` `(S)` fit (under `L ≤ 17`), from the `GateFacts` bundle. -/
theorem smallFit_of_gateFacts {L n u : ℕ} (hF : GateFacts n L u) (hL : 2 ≤ L)
    (hn : 0 < n) (hL0 : 0 < L) (h17 : L ≤ 17) (g : DNARead L) (w : Kmer L)
    (r : Fin n → DNARead L) :
    (diffSmall hn hL0 hL g w r).num.natAbs ≤ Pw n L ^ 6 ∧
      (diffSmall hn hL0 hL g w r).den ≤ Pw n L ^ 4 ∧
      (tauLinSq hn hL0 u g w).num.natAbs ≤ Pw n L ^ 7 ∧
      (tauLinSq hn hL0 u g w).den ≤ Pw n L ^ 1 ∧
      (diffSmall hn hL0 hL g w r).num.natAbs ^ 2 * (tauLinSq hn hL0 u g w).den <
        2 ^ (width n L) ∧
      (tauLinSq hn hL0 u g w).num.natAbs * (diffSmall hn hL0 hL g w r).den ^ 2 <
        2 ^ (width n L) := by
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h35P⟩ := hF.toTuple
  have hc : ∀ c : ℕ, c ≤ 2 ^ 35 → c ≤ Pw n L ^ 1 := fun c hc => const_le_pw hc hW
  have hn1 : n ≤ Pw n L ^ 1 := by rwa [pow_one]
  have hL1 : L ≤ Pw n L ^ 1 := by rwa [pow_one]
  obtain ⟨h59, h56f, h59f⟩ := pow59_le_pw hW h17
  have hfhat : (fhatInt w r hL).natAbs ≤ Pw n L ^ 4 := by
    calc (fhatInt w r hL).natAbs ≤ n * (2 * 59 ^ (L - 1)) := fhatInt_abs w r hL
      _ ≤ Pw n L ^ 1 * Pw n L ^ 3 := Nat.mul_le_mul hn1 h59f
      _ = Pw n L ^ 4 := by rw [← pow_add]
  have ht1 : ((L : ℤ) * fhatInt w r hL).natAbs ≤ Pw n L ^ 5 := by
    calc ((L : ℤ) * fhatInt w r hL).natAbs = L * (fhatInt w r hL).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ Pw n L ^ 1 * Pw n L ^ 4 := Nat.mul_le_mul hL1 hfhat
      _ = Pw n L ^ 5 := by rw [← pow_add]
  have ht2 : ((countSmall hL0 g w : ℤ) * (n : ℤ) *
      ((2 * 56 ^ (L - 1) : ℕ) : ℤ)).natAbs ≤ Pw n L ^ 5 := by
    have hcc1 : countSmall hL0 g w ≤ Pw n L ^ 1 := by
      rw [pow_one]
      exact (countSmall_le hL0 g w).trans hLP
    calc ((countSmall hL0 g w : ℤ) * (n : ℤ) * ((2 * 56 ^ (L - 1) : ℕ) : ℤ)).natAbs
        = countSmall hL0 g w * n * (2 * 56 ^ (L - 1)) := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
            Int.natAbs_natCast]
      _ ≤ Pw n L ^ 1 * Pw n L ^ 1 * Pw n L ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul hcc1 hn1) h56f
      _ = Pw n L ^ 5 := by rw [← pow_add, ← pow_add]
  have hnum : (diffSmall hn hL0 hL g w r).num.natAbs ≤ Pw n L ^ 6 := by
    have h : (diffSmall hn hL0 hL g w r).num =
        (L : ℤ) * fhatInt w r hL -
          (countSmall hL0 g w : ℤ) * (n : ℤ) * ((2 * 56 ^ (L - 1) : ℕ) : ℤ) := rfl
    rw [h]
    calc ((L : ℤ) * fhatInt w r hL -
          (countSmall hL0 g w : ℤ) * (n : ℤ) * ((2 * 56 ^ (L - 1) : ℕ) : ℤ)).natAbs
        ≤ ((L : ℤ) * fhatInt w r hL).natAbs +
          ((countSmall hL0 g w : ℤ) * (n : ℤ) * ((2 * 56 ^ (L - 1) : ℕ) : ℤ)).natAbs :=
          intNatAbs_sub_le _ _
      _ ≤ Pw n L ^ 5 + Pw n L ^ 5 := Nat.add_le_add ht1 ht2
      _ ≤ Pw n L ^ 6 := add_le_pw_succ (a := 5) hW le_rfl le_rfl
  have hden : (diffSmall hn hL0 hL g w r).den ≤ Pw n L ^ 4 := by
    have h : (diffSmall hn hL0 hL g w r).den = L * n * (2 * 56 ^ (L - 1)) := rfl
    have hln1 : L * n ≤ Pw n L ^ 1 := by
      rw [pow_one]
      calc L * n = n * L := by ring
        _ ≤ Pw n L := hnLP
    rw [h]
    calc L * n * (2 * 56 ^ (L - 1)) ≤ Pw n L ^ 1 * Pw n L ^ 3 :=
          Nat.mul_le_mul hln1 h56f
      _ = Pw n L ^ 4 := by rw [← pow_add]
  have htnum : (tauLinSq hn hL0 u g w).num.natAbs ≤ Pw n L ^ 7 := by
    have h : (tauLinSq hn hL0 u g w).num =
        10 ^ 5 * ((countSmall hL0 g w : ℤ) + 1) * ((u : ℤ) + (Bsmall hL0 g w : ℤ)) := rfl
    rw [h]
    have hcc : ((countSmall hL0 g w : ℤ) + 1).natAbs ≤ Pw n L ^ 2 := by
      calc ((countSmall hL0 g w : ℤ) + 1).natAbs
          ≤ (countSmall hL0 g w : ℤ).natAbs + (1 : ℤ).natAbs := Int.natAbs_add_le _ _
        _ = countSmall hL0 g w + 1 := by rw [Int.natAbs_natCast]; rfl
        _ ≤ Pw n L + Pw n L := by
            apply Nat.add_le_add _ (by
              calc (1 : ℕ) ≤ 2 ^ 35 := by norm_num
                _ ≤ Pw n L := Nat.pow_le_pow_right (by norm_num) hW)
            exact (countSmall_le hL0 g w).trans hLP
        _ = 2 * Pw n L ^ 1 := by rw [pow_one]; ring
        _ ≤ Pw n L ^ 2 := two_mul_pw_le hW
    have hB : ((u : ℤ) + (Bsmall hL0 g w : ℤ)).natAbs ≤ Pw n L ^ 4 := by
      have hB1 : Bsmall hL0 g w ≤ Pw n L ^ 3 := by
        calc Bsmall hL0 g w ≤ 3 * L + 3 := Bsmall_le hL0 g w
          _ ≤ Pw n L ^ 2 + Pw n L ^ 2 := by
              apply Nat.add_le_add
              · calc 3 * L ≤ Pw n L ^ 1 * Pw n L ^ 1 :=
                      Nat.mul_le_mul (hc 3 (by norm_num)) hL1
                  _ = Pw n L ^ 2 := by rw [← pow_add]
              · exact le_pw_of_le (by norm_num) (hc 3 (by norm_num))
          _ ≤ Pw n L ^ 3 := add_le_pw_succ (a := 2) hW le_rfl le_rfl
      calc ((u : ℤ) + (Bsmall hL0 g w : ℤ)).natAbs
          ≤ (u : ℤ).natAbs + (Bsmall hL0 g w : ℤ).natAbs := Int.natAbs_add_le _ _
        _ = u + Bsmall hL0 g w := by rw [Int.natAbs_natCast, Int.natAbs_natCast]
        _ ≤ Pw n L ^ 3 + Pw n L ^ 3 := by
            apply Nat.add_le_add _ hB1
            exact le_pw_of_le (a := 1) (b := 3) (by norm_num) (by rwa [pow_one])
        _ ≤ Pw n L ^ 4 := add_le_pw_succ (a := 3) hW le_rfl le_rfl
    calc (10 ^ 5 * ((countSmall hL0 g w : ℤ) + 1) *
          ((u : ℤ) + (Bsmall hL0 g w : ℤ))).natAbs
        = 10 ^ 5 * ((countSmall hL0 g w : ℤ) + 1).natAbs *
          ((u : ℤ) + (Bsmall hL0 g w : ℤ)).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_mul]
          rfl
      _ ≤ Pw n L ^ 1 * Pw n L ^ 2 * Pw n L ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (hc (10 ^ 5) (by norm_num)) hcc) hB
      _ = Pw n L ^ 7 := by rw [← pow_add, ← pow_add]
  have htden : (tauLinSq hn hL0 u g w).den ≤ Pw n L ^ 1 := by
    have h : (tauLinSq hn hL0 u g w).den = L * n := rfl
    rw [h, pow_one]
    calc L * n = n * L := by ring
      _ ≤ Pw n L := hnLP
  obtain ⟨hc1, hc2⟩ := sqLe_cross_fit hW hnum hden htnum htden (by norm_num) (by norm_num)
  exact ⟨hnum, hden, htnum, htden, hc1, hc2⟩

set_option maxHeartbeats 1000000 in
/-- Small-`L` `(S)` fit (under `L ≤ 17`), strong-gate form. -/
theorem smallFit {L n u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hn : 0 < n) (hL0 : 0 < L) (h17 : L ≤ 17) (g : DNARead L) (w : Kmer L)
    (r : Fin n → DNARead L) :
    (diffSmall hn hL0 hL g w r).num.natAbs ≤ Pw n L ^ 6 ∧
      (diffSmall hn hL0 hL g w r).den ≤ Pw n L ^ 4 ∧
      (tauLinSq hn hL0 u g w).num.natAbs ≤ Pw n L ^ 7 ∧
      (tauLinSq hn hL0 u g w).den ≤ Pw n L ^ 1 ∧
      (diffSmall hn hL0 hL g w r).num.natAbs ^ 2 * (tauLinSq hn hL0 u g w).den <
        2 ^ (width n L) ∧
      (tauLinSq hn hL0 u g w).num.natAbs * (diffSmall hn hL0 hL g w r).den ^ 2 <
        2 ^ (width n L) :=
  smallFit_of_gateFacts (GateFacts.of_gate hgate hL hu) hL hn hL0 h17 g w r

/-- `(U')` integer comparison fit. -/
theorem uFit {L n u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (r : Fin n → DNARead L) :
    (180 * ∑ a : DNA, ((n : ℤ) * (letterSqSum r a : ℤ) -
      (letterSum r a : ℤ) ^ 2)).natAbs ≤ Pw n L ^ 5 ∧
      (37 * (L : ℤ) * (n : ℤ) * ((n : ℤ) - 1)).natAbs ≤ Pw n L ^ 5 := by
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h35P⟩ := gate_facts hgate hL hu
  have hc : ∀ c : ℕ, c ≤ 2 ^ 35 → c ≤ Pw n L ^ 1 := fun c hc => const_le_pw hc hW
  have hn1 : n ≤ Pw n L ^ 1 := by rwa [pow_one]
  have hL1 : L ≤ Pw n L ^ 1 := by rwa [pow_one]
  constructor
  · calc (180 * ∑ a : DNA, ((n : ℤ) * (letterSqSum r a : ℤ) -
          (letterSum r a : ℤ) ^ 2)).natAbs
        = 180 * (∑ a : DNA, ((n : ℤ) * (letterSqSum r a : ℤ) -
            (letterSum r a : ℤ) ^ 2)).natAbs := by
          rw [Int.natAbs_mul]
          rfl
      _ ≤ 180 * (4 * Pw n L ^ 4) := by
          apply Nat.mul_le_mul_left
          calc (∑ a : DNA, ((n : ℤ) * (letterSqSum r a : ℤ) -
                (letterSum r a : ℤ) ^ 2)).natAbs
              ≤ ∑ a : DNA,
                  ((n : ℤ) * (letterSqSum r a : ℤ) - (letterSum r a : ℤ) ^ 2).natAbs :=
                Int.natAbs_sum_le _ _
            _ ≤ ∑ _a : DNA, Pw n L ^ 4 :=
                Finset.sum_le_sum (fun a _ => varInnerAbs_le hgate hL hu r a)
            _ = 4 * Pw n L ^ 4 := by simp [Finset.sum_const, Finset.card_univ]
      _ = 720 * Pw n L ^ 4 := by ring
      _ ≤ Pw n L ^ 1 * Pw n L ^ 4 := Nat.mul_le_mul (hc 720 (by norm_num)) le_rfl
      _ = Pw n L ^ 5 := by rw [← pow_add]
  · have hnm1 : ((n : ℤ) - 1).natAbs ≤ Pw n L ^ 2 := by
      calc ((n : ℤ) - 1).natAbs ≤ (n : ℤ).natAbs + (1 : ℤ).natAbs := by
            have h := intNatAbs_sub_le (n : ℤ) 1
            simpa using h
        _ = n + 1 := by rw [Int.natAbs_natCast]; rfl
        _ ≤ Pw n L + Pw n L := by
            apply Nat.add_le_add hnP
            calc (1 : ℕ) ≤ 2 ^ 35 := by norm_num
              _ ≤ Pw n L := Nat.pow_le_pow_right (by norm_num) hW
        _ = 2 * Pw n L ^ 1 := by rw [pow_one]; ring
        _ ≤ Pw n L ^ 2 := two_mul_pw_le hW
    calc (37 * (L : ℤ) * (n : ℤ) * ((n : ℤ) - 1)).natAbs
        = 37 * L * n * ((n : ℤ) - 1).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
            Int.natAbs_natCast]
          rfl
      _ ≤ Pw n L ^ 1 * Pw n L ^ 1 * Pw n L ^ 1 * Pw n L ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hc 37 (by norm_num)) hL1) hn1) hnm1
      _ = Pw n L ^ 5 := by rw [← pow_add, ← pow_add, ← pow_add]

/-! ## The guard cost function and its input-linear bound -/

/-- Word-operation cost of the guard `Psi_U'` above the gate, stage by stage.

Accounting choices (each is an upper bound of the work of the corresponding
stage of `AssemblyP1.Noisy5BLGuardExact`; constants are deliberately loose):

* gate `4`: read `L`, `u`, two comparisons;
* primitivity `L * L + 2 * L + 4`: trial division `H = 1..L`, each `H`
  periodicity checks and one division, so `sum H <= L^2`;
* letter pass `8 * (n * L) + 8`: one pass over the `n` reads of length `L`
  maintaining, for the four letters, the running count and the running
  square (shared by `(V)`, `(U')` and `(UM)`);
* boundary test `16 * (n * L) + 16 * (L * L) + 8`: `16 (L-1)` products per
  read, and the `16 L^2` products of the candidate lag table (one pass over
  the `L^2` position pairs);
* median-of-means `8 * u + 8`: per-group sums reuse the pass, and a
  linear-time median selection of `G_Q = 6u + 25` values is `O(G_Q)`;
* small-`L` test `200 * (n * L) + 4` when `L <= 17`: two linear windows
  per read over `(L-1)`-mers, the support of size `<= L`, and thresholds;
* variance-excess comparison `8`, and reading the candidate `L`.

Below the gate only `4 + L` operations are charged (the candidate is read,
nothing else is evaluated). -/
def stageCost (n L u : ℕ) : ℕ :=
  4 + (L * L + 2 * L + 4) + (8 * (n * L) + 8) + (16 * (n * L) + 16 * (L * L) + 8) +
    (8 * u + 8) + (if L ≤ 17 then 200 * (n * L) + 4 else 0) + 8 + L

/-- Worst-case word-operation cost of `Psi_U'`: the gate short-circuits. -/
def guardCost (n L u : ℕ) : ℕ :=
  if gate L u n then stageCost n L u else 4 + L

theorem guardCost_of_gate {n L u : ℕ} (h : gate L u n = true) :
    guardCost n L u = stageCost n L u := by
  unfold guardCost
  rw [ite_eq_left h]

theorem guardCost_of_not_gate {n L u : ℕ} (h : gate L u n = false) :
    guardCost n L u = 4 + L := by
  unfold guardCost
  have h' : ¬ gate L u n = true := by rw [h]; simp
  rw [ite_eq_right h']

set_option maxHeartbeats 800000 in
theorem stageCost_le {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u) :
    stageCost n L u ≤ 1024 * (n * L) + L + 64 := by
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h35P⟩ := gate_facts hgate hL hu
  have hg : 10 ^ 7 * L * (u + ceilLog2 L + 3) ≤ n := (gate_eq_true_iff L u n).mp hgate
  have hu_le_n : u ≤ n := by
    calc u ≤ u + ceilLog2 L + 3 := by omega
      _ ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ n := hg
  have hnL : n ≤ n * L := Nat.le_mul_of_pos_right n (by omega)
  have hu_nL : u ≤ n * L := hu_le_n.trans hnL
  have hLn : L ≤ n := by
    calc L ≤ 10 ^ 7 * L := Nat.le_mul_of_pos_left L (by norm_num)
      _ ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ n := hg
  have hLL : L * L ≤ n * L := Nat.mul_le_mul_right L hLn
  have hkey : 4 + (L * L + 2 * L + 4) + (8 * (n * L) + 8) +
      (16 * (n * L) + 16 * (L * L) + 8) + (8 * u + 8) +
      (200 * (n * L) + 4) + 8 + L ≤ 1024 * (n * L) + L + 64 := by
    have h1 : L ≤ n * L := Nat.le_mul_of_pos_left L (by omega)
    nlinarith [hLL, hu_nL, hnL, h1]
  unfold stageCost
  by_cases h17 : L ≤ 17
  · rw [ite_eq_left h17]
    exact hkey
  · rw [ite_eq_right h17]
    nlinarith [hkey]

/-- **Worst-case input-linear cost of the guard `Psi_U'`**: for every input
with `n >= 1`, `L >= 2` and `u >= 3` (and every candidate `g`), the guard
costs at most `1024 * (n * L) + L + 64` word operations, below the gate and
above it.  The exact decisions of the stages are those of
`AssemblyP1.Noisy5BLGuardExact`; the word size is `width n L = 16 * W n L`
(`W n L = Nat.log 2 (n * L + L + 2) + 8`), under which every threshold and
comparison intermediate fits (`varFit`, `umFit`, `bndFit`, `qFit`,
`smallFit`, `uFit`). -/
theorem guardCost_le (n L u : ℕ) (hn : 1 ≤ n) (hL : 2 ≤ L) (hu : 3 ≤ u) :
    guardCost n L u ≤ 1024 * (n * L) + L + 64 := by
  unfold guardCost
  by_cases h : gate L u n = true
  · rw [ite_eq_left h]
    exact stageCost_le h hL hu
  · rw [ite_eq_right h]
    have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L (by omega)
    nlinarith

end AssemblyP1.Noisy5BLGuardCost
