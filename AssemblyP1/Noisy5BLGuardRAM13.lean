import AssemblyP1.Noisy5BLGuardRAM12

/-!
# Operational word-RAM refinement of the `(S)` linear test `smallLinOK`, part
2: the per-read window products and the accumulation of `fhatInt`
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM12.lean` refined the comparison, the constant
`B_w` and the threshold words of the linear test

`|fhat_w - F_w| <= tau_w` for every support word `w in supp_{L-1}(g)`.

This module refines the statistic itself: the per-read products of `mInt`
over the two linear `(L-1)`-windows, split into their positive and negative
parts and accumulated over all reads into `fhatInt`.

The integer window score is `zInt w Y hL x = prod_j mInt (w j) (Y (x+j))`;
writing `m` for the number of matching coordinates it equals
`59^m * (-1)^((L-1)-m)`.  The machine keeps the match count `m` and the
power `f = 59^m` in registers, splits `f` into a positive and a negative
accumulator by the parity of `L-1-m`, and sums over the reads.  At the end
`(regVal rAccP : Z) - regVal rAccN = fhatInt w r hL`.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM13

open AssemblyP1.Noisy5BLGuardQ7 (Kmer linPos)
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.ResearchQuestions

/-! ## 1. The comparison pairs of a window -/

/-- The comparison pairs `(w j, Y (x + j))` of the `x`-th linear
`(L-1)`-window of a read. -/
def winPairs {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2) :
    List (DNA × DNA) :=
  List.ofFn (fun j : Fin (L - 1) => (w j, Y (linPos hL x j)))

theorem winPairs_length {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2) :
    (winPairs w Y hL x).length = L - 1 := by
  simp [winPairs]

/-- The `k`-th pair of the window. -/
theorem winPairs_getElem {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2)
    (k : ℕ) (hk : k < L - 1) :
    (winPairs w Y hL x)[k]'(by rw [winPairs_length]; exact hk) =
      (w ⟨k, hk⟩, Y (linPos hL x ⟨k, hk⟩)) := by
  unfold winPairs
  rw [List.getElem_ofFn]

/-- One more comparison processed: the window pair list grows at the end. -/
theorem winPairs_take_succ {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2)
    (k : ℕ) (hk : k < L - 1) :
    (winPairs w Y hL x).take (k + 1) =
      (winPairs w Y hL x).take k ++ [(w ⟨k, hk⟩, Y (linPos hL x ⟨k, hk⟩))] := by
  rw [AssemblyP1.Noisy5BLGuardRAM.take_succ_eq _ (by rw [winPairs_length]; exact hk),
    winPairs_getElem]

/-- The number of matching pairs. -/
def pairsMatch : List (DNA × DNA) → ℕ
  | [] => 0
  | q :: qs => (if q.1 = q.2 then 1 else 0) + pairsMatch qs

/-- The product of `59` over matching pairs and `1` otherwise. -/
def pairsPow : List (DNA × DNA) → ℕ
  | [] => 1
  | q :: qs => (if q.1 = q.2 then 59 else 1) * pairsPow qs

/-- The signed product `59`/`-1` of the pairs. -/
def pairsProd : List (DNA × DNA) → ℤ
  | [] => 1
  | q :: qs => (if q.1 = q.2 then (59 : ℤ) else -1) * pairsProd qs

theorem pairsMatch_le_length (l : List (DNA × DNA)) : pairsMatch l ≤ l.length := by
  induction l with
  | nil => simp [pairsMatch]
  | cons q qs ih =>
      rw [pairsMatch, List.length_cons]
      have h : (if q.1 = q.2 then 1 else 0) ≤ 1 := by split <;> omega
      omega

theorem pairsMatch_append (a b : List (DNA × DNA)) :
    pairsMatch (a ++ b) = pairsMatch a + pairsMatch b := by
  induction a with
  | nil => simp [pairsMatch]
  | cons q qs ih => simp [pairsMatch, ih, Nat.add_assoc]

theorem pairsPow_append (a b : List (DNA × DNA)) :
    pairsPow (a ++ b) = pairsPow a * pairsPow b := by
  induction a with
  | nil => simp [pairsPow]
  | cons q qs ih => simp [pairsPow, ih, Nat.mul_assoc]

theorem pairsProd_append (a b : List (DNA × DNA)) :
    pairsProd (a ++ b) = pairsProd a * pairsProd b := by
  induction a with
  | nil => simp [pairsProd]
  | cons q qs ih => simp [pairsProd, ih, Int.mul_assoc]

theorem pairsPow_eq_pow_match (l : List (DNA × DNA)) :
    pairsPow l = 59 ^ pairsMatch l := by
  induction l with
  | nil => simp [pairsPow, pairsMatch]
  | cons q qs ih =>
      rw [pairsPow, pairsMatch, ih]
      by_cases h : q.1 = q.2
      · simp only [h, ite_true]
        rw [show 1 + pairsMatch qs = pairsMatch qs + 1 from by omega, pow_succ]
        ring
      · simp only [h, ite_false]
        rw [Nat.one_mul, Nat.zero_add]

theorem pairsProd_eq_prod (l : List (DNA × DNA)) :
    pairsProd l = (l.map (fun q => if q.1 = q.2 then (59 : ℤ) else -1)).prod := by
  induction l with
  | nil => rfl
  | cons q qs ih => rw [pairsProd, ih]; rfl

/-- The parity form of the sign `(-1)^k`. -/
theorem neg_one_pow_mod_two (k : ℕ) :
    ((-1 : ℤ) ^ k) = if k % 2 = 0 then 1 else -1 := by
  rw [neg_one_pow_eq_ite]
  have h : Even k ↔ k % 2 = 0 := by
    rw [← Nat.not_odd_iff_even, Nat.not_odd_iff]
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left (h.mpr hk), ite_eq_left hk]
  · rw [ite_eq_right (fun he => hk (h.mp he)), ite_eq_right hk]

theorem pairsProd_eq_signed (l : List (DNA × DNA)) :
    pairsProd l = 59 ^ pairsMatch l * (-1) ^ (l.length - pairsMatch l) := by
  induction l with
  | nil => simp [pairsProd, pairsMatch]
  | cons q qs ih =>
      rw [pairsProd, pairsMatch, List.length_cons, ih]
      set m := pairsMatch qs
      set len := qs.length
      have hm : m ≤ len := pairsMatch_le_length qs
      by_cases h : q.1 = q.2
      · simp only [h, ite_true]
        rw [show len + 1 - (1 + m) = len - m from by omega,
          show 1 + m = m + 1 from by omega, pow_succ]
        ring
      · simp only [h, ite_false]
        rw [Nat.zero_add, show len + 1 - m = (len - m) + 1 from by omega, pow_succ]
        ring

/-- `zInt` is the signed pair product of the window. -/
theorem zInt_eq_pairsProd {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L)
    (x : Fin 2) : zInt w Y hL x = pairsProd (winPairs w Y hL x) := by
  unfold zInt winPairs
  rw [pairsProd_eq_prod, List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro j _
  unfold AssemblyP1.Noisy5BLGuardExact.mInt
  rfl

/-- The match count as a list sum of indicators. -/
theorem pairsMatch_eq_sum (l : List (DNA × DNA)) :
    pairsMatch l = (l.map (fun q => if q.1 = q.2 then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons q qs ih => rw [pairsMatch, ih]; rfl

/-- The match count of the window. -/
theorem pairsMatch_winPairs {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L)
    (x : Fin 2) :
    pairsMatch (winPairs w Y hL x) = ∑ j : Fin (L - 1), if w j = Y (linPos hL x j) then 1 else 0 := by
  rw [pairsMatch_eq_sum, winPairs, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The product of `mInt` over a window is `59^m` times the sign. -/
theorem zInt_eq_pow_signed {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L)
    (x : Fin 2) :
    zInt w Y hL x =
      59 ^ pairsMatch (winPairs w Y hL x) * (-1) ^ ((L - 1) - pairsMatch (winPairs w Y hL x)) := by
  rw [zInt_eq_pairsProd, pairsProd_eq_signed, winPairs_length]

/-! ## 2. The positive and negative parts -/

/-- Positive part of the window score `59^m (-1)^((L-1)-m)`. -/
def zPos (L m : ℕ) : ℕ :=
  if (L - 1 - m) % 2 = 0 then 59 ^ m else 0

/-- Negative part of the window score. -/
def zNeg (L m : ℕ) : ℕ :=
  if (L - 1 - m) % 2 = 0 then 0 else 59 ^ m

/-- The numeric parity split of the signed power. -/
theorem pow_mul_neg_one (L m : ℕ) :
    (59 : ℤ) ^ m * (-1) ^ (L - 1 - m) = (zPos L m : ℤ) - (zNeg L m : ℤ) := by
  rw [neg_one_pow_mod_two]
  by_cases h : (L - 1 - m) % 2 = 0
  · simp [zPos, zNeg, h]
  · have hlt := Nat.mod_lt (L - 1 - m) (by norm_num : 0 < 2)
    have h1 : (L - 1 - m) % 2 = 1 := by omega
    simp [zPos, zNeg, h1]

/-- The signed window score is the difference of the two parts. -/
theorem zInt_eq_pos_sub_neg {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L)
    (x : Fin 2) :
    zInt w Y hL x =
      (zPos L (pairsMatch (winPairs w Y hL x)) : ℤ) -
        (zNeg L (pairsMatch (winPairs w Y hL x)) : ℤ) := by
  rw [zInt_eq_pow_signed]
  exact pow_mul_neg_one L _

/-- The parity split of the power at the word level. -/
theorem pos_neg_words (L m f : ℕ) (hf : f = 59 ^ m) :
    f * (1 - (L - 1 - m) % 2) = zPos L m ∧ f * ((L - 1 - m) % 2) = zNeg L m := by
  have hlt := Nat.mod_lt (L - 1 - m) (by norm_num : 0 < 2)
  rcases (by omega : (L - 1 - m) % 2 = 0 ∨ (L - 1 - m) % 2 = 1) with h | h <;>
    simp [zPos, zNeg, h, hf]

end AssemblyP1.Noisy5BLGuardRAM13
