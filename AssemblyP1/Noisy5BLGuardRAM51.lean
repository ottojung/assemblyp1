import AssemblyP1.Noisy5BLGuardRAM50

/-!
# The `B2` word fit: what it is, how far it is proved, and why it cannot be dropped
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM50.lean` left the word fit
`2 * 56 ^ (L - 1) < 2 ^ width n L` of the constant `B2 = 2 * 56 ^ (L - 1)` as a
hypothesis of the global guard theorem `e43_global_runsW1`, discharged only on
the branch `L <= 17` (`e43_global_runsW_small1`).  `Noisy5BLGuardRAM46` showed
that the fit is false in general, even under the gate facts.  This module:

* names the fit (`B2Fits n L`) and proves it for every `L <= 53` once `L <= n`
  (`b2_lt_width53`), so the branch is no longer tied to `17`; the range is
  sharp for that argument (`b2Fits_54_54_fails`: at `n = L = 54` it fails, and
  `b2Fits_53_53` shows the boundary is attained);
* proves it under the gate for every `L <= 127` (`b2_lt_width_gate127`), where
  `n >= 10^7 L (u + ceilLog2 L + 3)` forces `n` to grow with `L`;
* shows the fit cannot be avoided by changing the `56 ^ (L - 1)` loop bound:
  the denominator of the exact linear-test difference is
  `L * n * (2 * 56 ^ (L - 1))` (`diffSmall_den_eq`), so any word that holds the
  denominator also holds `B2` (`den_lt_width_implies_b2Fits`);
* restates the exact conditional theorem that remains
  (`e43_global_runsW_cond`, total `C = 803542`) and the two wider unconditional
  branches (`e43_global_runsW_small53`, `e43_global_runsW_gate127`), each with
  `C = 803843`.

E43 stays OPEN: the general theorem still assumes `B2Fits n L`.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM51

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.CleanScoreWidth (W)
open AssemblyP1.Noisy5BLGuardCost (GateFacts gate_facts)
open AssemblyP1.Noisy5BLGuardPsi (gate gate_eq_true_iff ceilLog2)
open AssemblyP1.Noisy5BLGuardRAM15 (b2_lt_width)
open AssemblyP1.Noisy5BLGuardRAM19 (outOK)
open AssemblyP1.Noisy5BLGuardRAM30 (cbW qBaseW gBaseW rbW gbW bndBaseW nL_ge le_two_pow)
open AssemblyP1.Noisy5BLGuardRAM45 (globalCode)
open AssemblyP1.Noisy5BLGuardRAM47 (flat)
open AssemblyP1.Noisy5BLGuardRAM48 (specs48)
open AssemblyP1.Noisy5BLGuardRAM49 (setupCode49 flat_specs48_length)
open AssemblyP1.Noisy5BLGuardRAM50 (GuardIn20W1 GuardIn20Pre50 setup_runs50 e43_global_runsW1
  e43_global_runsW_small1)
open AssemblyP1.Noisy5BLGuardExact (psiOK diffSmall)
open AssemblyP1.Noisy5BLGuardQ7 (Kmer)
open AssemblyP1.ResearchQuestions (DNARead)

/-! ## 1. The fit as a named predicate -/

/-- The `B2` word fit at the concrete layout:
`B2 = 2 * 56 ^ (L - 1)` fits a word of `width n L` bits. -/
def B2Fits (n L : ℕ) : Prop := 2 * 56 ^ (L - 1) < 2 ^ width n L

/-- The fit, with the width unfolded. -/
theorem b2Fits_iff (n L : ℕ) :
    B2Fits n L ↔ 2 * 56 ^ (L - 1) < 2 ^ (16 * (Nat.log 2 (n * L + L + 2) + 8)) := by
  unfold B2Fits width W AssemblyP1.CleanTableCost.wordBits
  exact Iff.rfl

/-- The width is monotone in the number of reads. -/
theorem width_mono_n {n n' L : ℕ} (h : n ≤ n') : width n L ≤ width n' L := by
  have h1 : n * L ≤ n' * L := Nat.mul_le_mul_right L h
  have h2 : n * L + L + 2 ≤ n' * L + L + 2 := by omega
  have h3 : Nat.log 2 (n * L + L + 2) ≤ Nat.log 2 (n' * L + L + 2) :=
    Nat.log_mono_right h2
  unfold width W AssemblyP1.CleanTableCost.wordBits
  omega

/-- The fit is monotone in the number of reads. -/
theorem b2Fits_mono_n {n n' L : ℕ} (h : n ≤ n') (hf : B2Fits n L) : B2Fits n' L := by
  unfold B2Fits at *
  exact lt_of_lt_of_le hf (Nat.pow_le_pow_right (by norm_num) (width_mono_n h))

/-- `2 ^ ·` is monotone. -/
theorem pow_two_le_of_le {a b : ℕ} (h : a ≤ b) : (2 : ℕ) ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (n := 2) (i := a) (j := b) (by norm_num) h

/-! ## 2. The branch `L <= 53` under `L <= n` -/

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
/-- `2 * 56^43` fits in `256` bits. -/
theorem b2_44_lt : 2 * 56 ^ 43 < 2 ^ 256 := by decide

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
/-- `2 * 56^52` fits in `303` bits. -/
theorem b2_53_lt : 2 * 56 ^ 52 < 2 ^ 303 := by decide

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
/-- `2 * 56^62` fits in `672` bits. -/
theorem b2_62_lt : 2 * 56 ^ 62 < 2 ^ 672 := by decide

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
/-- `2 * 56^126` fits in `736` bits. -/
theorem b2_126_lt : 2 * 56 ^ 126 < 2 ^ 736 := by decide

/-- For `L <= n` and `L <= 53` the `B2` word fit holds.  The three ranges are
`L <= 17` (the q15 theorem), `18 <= L <= 44` (width at least `256` from
`n >= L >= 18`, `B2 <= 2 * 56^43 < 2^256`) and `45 <= L <= 53` (width at least
`304` from `n >= L >= 45`, `B2 <= 2 * 56^52 < 2^303`). -/
theorem b2_lt_width53 {n L : ℕ} (hW : 35 ≤ W n L) (hn : L ≤ n) (h53 : L ≤ 53) :
    B2Fits n L := by
  unfold B2Fits
  by_cases h17 : L ≤ 17
  · exact b2_lt_width hW h17
  · have h18 : 18 ≤ L := by omega
    have hLL : L * L ≤ n * L := Nat.mul_le_mul_right L hn
    by_cases h44 : L ≤ 44
    · have hlog8 : 8 ≤ Nat.log 2 (n * L + L + 2) := by
        refine (Nat.le_log_iff_pow_le (b := 2) (by norm_num) (x := 8)
          (y := n * L + L + 2) (by positivity)).2 ?_
        have h1 : (2 : ℕ) ^ 8 ≤ 18 * 18 := by norm_num
        have h2 : 18 * 18 ≤ L * L := Nat.mul_le_mul h18 h18
        omega
      have hw : 256 ≤ width n L := by
        unfold width W AssemblyP1.CleanTableCost.wordBits
        omega
      have hB : 2 * 56 ^ (L - 1) ≤ 2 * 56 ^ 43 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (n := 56) (i := L - 1) (j := 43)
          (by norm_num) (by omega))
      exact lt_of_le_of_lt hB (lt_of_lt_of_le b2_44_lt (pow_two_le_of_le hw))
    · have h45 : 45 ≤ L := by omega
      have hlog11 : 11 ≤ Nat.log 2 (n * L + L + 2) := by
        refine (Nat.le_log_iff_pow_le (b := 2) (by norm_num) (x := 11)
          (y := n * L + L + 2) (by positivity)).2 ?_
        have h1 : (2 : ℕ) ^ 11 ≤ 45 * 45 + 45 + 2 := by norm_num
        have h2 : 45 * 45 ≤ L * L := Nat.mul_le_mul h45 h45
        omega
      have hw : 304 ≤ width n L := by
        unfold width W AssemblyP1.CleanTableCost.wordBits
        omega
      have hB : 2 * 56 ^ (L - 1) ≤ 2 * 56 ^ 52 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (n := 56) (i := L - 1) (j := 52)
          (by norm_num) (by omega))
      have h303 : (2 : ℕ) ^ 303 ≤ 2 ^ width n L := pow_two_le_of_le (by omega)
      exact lt_of_le_of_lt hB (lt_of_lt_of_le b2_53_lt h303)

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
/-- The boundary is attained: the fit holds at `n = L = 53`. -/
theorem b2Fits_53_53 : B2Fits 53 53 := by
  unfold B2Fits
  decide

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
/-- The range `L <= 53` is sharp for the `L <= n` argument: at `n = L = 54`
the fit already fails, so no branch `L <= K` with `54 <= K` can be proved from
`L <= n` alone. -/
theorem b2Fits_54_54_fails : ¬ B2Fits 54 54 := by
  unfold B2Fits
  decide

/-! ## 3. The fit under the gate for `L <= 127` -/

/-- Under the gate (`u >= 3`, `L >= 2`) the fit holds for every `L <= 127`.
The gate gives `n >= 10^7 L (u + ceilLog2 L + 3) >= 7 * 10^7 L`, so
`n * L >= 7 * 10^7 L^2`, which is at least `2^34` for `18 <= L <= 63` and at
least `2^38` for `64 <= L <= 127`; the corresponding widths `672` and `736`
exceed `2 * 56^62` and `2 * 56^126`. -/
theorem b2_lt_width_gate127 {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L)
    (hu : 3 ≤ u) (h127 : L ≤ 127) : B2Fits n L := by
  have hW : 35 ≤ W n L := (gate_facts hgate hL hu).1
  have hg : 10 ^ 7 * L * (u + ceilLog2 L + 3) ≤ n := (gate_eq_true_iff L u n).mp hgate
  have hclog1 : 1 ≤ ceilLog2 L :=
    Nat.clog_pos (by norm_num : 1 < 2) (by omega : 1 < L)
  have hn : 7 * 10 ^ 7 * L ≤ n := by
    have h7 : 7 ≤ u + ceilLog2 L + 3 := by omega
    have h := Nat.mul_le_mul_left (10 ^ 7 * L) h7
    omega
  unfold B2Fits
  by_cases h17 : L ≤ 17
  · exact b2_lt_width hW h17
  · have h18 : 18 ≤ L := by omega
    have hnL : 7 * 10 ^ 7 * L * L ≤ n * L := Nat.mul_le_mul_right L hn
    by_cases h63 : L ≤ 63
    · have hlog34 : 34 ≤ Nat.log 2 (n * L + L + 2) := by
        refine (Nat.le_log_iff_pow_le (b := 2) (by norm_num) (x := 34)
          (y := n * L + L + 2) (by positivity)).2 ?_
        have h1 : (2 : ℕ) ^ 34 ≤ 7 * 10 ^ 7 * 18 * 18 := by norm_num
        have h2 : 7 * 10 ^ 7 * 18 * 18 ≤ 7 * 10 ^ 7 * L * L := by
          have := Nat.mul_le_mul h18 h18
          nlinarith
        omega
      have hw : 672 ≤ width n L := by
        unfold width W AssemblyP1.CleanTableCost.wordBits
        omega
      have hB : 2 * 56 ^ (L - 1) ≤ 2 * 56 ^ 62 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (n := 56) (i := L - 1) (j := 62)
          (by norm_num) (by omega))
      exact lt_of_le_of_lt hB (lt_of_lt_of_le b2_62_lt (pow_two_le_of_le hw))
    · have h64 : 64 ≤ L := by omega
      have hlog38 : 38 ≤ Nat.log 2 (n * L + L + 2) := by
        refine (Nat.le_log_iff_pow_le (b := 2) (by norm_num) (x := 38)
          (y := n * L + L + 2) (by positivity)).2 ?_
        have h1 : (2 : ℕ) ^ 38 ≤ 7 * 10 ^ 7 * 64 * 64 := by norm_num
        have h2 : 7 * 10 ^ 7 * 64 * 64 ≤ 7 * 10 ^ 7 * L * L := by
          have := Nat.mul_le_mul h64 h64
          nlinarith
        omega
      have hw : 736 ≤ width n L := by
        unfold width W AssemblyP1.CleanTableCost.wordBits
        omega
      have hB : 2 * 56 ^ (L - 1) ≤ 2 * 56 ^ 126 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (n := 56) (i := L - 1) (j := 126)
          (by norm_num) (by omega))
      exact lt_of_le_of_lt hB (lt_of_lt_of_le b2_126_lt (pow_two_le_of_le hw))

/-! ## 4. The fit is intrinsic to the statistic, not to the loop bound -/

/-- The denominator of `diffSmall` is exactly `L * n * (2 * 56 ^ (L - 1))`. -/
theorem diffSmall_den_eq {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L)
    (g : DNARead L) (w : Kmer L) (r : Fin n → DNARead L) :
    (diffSmall hn hL hL2 g w r).den = L * n * (2 * 56 ^ (L - 1)) := rfl

/-- If a word can hold the denominator `L * n * (2 * 56 ^ (L - 1))` of the exact
linear-test difference, then it holds `B2`.  So no choice of loop bound for the
exponentiation changes what has to fit: the `56 ^ (L - 1)` factor is the
denominator of the inverse-channel score, not a by-product of the loop. -/
theorem den_lt_width_implies_b2Fits {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (h : L * n * (2 * 56 ^ (L - 1)) < 2 ^ width n L) : B2Fits n L := by
  unfold B2Fits
  have h1 : 2 * 56 ^ (L - 1) ≤ L * n * (2 * 56 ^ (L - 1)) := by
    have hLn : 1 ≤ L * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    calc 2 * 56 ^ (L - 1) = 1 * (2 * 56 ^ (L - 1)) := (one_mul _).symm
      _ ≤ L * n * (2 * 56 ^ (L - 1)) := Nat.mul_le_mul_right _ hLn
  exact lt_of_le_of_lt h1 h

/-! ## 5. The conditional theorem and the two unconditional branches -/

/-- **The exact conditional theorem that remains.**  With the fit as an
explicit hypothesis, the whole pipeline runs in `803542 * (n L + 1)` steps. -/
theorem e43_global_runsW_cond {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hfit : B2Fits n L)
    (h : GuardIn20W1 st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) :
    ∃ t K, Runs (globalCode n L) st t K ∧ K ≤ 803542 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) :=
  e43_global_runsW1 hF hL2 hu3 hu6 hgate hfit h

/-- The setup plus the global guard in `803843 * (n L + 1)` steps, from any
discharged fit. -/
theorem e43_global_runsW_of_fit {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hfit : B2Fits n L) (hpre : GuardIn20Pre50 st L n u g rr) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  have hnL : 17 ≤ n * L := nL_ge hF.hW hL2 hF.hLN
  have hLn : L ≤ n * L := Nat.le_mul_of_pos_left L hF.hn0
  obtain ⟨t1, hsetup, hG⟩ := setup_runs50 hF hL2 hpre
  obtain ⟨t2, K2, hglob, hK2, hout⟩ := e43_global_runsW_cond hF hL2 hu3 hu6 hgate hfit hG
  refine ⟨t2, _, Runs.seq hsetup hglob, ?_, hout⟩
  have hlog : Nat.log 2 (n * L + L + 2) ≤ 4 * (n * L + 1) := by
    have h1 : Nat.log 2 (n * L + L + 2) ≤ n * L + L + 2 := Nat.log_le_self _ _
    omega
  have hclog : ceilLog2 (16 * L) ≤ 16 * (n * L + 1) := by
    have h1 : ceilLog2 (16 * L) ≤ 16 * L := Nat.clog_le_of_le_pow (le_two_pow (16 * L))
    omega
  have hK1 : 1 + (11 * Nat.log 2 (n * L + L + 2) + 36) +
      (1 + 5 + (1 + (10 * ceilLog2 (16 * L) + 31) + (2 * (flat specs48).length + 1))) ≤
      300 * (n * L + 1) := by
    rw [flat_specs48_length]
    omega
  omega

/-- The whole guard in `O(nL)` on the wider branch `L <= 53` (`L <= n` is a
gate fact). -/
theorem e43_global_runsW_small53 {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hL53 : L ≤ 53) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hpre : GuardIn20Pre50 st L n u g rr) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) :=
  e43_global_runsW_of_fit hF hL2 hu3 hu6 hgate
    (b2_lt_width53 hF.hW hF.hLN hL53) hpre

/-- The whole guard in `O(nL)` under the gate on `L <= 127`. -/
theorem e43_global_runsW_gate127 {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hL127 : L ≤ 127) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hpre : GuardIn20Pre50 st L n u g rr) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) :=
  e43_global_runsW_of_fit hF hL2 hu3 hu6 hgate
    (b2_lt_width_gate127 hgate hL2 hu3 hL127) hpre

end AssemblyP1.Noisy5BLGuardRAM51
