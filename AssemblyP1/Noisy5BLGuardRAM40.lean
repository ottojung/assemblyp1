import AssemblyP1.Noisy5BLGuardRAM39

/-!
# Preprocessing the derived tables of the guard, part 6: the letter pass
assembled with the genome pass into the guard bundle (#506 milestone 3,
exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM39.lean` assembled the letter-accumulator pass
`letterAccCode` (`zeroAll; letterSetup; letterPass`) with an exact cost, the
built `AccMem`, a zeroed count table and a two-interval memory frame, and
left as the next step the assembly with `preCodeW` into the `GuardIn20W`
record.  This module performs that assembly:

* `letterAcc_pre_guard_runs`: from `GuardIn20W` and `SupIn` at the concrete
  layout, the code `letterAccCode; preCodeW` runs in exactly
  `1 + (16 (n L) + 136 n + 105) + (30 L + 43)` steps and leaves both bundles
  true.  The letter pass rebuilds the accumulators and zeroes the count
  table; `preCodeW` refills the genome copy and the count table and
  preserves the accumulators; `guardIn20W_frame` and `supIn_frame` rebuild
  the two records from the composite frame.
* `e43_letter_total_boundW`: the E43 composition with this larger
  preprocessing prefix, the guard's output and the explicit total constant
  `C = 800271`.

The `(Q)` table and the `56^(L-1)` exponentiation loop are still prepared
inputs, so E43 stays OPEN as a milestone item.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM40

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM (rN ReadsFlat CntMem AccMem UWordFits regVal_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM14 (rL)
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn memVal)
open AssemblyP1.Noisy5BLGuardRAM19 (cellRb cellGb outOK)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw SBw_add_lt_width)
open AssemblyP1.Noisy5BLGuardRAM30 (GuardIn20W LayoutW cbW qBaseW gBaseW rbW gbW bndBaseW)
open AssemblyP1.Noisy5BLGuardRAM34 (e43CodeW)
open AssemblyP1.Noisy5BLGuardRAM35 (e43_after_pre_runs)
open AssemblyP1.Noisy5BLGuardRAM36 (preCodeW preCodeW_runs)
open AssemblyP1.Noisy5BLGuardRAM37 (DataDisj guardIn20W_frame supIn_frame
  regVal_zero_one_of_runs PassFrame frame_scratch frame_below_cb genomeFlat_frame)
open AssemblyP1.Noisy5BLGuardRAM39 (letterAccCode letterAcc_runs dataDisj_layout)
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardExact (psiOK)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardQ7 (gateSmall)
open AssemblyP1.Noisy5BLGuardRAM26 (gateSmall_at_u34_of_gate)
open AssemblyP1.ResearchQuestions (DNARead)

/-! ## 1. The letter pass followed by the genome pass -/

/-- **The two preprocessing passes together.**  At the concrete layout, from
`GuardIn20W` and `SupIn`, the code `letterAccCode; preCodeW` runs in exactly
`1 + (16 (n L) + 136 n + 105) + (30 L + 43)` steps and leaves both bundles
true.  The letter pass builds `AccMem (letterSum rr) (letterSqSum rr)` and
zeroes the count table; the genome pass then rebuilds `GMem` and the count
table and preserves the accumulators; the two records are reassembled from
the composite frame. -/
theorem letterAcc_pre_guard_runs {n L u : ℕ} (hLa : LayoutW n L u)
    (hF : UWordFits n L) (hnL : 17 ≤ n * L) {g : DNARead L}
    {rr : Fin n → DNARead L} {st : State (width n L)}
    (h : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr)
    (hsup : SupIn st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) g rr) :
    ∃ t, Runs (.seq (letterAccCode n L) (preCodeW n L)) st t
        (1 + (16 * (n * L) + 136 * n + 105) + (30 * L + 43)) ∧
      GuardIn20W t L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
        (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr ∧
      SupIn t L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) g rr := by
  have hd : DataDisj n L u cbW (gBaseW n L u) (qBaseW n L) (rbW n L u) (gbW n L u) :=
    dataDisj_layout hLa hnL
  have hCbGBase : cbW + 4 ≤ gBaseW n L u := hd.cbGBase
  have hGBaseW : gBaseW n L u < 2 ^ width n L := by
    have h1 := hd.hScratchGBase
    have h2 := SBw_add_lt_width n L 0 (by norm_num)
    omega
  obtain ⟨s1, h1, h1acc, _h1cnt, h1N, h1L, h1fr⟩ := letterAcc_runs hLa hF hnL h
  have hGen1 : GenomeFlat s1 (gbW n L u) g :=
    genomeFlat_frame h1fr hd.hGBaseGb hd.cbGb (by have := h.hGbW; omega) h.hGenome
  have hCb1 : memVal s1 (SBw n L + 0) = cbW :=
    (frame_scratch h1fr hCbGBase hd.hScratchGBase (k := 0) (by norm_num)).trans h.hCb
  have hGBase1 : memVal s1 (SBw n L + 1) = gBaseW n L u :=
    (frame_scratch h1fr hCbGBase hd.hScratchGBase (k := 1) (by norm_num)).trans h.hGBase
  have hGb1 : memVal s1 cellGb = gbW n L u :=
    (frame_below_cb h1fr hCbGBase hGBaseW (x := 4) (by have := hd.hCb5; omega)).trans
      h.hMemGb
  have hL0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with hL | hL
    · rw [hL, Nat.mul_zero] at hnL
      omega
    · exact hL
  obtain ⟨t, K2, h2, hK2, hGMem, hCnt, _hGen, _hAcc, hfr2⟩ :=
    preCodeW_runs (u := u) (_rb := rbW n L u) (gb := gbW n L u) (cb := cbW)
      (gBase := gBaseW n L u) (_qbase := qBaseW n L) (_bndBase := bndBaseW n L u)
      hLa hL0 hnL hd.hCbNL hCbGBase hd.hGBaseGb
      (by have h1 := hLa.hRbW; unfold gbW; omega) hd.hAccGBase
      s1 h1L hCb1 hGBase1 hGb1 hGen1 h1acc
  have hframe : PassFrame st t (gBaseW n L u) cbW := fun x hx hg hcb =>
    (hfr2 x hx hg hcb).trans (h1fr x hx hg hcb)
  have hN : regVal t 0 = regVal st 0 := by
    have h21 := (regVal_zero_one_of_runs h2).1
    rw [h21, h1N, h.hN]
  have hL : regVal t 1 = regVal st 1 := by
    have h21 := (regVal_zero_one_of_runs h2).2
    rw [h21, h1L, h.hL]
  have hguard : GuardIn20W t L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr :=
    guardIn20W_frame h hd hframe hGMem hCnt hN hL
  have hsup' : SupIn t L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) g rr :=
    supIn_frame hsup hd hframe (by have := h.hRbW; omega) (by have := h.hGbW; omega) hL
  refine ⟨t, ?_, hguard, hsup'⟩
  have hseq := Runs.seq h1 h2
  rw [hK2] at hseq
  exact hseq

/-! ## 2. E43 with the letter pass in the preprocessing prefix -/

/-- **The E43 composition with both preprocessing passes.**  The cost
`1 + (16 (n L) + 136 n + 105) + (30 L + 43)` is added exactly and the
guard's own bound and output are unchanged. -/
theorem e43_letter_total_runsW {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (h : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr)
    (hsup : SupIn st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) g rr) :
    ∃ t K,
      Runs (.seq (.seq (letterAccCode n L) (preCodeW n L)) (e43CodeW n L)) st t
        (1 + (1 + (16 * (n * L) + 136 * n + 105) + (30 * L + 43)) + K) ∧
      K ≤ 800008 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  have hLa := AssemblyP1.Noisy5BLGuardRAM30.layoutW_facts hF hL2
  have hgateS : gateSmall L (u + 34) n = true := gateSmall_at_u34_of_gate hgate hL2
  have hUw : u + 34 < 2 ^ width n L := by
    have h34 : 34 ≤ AssemblyP1.Noisy5BLGuardCost.Pw n L :=
      le_trans (by norm_num) hF.h235
    have h1 : u + 34 ≤ AssemblyP1.Noisy5BLGuardCost.Pw n L +
        AssemblyP1.Noisy5BLGuardCost.Pw n L := Nat.add_le_add hF.huP h34
    exact lt_of_le_of_lt (le_trans h1 hLa.hPP) hLa.hPw2W
  have hCb1 : 1 < cbW := by unfold cbW; norm_num
  have hG6 : 6 ≤ gBaseW n L u := by unfold gBaseW; omega
  have hnL : 17 ≤ n * L := AssemblyP1.Noisy5BLGuardRAM30.nL_ge hF.hW hL2 hF.hLN
  obtain ⟨mid, hrun, hbin, hsup'⟩ := letterAcc_pre_guard_runs hLa
    (AssemblyP1.Noisy5BLGuardRAM.uWordFits_of_gate hgate hL2 hu3) hnL h hsup
  exact e43_after_pre_runs hLa hF.hn0 (by omega) hL2 hu3 hu6 hgate hgateS rfl
    (.seq (letterAccCode n L) (preCodeW n L)) st mid _ hrun hbin hsup' hCb1 hG6 hUw

/-- **The explicit total constant.**  `C = 800271` covers the letter pass,
the genome pass, the sequencing and the guard:
`800271 (nL + 1) >= (1 + (16 nL + 136 n + 105) + (30 L + 43)) + 1 +
800008 (nL + 1)` for `n >= 1`, `L >= 2`. -/
theorem e43_letter_total_boundW {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (h : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr)
    (hsup : SupIn st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) g rr) :
    ∃ t K,
      Runs (.seq (.seq (letterAccCode n L) (preCodeW n L)) (e43CodeW n L)) st t K ∧
      K ≤ 800271 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  obtain ⟨t, K, hrun, hK, hout⟩ := e43_letter_total_runsW hF hL2 hu3 hu6 hgate h hsup
  refine ⟨t, 1 + (1 + (16 * (n * L) + 136 * n + 105) + (30 * L + 43)) + K, hrun, ?_, hout⟩
  have hn0 : 0 < n := hF.hn0
  have hL0 : 0 < L := by omega
  have hnL1 : 1 ≤ n * L := Nat.mul_pos hn0 hL0
  have hLx : L ≤ n * L := by
    calc L = 1 * L := (one_mul L).symm
      _ ≤ n * L := Nat.mul_le_mul_right L hn0
  -- the letter pass and the genome pass fit in `262 (nL + 1)`
  have h1 : 16 * (n * L) + 136 * n + 105 ≤ 189 * (n * L + 1) := by
    have h136 : 136 * n ≤ 68 * (n * L) := by
      have h : n * 2 ≤ n * L := Nat.mul_le_mul_left n hL2
      omega
    have h105 : 105 ≤ 105 * (n * L) := by
      have h : 105 * 1 ≤ 105 * (n * L) := Nat.mul_le_mul_left 105 hnL1
      omega
    calc 16 * (n * L) + 136 * n + 105
        ≤ 16 * (n * L) + 68 * (n * L) + 105 * (n * L) :=
          Nat.add_le_add (Nat.add_le_add_left h136 _) h105
      _ = 189 * (n * L) := by ring
      _ ≤ 189 * (n * L + 1) := Nat.mul_le_mul_left 189 (by omega)
  have h2 : 30 * L + 43 ≤ 73 * (n * L + 1) := by
    have h30 : 30 * L ≤ 30 * (n * L) := Nat.mul_le_mul_left 30 hLx
    have h43 : 43 ≤ 43 * (n * L) := by
      have h : 43 * 1 ≤ 43 * (n * L) := Nat.mul_le_mul_left 43 hnL1
      omega
    calc 30 * L + 43 ≤ 30 * (n * L) + 43 * (n * L) := Nat.add_le_add h30 h43
      _ = 73 * (n * L) := by ring
      _ ≤ 73 * (n * L + 1) := Nat.mul_le_mul_left 73 (by omega)
  have hsum : 1 + (1 + (16 * (n * L) + 136 * n + 105) + (30 * L + 43)) + K
      ≤ 800271 * (n * L + 1) := by
    have hK' : K ≤ 800008 * (n * L + 1) := hK
    omega
  exact hsum

end AssemblyP1.Noisy5BLGuardRAM40
