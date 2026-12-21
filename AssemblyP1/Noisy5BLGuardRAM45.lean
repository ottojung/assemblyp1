import AssemblyP1.Noisy5BLGuardRAM44
import AssemblyP1.Noisy5BLGuardRAM40

/-!
# Preprocessing the derived tables of the guard, part 10: the reduced bundle
and the global E43 theorem (#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM44.lean` proved the concrete `(Q)` table builder
(`qTabCode_runs`, `(16 L + 136) * n + 96 * GQ u + 55`) from the full
`GuardIn20W` record.  This module removes the two prepared inputs `hAcc` and
`hQTab` from the input bundle and rebuilds them in-program:

* `GuardIn20W0`: the `GuardIn20W` record without `AccMem` and `QTabMem`;
* `b2Code` stores `B2 = 2 * 56 ^ (L - 1)` in cell `2`;
* `qTabCode` builds the `(Q)` table;
* `letterAccCode` rebuilds the letter accumulators;
* `preCodeW` refills the genome copy and the count table;
* the global E43 theorem with an explicit total constant.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM45

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM (rJ rOne rAdr rPtr rBase rCnt rTmp rA rAdr2 rTmp2
  rN rI rSumBase rSqBase rA2 ReadsFlat ReadsMem CntMem AccMem regVal_of_preserves
  letterPass outerCode encode_ne readsMem_ofFn sumL sqL sumL_ofFn sqL_ofFn sumL_le sqL_le
  readCount_le setup_runs UWordFits)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem)
open AssemblyP1.Noisy5BLGuardRAM7 (GB bT bDen)
open AssemblyP1.Noisy5BLGuardRAM14 (rL)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def lt_pow_width one_lt_pow_width SupIn)
open AssemblyP1.Noisy5BLGuardRAM16 (memVal_congr)
open AssemblyP1.Noisy5BLGuardRAM19 (ldList ldList_length ldList_spec ldList_preserves
  rLdTmp cellRb cellGb cellN outOK)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw SBw_add_lt_width nL_lt_SBw)
open AssemblyP1.Noisy5BLGuardRAM30 (GuardIn20W GuardInW LayoutW cbW qBaseW gBaseW rbW
  gbW bndBaseW guardState)
open AssemblyP1.Noisy5BLGuardRAM35 (update4_zero update4_zero_other encode_zero)
open AssemblyP1.Noisy5BLGuardRAM36 (preCodeW preCodeW_runs)
open AssemblyP1.Noisy5BLGuardRAM37 (DataDisj guardIn20W_frame regVal_zero_one_of_runs
  PassFrame readsFlat_frame genomeFlat_frame frame_scratch frame_below_cb accMem_frame
  qTabMem_frame supIn_frame)
open AssemblyP1.Noisy5BLGuardRAM38 (zero4 zero4_length zero4_runs outerBody_runs_disj
  ReadsMem_frame_disj)
open AssemblyP1.Noisy5BLGuardRAM39 (letterAccCode letterAcc_runs
  letterPassAt_runs_frame letterSetup_runs_of zeroAll_runs)
open AssemblyP1.Noisy5BLGuardRAM40 (letterAcc_pre_guard_runs e43_letter_total_boundW
  e43_letter_total_runsW)
open AssemblyP1.Noisy5BLGuardRAM41 (b2Code b2Code_runs b2Code_runs_small)
open AssemblyP1.Noisy5BLGuardRAM42 (rG rGptr rGr rGt rU2 rCard qTabMem_iff)
open AssemblyP1.Noisy5BLGuardRAM43 (rQBase rNine qBody qAdv QInv QInv_zero QInv_step
  qTabMem_of_QInv qtab_out qPreCode_runs qPreCode_written_sub qReadAdv_runs
  readsFlat_of_memEqExcept reads_disj_qtab regVal_of_run_frame preserves_of_subset
  mem_eq_of_memVal_eq MemEqExcept memEqExcept_trans memEqExcept_weaken memEqExcept_refl)
open AssemblyP1.Noisy5BLGuardRAM44 (qTabLoad qTabArith qTabCode qTabLoop qTabCode_runs
  qTab_pre_bundle_runs qTabLoop_aux qTabLoop_runs qBody_runs QInv_frame qTabLoad_runs
  qTabArith_runs)
open AssemblyP1.Noisy5BLGuardPsi (GQ qGroup qStart qStop)
open AssemblyP1.Noisy5BLGuardQ5 (qGroup_card sum_qGroup_card)
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum psiOK)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.CleanRAMRegisterFrame (preserves preservesInstr preserves_block run_frame)
open AssemblyP1.ResearchQuestions (DNA DNARead)

/-! ## 1. The reduced bundle: `GuardIn20W` without the two table inputs -/

/-- `GuardInW` without the accumulator and `(Q)`-table fields. -/
structure GuardInW0 {w : ℕ} (st : State w) (L n u : ℕ) (B2 rb gb cb gBase qbase : ℕ)
    (g : DNARead L) (rr : Fin n → DNARead L) : Prop where
  hN : regVal st 0 = n
  hL : regVal st 1 = L
  hU : memVal st 1 = u
  hCb : memVal st (SBw n L + 0) = cb
  hGBase : memVal st (SBw n L + 1) = gBase
  hQBase : memVal st (SBw n L + 2) = qbase
  hNL4 : memVal st (SBw n L + 3) = n * L + 4
  hNL8 : memVal st (SBw n L + 4) = n * L + 8
  hU2 : memVal st (SBw n L + 5) = u + 2
  hOne : memVal st (SBw n L + 7) = 1
  hReads : ReadsFlat st rb rr
  hGenome : GenomeFlat st gb g
  hGMem : GMem st gBase g
  hCnt : CntMem st cb (fun a => readCount g a)
  hCb4 : cb + 4 ≤ 2 ^ width n L
  hQw : qbase + 9 * GQ u < 2 ^ width n L
  hGw : gBase + 2 * L < 2 ^ width n L

/-- `GuardIn20W` without `hAcc` and `hQTab`. -/
structure GuardIn20W0 {w : ℕ} (st : State w) (L n u : ℕ)
    (B2 rb gb cb gBase qbase bndBase : ℕ)
    (g : DNARead L) (rr : Fin n → DNARead L) : Prop
    extends GuardInW0 st L n u B2 rb gb cb gBase qbase g rr where
  hMem0 : memVal st cellN = n
  hMemRb : memVal st cellRb = rb
  hMemGb : memVal st cellGb = gb
  hMemL : memVal st (SBw n L + 16) = L
  hBndBase : memVal st (SBw n L + 8) = bndBase
  hC0v : memVal st (SBw n L + 9) = 3481 * L
  hL59v : memVal st (SBw n L + 10) = 59 * L
  hBTv : memVal st (SBw n L + 11) = bT L u
  hBDenv : memVal st (SBw n L + 12) = bDen n L
  hGBv : memVal st (SBw n L + 13) = GB L
  hZero : memVal st (SBw n L + 14) = 0
  hOnev : memVal st (SBw n L + 15) = 1
  hBndDisjR : bndBase + 2 * GB L ≤ rb
  hDisjG : rb + n * L ≤ gb
  hBndW : bndBase + 2 * GB L < 2 ^ width n L
  hRbW : rb + n * L + L < 2 ^ width n L
  hGbW : gb + L ≤ 2 ^ width n L
  hLow : 17 ≤ bndBase
  hSB : SBw n L + 32 ≤ bndBase
  hCbOut : cb + 4 ≤ bndBase ∨ bndBase + 2 * GB L ≤ cb
  hAcc4Out : n * L + 8 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 4
  hAcc8Out : n * L + 12 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 8
  hAccW : n * L + 12 < 2 ^ width n L
  hQOut : qbase + 9 * GQ u ≤ bndBase ∨ bndBase + 2 * GB L ≤ qbase
  hGBaseOut : gBase + 2 * L ≤ bndBase ∨ bndBase + 2 * GB L ≤ gBase

/-- `GuardIn20W` gives the reduced bundle. -/
theorem GuardIn20W.toGuardIn20W0 {w L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    {st : State w} {g : DNARead L} {rr : Fin n → DNARead L}
    (h : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) :
    GuardIn20W0 st L n u B2 rb gb cb gBase qbase bndBase g rr :=
  { hN := h.hN, hL := h.hL, hU := h.hU, hCb := h.hCb, hGBase := h.hGBase,
    hQBase := h.hQBase, hNL4 := h.hNL4, hNL8 := h.hNL8, hU2 := h.hU2, hOne := h.hOne,
    hReads := h.hReads, hGenome := h.hGenome, hGMem := h.hGMem, hCnt := h.hCnt,
    hCb4 := h.hCb4, hQw := h.hQw, hGw := h.hGw,
    hMem0 := h.hMem0, hMemRb := h.hMemRb, hMemGb := h.hMemGb, hMemL := h.hMemL,
    hBndBase := h.hBndBase, hC0v := h.hC0v, hL59v := h.hL59v, hBTv := h.hBTv,
    hBDenv := h.hBDenv, hGBv := h.hGBv, hZero := h.hZero, hOnev := h.hOnev,
    hBndDisjR := h.hBndDisjR, hDisjG := h.hDisjG, hBndW := h.hBndW, hRbW := h.hRbW,
    hGbW := h.hGbW, hLow := h.hLow, hSB := h.hSB, hCbOut := h.hCbOut,
    hAcc4Out := h.hAcc4Out, hAcc8Out := h.hAcc8Out, hAccW := h.hAccW,
    hQOut := h.hQOut, hGBaseOut := h.hGBaseOut }

/-- The reduced bundle plus the two table inputs is the full bundle. -/
theorem GuardIn20W0.toGuardIn20W {w L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    {st : State w} {g : DNARead L} {rr : Fin n → DNARead L}
    (h : GuardIn20W0 st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hQTab : AssemblyP1.Noisy5BLGuardRAM6.QTabMem st qbase n L u rr) :
    GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr :=
  { hN := h.hN, hL := h.hL, hU := h.hU, hCb := h.hCb, hGBase := h.hGBase,
    hQBase := h.hQBase, hNL4 := h.hNL4, hNL8 := h.hNL8, hU2 := h.hU2, hOne := h.hOne,
    hReads := h.hReads, hGenome := h.hGenome, hGMem := h.hGMem, hCnt := h.hCnt,
    hAcc := hAcc, hQTab := hQTab, hCb4 := h.hCb4, hQw := h.hQw, hGw := h.hGw,
    hMem0 := h.hMem0, hMemRb := h.hMemRb, hMemGb := h.hMemGb, hMemL := h.hMemL,
    hBndBase := h.hBndBase, hC0v := h.hC0v, hL59v := h.hL59v, hBTv := h.hBTv,
    hBDenv := h.hBDenv, hGBv := h.hGBv, hZero := h.hZero, hOnev := h.hOnev,
    hBndDisjR := h.hBndDisjR, hDisjG := h.hDisjG, hBndW := h.hBndW, hRbW := h.hRbW,
    hGbW := h.hGbW, hLow := h.hLow, hSB := h.hSB, hCbOut := h.hCbOut,
    hAcc4Out := h.hAcc4Out, hAcc8Out := h.hAcc8Out, hAccW := h.hAccW,
    hQOut := h.hQOut, hGBaseOut := h.hGBaseOut }

/-! ## 2. The reduced bundle across a write at cell `2` -/

/-- The reduced bundle is determined by the memory image away from cell `2`
and the two register values.  This is the form needed for `b2Code`, which
writes only cell `2` (no field of the bundle reads that cell). -/
theorem GuardIn20W0.of_mem_eq_at_two {n L u B2 : ℕ} (hLa : LayoutW n L u)
    {st t : State (width n L)} {g : DNARead L} {rr : Fin n → DNARead L}
    (h : GuardIn20W0 st L n u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr)
    (hmem : ∀ x, x < 2 ^ width n L → x ≠ 2 → memVal t x = memVal st x)
    (hN : regVal t 0 = n) (hL : regVal t 1 = L) :
    GuardIn20W0 t L n u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr := by
  have hSB17 : 17 ≤ SBw n L := hLa.hSB17
  have hcell : ∀ k, k < 32 → SBw n L + k < 2 ^ width n L :=
    fun k hk => SBw_add_lt_width n L k hk
  have hgBase2 : gBaseW n L u ≠ 2 := by unfold gBaseW; omega
  have hqBase2 : qBaseW n L ≠ 2 := by unfold qBaseW; omega
  have hcb2 : cbW ≠ 2 := by unfold cbW; norm_num
  have hrb2 : rbW n L u ≠ 2 := by have := hLa.hrbSB; omega
  have hgb2 : gbW n L u ≠ 2 := by have := hLa.hgbSB; omega
  have hbnd2 : bndBaseW n L u ≠ 2 := by have := hLa.hLow; omega
  have hMemEq {a : ℕ} (ha : a < 2 ^ width n L) (ha2 : a ≠ 2) : memVal t a = memVal st a :=
    hmem a ha ha2
  refine
    { hN := hN, hL := hL
      hU := (hMemEq (lt_pow_width (by norm_num)) (by norm_num)).trans h.hU
      hCb := (hMemEq (hcell 0 (by norm_num)) (by omega)).trans h.hCb
      hGBase := (hMemEq (hcell 1 (by norm_num)) (by omega)).trans h.hGBase
      hQBase := (hMemEq (hcell 2 (by norm_num)) (by omega)).trans h.hQBase
      hNL4 := (hMemEq (hcell 3 (by norm_num)) (by omega)).trans h.hNL4
      hNL8 := (hMemEq (hcell 4 (by norm_num)) (by omega)).trans h.hNL8
      hU2 := (hMemEq (hcell 5 (by norm_num)) (by omega)).trans h.hU2
      hOne := (hMemEq (hcell 7 (by norm_num)) (by omega)).trans h.hOne
      hReads := ?_
      hGenome := ?_
      hGMem := ?_
      hCnt := ?_
      hCb4 := h.hCb4, hQw := h.hQw, hGw := h.hGw
      hMem0 := (hMemEq (lt_pow_width (by norm_num)) (by norm_num)).trans h.hMem0
      hMemRb := (hMemEq (lt_pow_width (by norm_num)) (by norm_num)).trans h.hMemRb
      hMemGb := (hMemEq (lt_pow_width (by norm_num)) (by norm_num)).trans h.hMemGb
      hMemL := (hMemEq (hcell 16 (by norm_num)) (by omega)).trans h.hMemL
      hBndBase := (hMemEq (hcell 8 (by norm_num)) (by omega)).trans h.hBndBase
      hC0v := (hMemEq (hcell 9 (by norm_num)) (by omega)).trans h.hC0v
      hL59v := (hMemEq (hcell 10 (by norm_num)) (by omega)).trans h.hL59v
      hBTv := (hMemEq (hcell 11 (by norm_num)) (by omega)).trans h.hBTv
      hBDenv := (hMemEq (hcell 12 (by norm_num)) (by omega)).trans h.hBDenv
      hGBv := (hMemEq (hcell 13 (by norm_num)) (by omega)).trans h.hGBv
      hZero := (hMemEq (hcell 14 (by norm_num)) (by omega)).trans h.hZero
      hOnev := (hMemEq (hcell 15 (by norm_num)) (by omega)).trans h.hOnev
      hBndDisjR := h.hBndDisjR, hDisjG := h.hDisjG, hBndW := h.hBndW,
      hRbW := h.hRbW, hGbW := h.hGbW, hLow := h.hLow, hSB := h.hSB,
      hCbOut := h.hCbOut, hAcc4Out := h.hAcc4Out, hAcc8Out := h.hAcc8Out,
      hAccW := h.hAccW, hQOut := h.hQOut, hGBaseOut := h.hGBaseOut }
  · -- the read family
    intro i j
    have hi : i.val < n := i.isLt
    have hj : j.val < L := j.isLt
    have hx : rbW n L u + i.val * L + j.val < 2 ^ width n L := by
      have hlt : i.val * L + j.val < n * L := by
        calc i.val * L + j.val < i.val * L + L := by omega
          _ = (i.val + 1) * L := by ring
          _ ≤ n * L := Nat.mul_le_mul_right _ (by omega)
      have hw := h.hRbW
      omega
    calc t.mem (encode (width n L) (rbW n L u + i.val * L + j.val))
        = st.mem (encode (width n L) (rbW n L u + i.val * L + j.val)) :=
          mem_eq_of_memVal_eq (hMemEq hx (by have := hLa.hrbSB; omega))
      _ = encode (width n L) (rr i j).val := h.hReads i j
  · -- the genome copy
    intro j
    have hj : j.val < L := j.isLt
    have hx : gbW n L u + j.val < 2 ^ width n L := by have := h.hGbW; omega
    calc t.mem (encode (width n L) (gbW n L u + j.val))
        = st.mem (encode (width n L) (gbW n L u + j.val)) :=
          mem_eq_of_memVal_eq (hMemEq hx (by have := hLa.hgbSB; omega))
      _ = encode (width n L) (g j).val := h.hGenome j
  · -- the genome region
    intro j
    have hj : j.val < L := j.isLt
    have hx : gBaseW n L u + j.val < 2 ^ width n L := by have := h.hGw; omega
    exact (mem_eq_of_memVal_eq (hMemEq hx (by unfold gBaseW; omega))).trans (h.hGMem j)
  · -- the count table
    intro a
    have ha : a.val < 4 := a.isLt
    have hx : cbW + a.val < 2 ^ width n L := by have := hLa.hCb4; omega
    exact (mem_eq_of_memVal_eq (hMemEq hx (by unfold cbW; omega))).trans (h.hCnt a)

/-! ## 3. The `(Q)` builder's memory frame -/

/-- The group body changes nothing outside the `(Q)` table and the count
table (the value part is `qBody_runs`). -/
theorem qBody_memEqExcept {n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u)
    (hL2 : 2 ≤ L)
    (s : State (width n L)) (rr : Fin n → DNARead L) (j : ℕ) (hj : j < GQ u)
    (hReads : ReadsFlat s (rbW n L u) rr)
    (hG : regVal s rG = j) (hGr : regVal s rGr = GQ u - j)
    (hGt : regVal s rGt = GQ u) (hQb : regVal s rQBase = qBaseW n L)
    (hNine : regVal s rNine = 9) (hBase : regVal s rBase = rbW n L u)
    (hLr : regVal s rL = L) (hNr : regVal s rN = n) (hOne : regVal s rOne = 1)
    (hCnt0 : CntMem s cbW (fun _ => 0))
    (hInv : QInv s (qBaseW n L) u rr j) :
    ∃ t, Runs qBody s t ((16 * L + 136) * (qGroup n (GQ u) j).card + 95) ∧
      QInv t (qBaseW n L) u rr (j + 1) ∧
      regVal t rG = j + 1 ∧ regVal t rGr = GQ u - (j + 1) ∧
      regVal t rGt = GQ u ∧ regVal t rQBase = qBaseW n L ∧
      regVal t rNine = 9 ∧ regVal t rBase = rbW n L u ∧
      regVal t rL = L ∧ regVal t rN = n ∧ regVal t rOne = 1 ∧
      ReadsFlat t (rbW n L u) rr ∧ CntMem t cbW (fun _ => 0) ∧
      MemEqExcept s t (fun x =>
        (qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) ∨ (cbW ≤ x ∧ x < cbW + 4)) := by
  obtain ⟨s1, hPre, hI1, hPtr1, _hGptr1, _hAdr1, hCntR1, hSumB1, hSqB1, hCnt01, hAcc01,
      hCard01, hMemPre⟩ :=
    qPreCode_runs hF hLa hL2 s j hj hG hGt hQb hNine hBase hLr hNr hOne hCnt0
  have hReads1 : ReadsFlat s1 (rbW n L u) rr :=
    readsFlat_of_memEqExcept hReads hMemPre (by have := hLa.hRbW; omega)
      (fun x hx1 hx2 => reads_disj_qtab hLa j hj x hx1 hx2)
  have hkeep : ∀ r : Reg,
      r ∉ [rCard, rTmp, rTmp2, rPtr, rI, rGptr, rAdr, rCnt, rSumBase, rSqBase] →
      regVal s1 r = regVal s r :=
    fun r hr => regVal_of_run_frame hPre (preserves_of_subset qPreCode_written_sub hr)
  have hG1 : regVal s1 rG = j := (hkeep rG (by decide)).trans hG
  have hGr1 : regVal s1 rGr = GQ u - j := (hkeep rGr (by decide)).trans hGr
  have hGt1 : regVal s1 rGt = GQ u := (hkeep rGt (by decide)).trans hGt
  have hQb1 : regVal s1 rQBase = qBaseW n L := (hkeep rQBase (by decide)).trans hQb
  have hNine1 : regVal s1 rNine = 9 := (hkeep rNine (by decide)).trans hNine
  have hBase1 : regVal s1 rBase = rbW n L u := (hkeep rBase (by decide)).trans hBase
  have hLr1 : regVal s1 rL = L := (hkeep rL (by decide)).trans hLr
  have hNr1 : regVal s1 rN = n := (hkeep rN (by decide)).trans hNr
  have hOne1 : regVal s1 rOne = 1 := (hkeep rOne (by decide)).trans hOne
  have hInv1 : QInv s1 (qBaseW n L) u rr j :=
    QInv_frame hInv hMemPre (fun k hk => qtab_out hF hLa hL2 hj hk)
  obtain ⟨s2, hRead, hG2, hGr2, hGt2, hQb2, hNine2, hBase2, hLr2, hNr2, hOne2, _hAcc2,
      hCnt2, hCard2, hSum2, hSq2, hFrame2⟩ :=
    qReadAdv_runs hF hLa hL2 s1 rr j hj hReads1 hG1 hGr1 hGt1 hQb1 hNine1 hBase1 hLr1 hNr1
      hOne1 hCntR1 hSumB1 hSqB1 hCnt01 hAcc01 hCard01 hPtr1 hI1
  have hInv2 : QInv s2 (qBaseW n L) u rr (j + 1) :=
    QInv_step (P := fun y => (qBaseW n L + 9 * j ≤ y ∧ y < qBaseW n L + 9 * j + 9) ∨
      (cbW ≤ y ∧ y < cbW + 4)) hInv1 hFrame2 (fun k hk => qtab_out hF hLa hL2 hj hk)
      hCard2 hSum2 hSq2
  have hReads2 : ReadsFlat s2 (rbW n L u) rr :=
    readsFlat_of_memEqExcept hReads1 hFrame2 (by have := hLa.hRbW; omega)
      (fun x hx1 hx2 => reads_disj_qtab hLa j hj x hx1 hx2)
  refine ⟨s2, ?_, hInv2, hG2, hGr2, hGt2, hQb2, hNine2, hBase2, hLr2, hNr2, hOne2,
    hReads2, hCnt2, ?_⟩
  · have hAll := Runs.seq hPre hRead
    have hcost : 1 + 87 + ((16 * L + 136) * (qGroup n (GQ u) j).card + 7) =
        (16 * L + 136) * (qGroup n (GQ u) j).card + 95 := by ring
    exact hcost ▸ hAll
  · -- both frames are inside the full table and the count table
    have hPre' : MemEqExcept s s1 (fun x =>
        (qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) ∨ (cbW ≤ x ∧ x < cbW + 4)) :=
      memEqExcept_weaken (fun x hx => by
        rcases hx with ⟨h1, h2⟩ | h3
        · exact Or.inl ⟨by omega, by have := hj; omega⟩
        · exact Or.inr h3) hMemPre
    have hRead' : MemEqExcept s1 s2 (fun x =>
        (qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) ∨ (cbW ≤ x ∧ x < cbW + 4)) :=
      memEqExcept_weaken (fun x hx => by
        rcases hx with ⟨h1, h2⟩ | h3
        · exact Or.inl ⟨by omega, by have := hj; omega⟩
        · exact Or.inr h3) hFrame2
    exact memEqExcept_weaken (fun x hx => by rcases hx with h | h <;> exact h)
      (memEqExcept_trans hPre' hRead')

/-- The group loop changes nothing outside the `(Q)` table and the count
table (the value part is `qTabLoop_aux`). -/
theorem qTabLoop_aux_frame {n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u)
    (hL2 : 2 ≤ L) (rr : Fin n → DNARead L) (m : ℕ) :
    ∀ (s : State (width n L)) (j : ℕ), j + m = GQ u →
      ReadsFlat s (rbW n L u) rr →
      regVal s rG = j → regVal s rGr = m →
      regVal s rGt = GQ u → regVal s rQBase = qBaseW n L →
      regVal s rNine = 9 → regVal s rBase = rbW n L u →
      regVal s rL = L → regVal s rN = n → regVal s rOne = 1 →
      CntMem s cbW (fun _ => 0) → QInv s (qBaseW n L) u rr j →
      ∃ t, Runs qTabLoop s t
          ((16 * L + 136) * (∑ i ∈ Finset.range m, (qGroup n (GQ u) (j + i)).card) +
            96 * m + 1) ∧
        QInv t (qBaseW n L) u rr (j + m) ∧
        regVal t rG = j + m ∧ regVal t rGr = 0 ∧
        regVal t rGt = GQ u ∧ regVal t rQBase = qBaseW n L ∧
        regVal t rNine = 9 ∧ regVal t rBase = rbW n L u ∧
        regVal t rL = L ∧ regVal t rN = n ∧ regVal t rOne = 1 ∧
        ReadsFlat t (rbW n L u) rr ∧ CntMem t cbW (fun _ => 0) ∧
        MemEqExcept s t (fun x =>
          (qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) ∨ (cbW ≤ x ∧ x < cbW + 4)) := by
  induction m with
  | zero =>
      intro s j hj hReads hG hGr hGt hQb hNine hBase hLr hNr hOne hCnt hInv
      have hGr0 : regVal s rGr = 0 := by rw [hGr]
      refine ⟨s, ?_, ?_, ?_, hGr0, hGt, hQb, hNine, hBase, hLr, hNr, hOne,
        hReads, hCnt, memEqExcept_refl s _⟩
      · have hc : (16 * L + 136) * (∑ i ∈ Finset.range 0, (qGroup n (GQ u) (j + i)).card) +
            96 * 0 + 1 = 1 := by simp
        rw [hc]
        show Runs (.loop rGr qBody) s s 1
        exact Runs.done hGr0
      · rw [Nat.add_zero]; exact hInv
      · rw [Nat.add_zero]; exact hG
  | succ m ih =>
      intro s j hj hReads hG hGr hGt hQb hNine hBase hLr hNr hOne hCnt hInv
      have hjlt : j < GQ u := by omega
      have hGrQ : regVal s rGr = GQ u - j := by rw [hGr]; omega
      obtain ⟨t1, hBody, hInv1, hG1, hGr1, hGt1, hQb1, hNine1, hBase1, hLr1, hNr1, hOne1,
          hReads1, hCnt1, hFrame1⟩ :=
        qBody_memEqExcept hF hLa hL2 s rr j hjlt hReads hG hGrQ hGt hQb hNine hBase hLr hNr
          hOne hCnt hInv
      have hGr1' : regVal t1 rGr = m := by
        have : GQ u - (j + 1) = m := by omega
        rw [hGr1, this]
      obtain ⟨t2, hRest, hInv2, hG2, hGr2, hGt2, hQb2, hNine2, hBase2, hLr2, hNr2, hOne2,
          hReads2, hCnt2, hFrame2⟩ :=
        ih t1 (j + 1) (by omega) hReads1 hG1 hGr1' hGt1 hQb1 hNine1 hBase1 hLr1 hNr1 hOne1 hCnt1 hInv1
      have hne : regVal s rGr ≠ 0 := by rw [hGr]; omega
      have hsum : (∑ i ∈ Finset.range (m + 1), (qGroup n (GQ u) (j + i)).card) =
          (qGroup n (GQ u) j).card +
            ∑ i ∈ Finset.range m, (qGroup n (GQ u) (j + 1 + i)).card := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero]
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [show j + (i + 1) = j + 1 + i by omega]
      have hcost : 1 + ((16 * L + 136) * (qGroup n (GQ u) j).card + 95) +
          ((16 * L + 136) * (∑ i ∈ Finset.range m, (qGroup n (GQ u) (j + 1 + i)).card) +
            96 * m + 1) =
          (16 * L + 136) * (∑ i ∈ Finset.range (m + 1), (qGroup n (GQ u) (j + i)).card) +
            96 * (m + 1) + 1 := by
        rw [hsum]
        ring
      have hInv2' : QInv t2 (qBaseW n L) u rr (j + (m + 1)) := by
        rw [show j + (m + 1) = j + 1 + m by omega]
        exact hInv2
      have hG2' : regVal t2 rG = j + (m + 1) := by rw [hG2]; omega
      have hFrame : MemEqExcept s t2 (fun x =>
          (qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) ∨ (cbW ≤ x ∧ x < cbW + 4)) := by
        have h1 : MemEqExcept s t1 (fun x =>
            (qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) ∨ (cbW ≤ x ∧ x < cbW + 4)) :=
          memEqExcept_weaken (fun x hx => by
            rcases hx with ⟨h1, h2⟩ | h3
            · exact Or.inl ⟨by omega, by have := hjlt; omega⟩
            · exact Or.inr h3) hFrame1
        exact memEqExcept_weaken (fun x hx => by rcases hx with h | h <;> exact h)
          (memEqExcept_trans h1 hFrame2)
      refine ⟨t2, ?_, hInv2', hG2', hGr2, hGt2, hQb2, hNine2, hBase2, hLr2, hNr2, hOne2,
        hReads2, hCnt2, hFrame⟩
      exact hcost ▸ Runs.more hne hBody hRest

/-- The concrete builder changes nothing outside the `(Q)` table and the
count table (the value part is `qTabCode_runs`). -/
theorem qTabCode_memEqExcept {n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u)
    (hL2 : 2 ≤ L)
    (s : State (width n L)) (rr : Fin n → DNARead L)
    (hReads : ReadsFlat s (rbW n L u) rr)
    (hQBase : memVal s (SBw n L + 2) = qBaseW n L)
    (hRbCell : memVal s cellRb = rbW n L u)
    (hU2 : memVal s (SBw n L + 5) = u + 2)
    (hCbCell : memVal s (SBw n L + 0) = cbW)
    (hLreg : regVal s rL = L) (hNreg : regVal s rN = n) :
    ∃ t, Runs (qTabCode n L) s t ((16 * L + 136) * n + 96 * GQ u + 55) ∧
      AssemblyP1.Noisy5BLGuardRAM6.QTabMem t (qBaseW n L) n L u rr ∧
      regVal t rG = GQ u ∧ regVal t rGr = 0 ∧
      ReadsFlat t (rbW n L u) rr ∧ CntMem t cbW (fun _ => 0) ∧
      MemEqExcept s t (fun x =>
        (qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) ∨ (cbW ≤ x ∧ x < cbW + 4)) := by
  obtain ⟨s1, hLoad, hQb1, hBase1, hU21, hAdr1, hMem1, hL1, hN1⟩ :=
    qTabLoad_runs (u := u) s hQBase hRbCell hU2 hCbCell
  obtain ⟨s2, hArith, hOne2, hTmp2, hNine2, hG2, hGt2, hGr2, hU22, hMem2, hkeep⟩ :=
    qTabArith_runs hF hLa s1 hU21
  have hL2' : regVal s2 rL = L := (hkeep rL (by decide)).trans (hL1.trans hLreg)
  have hN2' : regVal s2 rN = n := (hkeep rN (by decide)).trans (hN1.trans hNreg)
  have hAdr2 : regVal s2 rAdr = cbW := hkeep rAdr (by decide) |>.trans hAdr1
  have hQb2 : regVal s2 rQBase = qBaseW n L := hkeep rQBase (by decide) |>.trans hQb1
  have hBase2 : regVal s2 rBase = rbW n L u := hkeep rBase (by decide) |>.trans hBase1
  obtain ⟨s3, hZero, hZeroVal, hAdr3, hOne3, hTmp3, hZeroFrame⟩ :=
    zero4_runs s2 cbW hAdr2 hOne2 hTmp2 (by have := hLa.hCb4; exact this)
  have hG3 : regVal s3 rG = 0 :=
    (regVal_of_run_frame hZero (by decide : preserves rG (block zero4))).trans hG2
  have hGr3 : regVal s3 rGr = GQ u :=
    (regVal_of_run_frame hZero (by decide : preserves rGr (block zero4))).trans hGr2
  have hGt3 : regVal s3 rGt = GQ u :=
    (regVal_of_run_frame hZero (by decide : preserves rGt (block zero4))).trans hGt2
  have hQb3 : regVal s3 rQBase = qBaseW n L := by
    exact (regVal_of_run_frame hZero (by decide : preserves rQBase (block zero4))).trans hQb2
  have hNine3 : regVal s3 rNine = 9 :=
    (regVal_of_run_frame hZero (by decide : preserves rNine (block zero4))).trans hNine2
  have hBase3 : regVal s3 rBase = rbW n L u :=
    (regVal_of_run_frame hZero (by decide : preserves rBase (block zero4))).trans hBase2
  have hL3 : regVal s3 rL = L :=
    (regVal_of_run_frame hZero (by decide : preserves rL (block zero4))).trans hL2'
  have hN3 : regVal s3 rN = n :=
    (regVal_of_run_frame hZero (by decide : preserves rN (block zero4))).trans hN2'
  have hCnt3 : CntMem s3 cbW (fun _ => 0) := by
    intro a
    apply Fin.ext
    exact hZeroVal a
  have hReads3 : ReadsFlat s3 (rbW n L u) rr := by
    have hFrameAll : MemEqExcept s s3 (fun x => cbW ≤ x ∧ x < cbW + 4) := by
      have h1 : MemEqExcept s s1 (fun _ => False) := by
        intro x hx _
        show memVal s1 x = memVal s x
        show (s1.mem (encode (width n L) x)).val = (s.mem (encode (width n L) x)).val
        rw [hMem1]
      have h2 : MemEqExcept s1 s2 (fun _ => False) := by
        intro x hx _
        show memVal s2 x = memVal s1 x
        show (s2.mem (encode (width n L) x)).val = (s1.mem (encode (width n L) x)).val
        rw [hMem2]
      have h12 : MemEqExcept s s2 (fun _ => False) :=
        memEqExcept_weaken (fun x hx => by rcases hx with h | h <;> exact h)
          (memEqExcept_trans h1 h2)
      exact memEqExcept_weaken (fun x hx => by
        rcases hx with h | h
        · exact False.elim h
        · exact h) (memEqExcept_trans h12 hZeroFrame)
    exact readsFlat_of_memEqExcept hReads hFrameAll (by have := hLa.hRbW; omega)
      (fun x hx1 hx2 hx => by
        have := AssemblyP1.Noisy5BLGuardRAM43.cb_le_rb hLa
        omega)
  obtain ⟨t, hLoop, hTab, hGT, hGrT, hGtT, hQbT, hNineT, hBaseT, hLrT, hNrT, hOneT, hReadsT,
      hCntT, hLoopFrame⟩ :=
    qTabLoop_aux_frame hF hLa hL2 rr (GQ u) s3 0 (by omega) hReads3 hG3 hGr3 hGt3 hQb3
      hNine3 hBase3 hL3 hN3 hOne3 hCnt3 (QInv_zero s3 (qBaseW n L) u rr)
  have hsum : (∑ i ∈ Finset.range (GQ u), (qGroup n (GQ u) (0 + i)).card) = n := by
    have hGQpos : 0 < GQ u := AssemblyP1.Noisy5BLGuardPsi.GQ_pos u
    have h := (show (∑ i ∈ Finset.range (GQ u), (qGroup n (GQ u) i).card) = n from by
      rw [← Fin.sum_univ_eq_sum_range (fun i => (qGroup n (GQ u) i).card) (GQ u)]
      exact sum_qGroup_card hGQpos)
    simpa using h
  have hLoop' : Runs qTabLoop s3 t ((16 * L + 136) * n + 96 * GQ u + 1) := by
    have h := hLoop
    rw [hsum] at h
    exact h
  refine ⟨t, ?_, ?_, ?_, ?_, hReadsT, hCntT, ?_⟩
  · have hAll := Runs.seq (Runs.seq hLoad hArith) (Runs.seq hZero hLoop')
    have hcost : 1 + (1 + 17 + 19) + (1 + 15 + ((16 * L + 136) * n + 96 * GQ u + 1)) =
        (16 * L + 136) * n + 96 * GQ u + 55 := by ring
    exact hcost ▸ hAll
  · rw [Nat.zero_add] at hTab
    exact qTabMem_of_QInv hTab
  · rw [Nat.zero_add] at hGT
    exact hGT
  · exact hGrT
  · -- the composite frame
    have h1 : MemEqExcept s s1 (fun _ => False) := by
      intro x hx _
      show memVal s1 x = memVal s x
      show (s1.mem (encode (width n L) x)).val = (s.mem (encode (width n L) x)).val
      rw [hMem1]
    have h2 : MemEqExcept s1 s2 (fun _ => False) := by
      intro x hx _
      show memVal s2 x = memVal s1 x
      show (s2.mem (encode (width n L) x)).val = (s1.mem (encode (width n L) x)).val
      rw [hMem2]
    have h12 : MemEqExcept s s2 (fun _ => False) :=
      memEqExcept_weaken (fun x hx => by rcases hx with h | h <;> exact h)
        (memEqExcept_trans h1 h2)
    have h123 : MemEqExcept s s3 (fun x => (cbW ≤ x ∧ x < cbW + 4)) :=
      memEqExcept_weaken (fun x hx => by
        rcases hx with h | h
        · exact False.elim h
        · exact h) (memEqExcept_trans h12 hZeroFrame)
    have h1234 : MemEqExcept s t (fun x =>
        ((cbW ≤ x ∧ x < cbW + 4)) ∨
        ((qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) ∨ (cbW ≤ x ∧ x < cbW + 4))) :=
      memEqExcept_trans h123 hLoopFrame
    exact memEqExcept_weaken (fun x hx => by
      rcases hx with h | h | h
      · exact Or.inr h
      · exact Or.inl h
      · exact Or.inr h) h1234

end AssemblyP1.Noisy5BLGuardRAM45
