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
  readCount_le setup_runs UWordFits uWordFits_of_gate)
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
  gbW bndBaseW guardState layoutW_facts nL_ge)
open AssemblyP1.Noisy5BLGuardRAM35 (update4_zero update4_zero_other encode_zero
  e43_after_pre_runs)
open AssemblyP1.Noisy5BLGuardRAM36 (preCodeW preCodeW_runs)
open AssemblyP1.Noisy5BLGuardRAM37 (DataDisj guardIn20W_frame regVal_zero_one_of_runs
  PassFrame readsFlat_frame genomeFlat_frame frame_scratch frame_below_cb accMem_frame
  qTabMem_frame supIn_frame)
open AssemblyP1.Noisy5BLGuardRAM38 (zero4 zero4_length zero4_runs outerBody_runs_disj
  ReadsMem_frame_disj)
open AssemblyP1.Noisy5BLGuardRAM39 (letterAccCode letterAcc_runs
  letterPassAt_runs_frame letterSetup letterSetup_runs_of zeroAll zeroAll_runs ldList_runs_of
  dataDisj_layout regVal_zeroAll_of)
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
open AssemblyP1.Noisy5BLGuardPsi (GQ qGroup qStart qStop gate)
open AssemblyP1.Noisy5BLGuardQ7 (gateSmall)
open AssemblyP1.Noisy5BLGuardRAM26 (gateSmall_at_u34_of_gate)
open AssemblyP1.Noisy5BLGuardRAM34 (e43CodeW)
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
      regVal t rL = regVal s rL ∧ regVal t rN = regVal s rN ∧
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
  refine ⟨t, ?_, ?_, ?_, ?_, hReadsT, hCntT, ?_, ?_, ?_⟩
  · have hAll := Runs.seq (Runs.seq hLoad hArith) (Runs.seq hZero hLoop')
    have hcost : 1 + (1 + 17 + 19) + (1 + 15 + ((16 * L + 136) * n + 96 * GQ u + 1)) =
        (16 * L + 136) * n + 96 * GQ u + 55 := by ring
    exact hcost ▸ hAll
  · rw [Nat.zero_add] at hTab
    exact qTabMem_of_QInv hTab
  · rw [Nat.zero_add] at hGT
    exact hGT
  · exact hGrT
  · exact hLrT.trans hLreg.symm
  · exact hNrT.trans hNreg.symm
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

/-- Scratch cells are outside the three regions written by the passes. -/
theorem not_regions_SBw {n L u k : ℕ} (hLa : LayoutW n L u) (hk : k < 32) :
    ¬(gBaseW n L u ≤ SBw n L + k ∧ SBw n L + k < gBaseW n L u + L) ∧
    ¬(cbW ≤ SBw n L + k ∧ SBw n L + k < cbW + 4) ∧
    ¬(n * L + 4 ≤ SBw n L + k ∧ SBw n L + k < n * L + 12) := by
  have hg : gBaseW n L u = n * L + 16 + 9 * GQ u := rfl
  have hcb : cbW = 17 := rfl
  have hGQ : 0 < GQ u := AssemblyP1.Noisy5BLGuardPsi.GQ_pos u
  have h12 : n * L + 12 ≤ SBw n L := hLa.hnL12_SB
  have hgSB : gBaseW n L u + L ≤ SBw n L := hLa.hg_SB
  have hqSB : qBaseW n L + 9 * GQ u ≤ SBw n L := hLa.hq_SB
  constructor
  · rintro ⟨h1, h2⟩; omega
  constructor
  · rintro ⟨h1, h2⟩; omega
  · rintro ⟨h1, h2⟩; omega

/-- Low cells are outside the three regions written by the passes. -/
theorem not_regions_low {n L u k : ℕ} (hnL : 17 ≤ n * L) (hk : k < cbW) :
    ¬(gBaseW n L u ≤ k ∧ k < gBaseW n L u + L) ∧
    ¬(cbW ≤ k ∧ k < cbW + 4) ∧
    ¬(n * L + 4 ≤ k ∧ k < n * L + 12) := by
  have hg : gBaseW n L u = n * L + 16 + 9 * GQ u := rfl
  have hcb : cbW = 17 := rfl
  have hGQ : 0 < GQ u := AssemblyP1.Noisy5BLGuardPsi.GQ_pos u
  constructor
  · rintro ⟨h1, h2⟩; omega
  constructor
  · rintro ⟨h1, h2⟩; omega
  · rintro ⟨h1, h2⟩; omega

/-- A cell at or above `gBase` is outside the `(Q)` table. -/
theorem not_qtab_of_ge {n L u x : ℕ} (hx : gBaseW n L u ≤ x) :
    ¬(qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) := by
  have hq : qBaseW n L = n * L + 16 := rfl
  have hg : gBaseW n L u = n * L + 16 + 9 * GQ u := rfl
  omega

/-- A cell at or above the end of the `(Q)` table is outside it. -/
theorem not_qtab_of_ge_end {n L u x : ℕ} (hx : qBaseW n L + 9 * GQ u ≤ x) :
    ¬(qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) := by
  omega

/-- A cell at or above `gBase` is outside the accumulator region. -/
theorem not_acc_of_ge {n L u x : ℕ} (hx : gBaseW n L u ≤ x) :
    ¬(n * L + 4 ≤ x ∧ x < n * L + 12) := by
  have hg : gBaseW n L u = n * L + 16 + 9 * GQ u := rfl
  have hGQ : 0 < GQ u := AssemblyP1.Noisy5BLGuardPsi.GQ_pos u
  omega

/-- A cell at or above `n L + 12` is outside the accumulator region. -/
theorem not_acc_of_ge_nl {n L x : ℕ} (hx : n * L + 12 ≤ x) :
    ¬(n * L + 4 ≤ x ∧ x < n * L + 12) := by
  omega

/-- A low cell is outside the `(Q)` table. -/
theorem not_qtab_low {n L u k : ℕ} (hnL : 17 ≤ n * L) (hk : k < cbW) :
    ¬(qBaseW n L ≤ k ∧ k < qBaseW n L + 9 * GQ u) := by
  have hq : qBaseW n L = n * L + 16 := rfl
  have hcb : cbW = 17 := rfl
  omega

/-- A cell below `gBase` is outside the `gBase` region. -/
theorem not_gbase_region_of_le {n L u x : ℕ} (hx : x < gBaseW n L u) :
    ¬(gBaseW n L u ≤ x ∧ x < gBaseW n L u + L) := by
  omega

/-- A cell at or above `gBase + L` is outside the `gBase` region. -/
theorem not_gbase_region_of_ge {n L u x : ℕ} (hx : gBaseW n L u + L ≤ x) :
    ¬(gBaseW n L u ≤ x ∧ x < gBaseW n L u + L) := by
  omega

/-- A cell at or above `cb + 4` is outside the count table. -/
theorem not_cb_region_of_ge {x : ℕ} (hx : cbW + 4 ≤ x) :
    ¬(cbW ≤ x ∧ x < cbW + 4) := by
  omega

/-! ## 4. Reassembling the full bundle from the reduced one -/

/-- **The guard bundle after the preprocessing.**  If `GuardIn20W0` holds at
`st`, the pass changes nothing outside `[gBase, gBase+L)`, `[cb, cb+4)` and
`[n L+4, n L+12)`, the genome copy and the count table are the ones it
builds, the accumulators and the `(Q)` table are the ones it built, and
registers `0` and `1` hold `n` and `L`, then `GuardIn20W` holds at the final
state.  The two table inputs are conclusions, not hypotheses. -/
theorem guardIn20W_frame_of {n L u B2 rb gb bndBase : ℕ}
    {g : DNARead L} {rr : Fin n → DNARead L} {st t : State (width n L)}
    (hLa : LayoutW n L u) (hnL : 17 ≤ n * L)
    (h : GuardIn20W0 st L n u B2 rb gb cbW (gBaseW n L u) (qBaseW n L) bndBase g rr)
    (hd : DataDisj n L u cbW (gBaseW n L u) (qBaseW n L) rb gb)
    (hframe : ∀ x, x < 2 ^ width n L → ¬(gBaseW n L u ≤ x ∧ x < gBaseW n L u + L) →
      ¬(cbW ≤ x ∧ x < cbW + 4) → ¬(n * L + 4 ≤ x ∧ x < n * L + 12) →
      ¬(qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) → memVal t x = memVal st x)
    (hGMem : GMem t (gBaseW n L u) g)
    (hCnt : CntMem t cbW (fun a => readCount g a))
    (hAcc : AccMem t (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hQTab : AssemblyP1.Noisy5BLGuardRAM6.QTabMem t (qBaseW n L) n L u rr)
    (hN : regVal t 0 = n) (hL : regVal t 1 = L) :
    GuardIn20W t L n u B2 rb gb cbW (gBaseW n L u) (qBaseW n L) bndBase g rr := by
  have hCbGBase : cbW + 4 ≤ gBaseW n L u := hd.cbGBase
  have hCbGb : cbW + 4 ≤ gb := hd.cbGb
  have hCbRb : cbW + 4 ≤ rb := hd.cbRb
  have hCbQBase : cbW + 4 ≤ qBaseW n L := hd.cbQBase
  have hCbNL := hd.hCbNL
  have hCb5 := hd.hCb5
  have hAccGBase := hd.hAccGBase
  have hScratchGBase := hd.hScratchGBase
  have hGBaseRb := hd.hGBaseRb
  have hGBaseGb := hd.hGBaseGb
  have hQBaseGBase := hd.hQBaseGBase
  have hGBaseW : gBaseW n L u < 2 ^ width n L := by have := h.hGw; omega
  have hlow : ∀ k, k < cbW → memVal t k = memVal st k := by
    intro k hk
    have h3 := not_regions_low (u := u) hnL hk
    have hq := not_qtab_low (u := u) hnL hk
    exact hframe k (lt_pow_width (n := n) (L := L) (c := k) (by have h : cbW = 17 := rfl; omega)) h3.1 h3.2.1 h3.2.2 hq
  have hsb : ∀ k, k < 32 →
      memVal t (SBw n L + k) = memVal st (SBw n L + k) := by
    intro k hk
    have h3 := not_regions_SBw hLa hk
    have hq : ¬(qBaseW n L ≤ SBw n L + k ∧
        SBw n L + k < qBaseW n L + 9 * GQ u) :=
      not_qtab_of_ge_end (n := n) (L := L) (u := u) (x := SBw n L + k)
        (by have := hLa.hq_SB; omega)
    exact hframe _ (SBw_add_lt_width n L k hk) h3.1 h3.2.1 h3.2.2 hq
  refine
    { hN := hN, hL := hL
      hU := (hlow 1 (by decide)).trans h.hU
      hCb := (hsb 0 (by norm_num)).trans h.hCb
      hGBase := (hsb 1 (by norm_num)).trans h.hGBase
      hQBase := (hsb 2 (by norm_num)).trans h.hQBase
      hNL4 := (hsb 3 (by norm_num)).trans h.hNL4
      hNL8 := (hsb 4 (by norm_num)).trans h.hNL8
      hU2 := (hsb 5 (by norm_num)).trans h.hU2
      hOne := (hsb 7 (by norm_num)).trans h.hOne
      hReads := ?_
      hGenome := ?_
      hGMem := hGMem
      hCnt := hCnt
      hAcc := hAcc
      hQTab := hQTab
      hCb4 := h.hCb4, hQw := h.hQw, hGw := h.hGw
      hMem0 := (hlow 0 (by decide)).trans h.hMem0
      hMemRb := (hlow 3 (by decide)).trans h.hMemRb
      hMemGb := (hlow 4 (by decide)).trans h.hMemGb
      hMemL := (hsb 16 (by norm_num)).trans h.hMemL
      hBndBase := (hsb 8 (by norm_num)).trans h.hBndBase
      hC0v := (hsb 9 (by norm_num)).trans h.hC0v
      hL59v := (hsb 10 (by norm_num)).trans h.hL59v
      hBTv := (hsb 11 (by norm_num)).trans h.hBTv
      hBDenv := (hsb 12 (by norm_num)).trans h.hBDenv
      hGBv := (hsb 13 (by norm_num)).trans h.hGBv
      hZero := (hsb 14 (by norm_num)).trans h.hZero
      hOnev := (hsb 15 (by norm_num)).trans h.hOnev
      hBndDisjR := h.hBndDisjR, hDisjG := h.hDisjG, hBndW := h.hBndW,
      hRbW := h.hRbW, hGbW := h.hGbW, hLow := h.hLow, hSB := h.hSB,
      hCbOut := h.hCbOut, hAcc4Out := h.hAcc4Out, hAcc8Out := h.hAcc8Out,
      hAccW := h.hAccW, hQOut := h.hQOut, hGBaseOut := h.hGBaseOut }
  · -- the read family
    intro i j
    have hi : i.val < n := i.isLt
    have hj : j.val < L := j.isLt
    have hx : rb + i.val * L + j.val < 2 ^ width n L := by
      have hlt : i.val * L + j.val < n * L := by
        calc i.val * L + j.val < i.val * L + L := by omega
          _ = (i.val + 1) * L := by ring
          _ ≤ n * L := Nat.mul_le_mul_right _ (by omega)
      have hw := h.hRbW
      omega
    have hxG : gBaseW n L u ≤ rb + i.val * L + j.val := by omega
    calc t.mem (encode (width n L) (rb + i.val * L + j.val))
        = st.mem (encode (width n L) (rb + i.val * L + j.val)) :=
          mem_eq_of_memVal_eq (hframe _ hx
            (not_gbase_region_of_ge (n := n) (L := L) (u := u) (x := _) (by omega))
            (not_cb_region_of_ge (x := _) (by omega))
            (not_acc_of_ge (n := n) (L := L) (u := u) (x := _) hxG)
            (not_qtab_of_ge (n := n) (L := L) (u := u) (x := _) hxG))
      _ = encode (width n L) (rr i j).val := h.hReads i j
  · -- the genome copy
    intro j
    have hj : j.val < L := j.isLt
    have hx : gb + j.val < 2 ^ width n L := by have := h.hGbW; omega
    have hxG : gBaseW n L u ≤ gb + j.val := by omega
    calc t.mem (encode (width n L) (gb + j.val))
        = st.mem (encode (width n L) (gb + j.val)) :=
          mem_eq_of_memVal_eq (hframe _ hx
            (not_gbase_region_of_ge (n := n) (L := L) (u := u) (x := _) (by omega))
            (not_cb_region_of_ge (x := _) (by omega))
            (not_acc_of_ge (n := n) (L := L) (u := u) (x := _) hxG)
            (not_qtab_of_ge (n := n) (L := L) (u := u) (x := _) hxG))
      _ = encode (width n L) (g j).val := h.hGenome j

theorem zeroAll_reduced_runs {n L u B2 rb gb cb gBase qbase bndBase : ℕ}
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (h : GuardIn20W0 st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hCbNL : cb ≤ n * L) :
    ∃ t, Runs (zeroAll n L) st t 73 ∧
      CntMem t cb (fun _ => 0) ∧
      AccMem t (n * L + 4) (n * L + 8) (fun _ => 0) (fun _ => 0) ∧
      regVal t rAdr = n * L + 11 ∧ regVal t rTmp = 0 ∧ regVal t rOne = 1 ∧
      (∀ x, x < 2 ^ width n L → ¬(cb ≤ x ∧ x < cb + 4) →
        ¬(n * L + 4 ≤ x ∧ x < n * L + 12) → memVal t x = memVal st x) := by
  -- (A) rAdr = cb, rTmp = 0, rOne = 1
  obtain ⟨s1, hA, hAv, hAm⟩ :=
    ldList_runs_of st [(rAdr, SBw n L + 0), (rTmp, SBw n L + 14), (rOne, SBw n L + 15)]
      (fun r => if r = rAdr then cb else if r = rTmp then 0 else if r = rOne then 1 else 0)
      13 rfl
      (by show [rAdr, rTmp, rOne].Nodup; decide)
      (by show rLdTmp ∉ [rAdr, rTmp, rOne]; decide)
      (by
        intro a ha
        obtain ⟨r, hr⟩ := ha
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with h | h | h
        · obtain ⟨rfl, rfl⟩ := h; exact SBw_add_lt_width n L 0 (by norm_num)
        · obtain ⟨rfl, rfl⟩ := h; exact SBw_add_lt_width n L 14 (by norm_num)
        · obtain ⟨rfl, rfl⟩ := h; exact SBw_add_lt_width n L 15 (by norm_num))
      (by
        intro r a hr
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with h | h | h
        · obtain ⟨rfl, rfl⟩ := h
          rw [ite_eq_left rfl]
          exact h.hCb
        · obtain ⟨rfl, rfl⟩ := h
          rw [ite_eq_right (by decide), ite_eq_left rfl]
          exact h.hZero
        · obtain ⟨rfl, rfl⟩ := h
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
          exact h.hOnev)
  have hAadr : regVal s1 rAdr = cb := by
    have := hAv rAdr (SBw n L + 0) (by simp)
    rwa [ite_eq_left rfl] at this
  have hAtmp : regVal s1 rTmp = 0 := by
    have := hAv rTmp (SBw n L + 14) (by simp)
    rwa [ite_eq_right (by decide), ite_eq_left rfl] at this
  have hAone : regVal s1 rOne = 1 := by
    have := hAv rOne (SBw n L + 15) (by simp)
    rwa [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at this
  -- (B) zero the count table
  obtain ⟨s2, hB, hBz, hBadr, hBone, hBtmp, hBfr⟩ :=
    zero4_runs s1 cb hAadr hAone hAtmp h.hCb4
  have hSB : n * L + 4 < SBw n L := nL_lt_SBw n L
  have hcell3 : memVal s2 (SBw n L + 3) = n * L + 4 := by
    rw [hBfr _ (SBw_add_lt_width n L 3 (by norm_num)) (by omega), memVal_congr hAm]
    exact h.hNL4
  -- (C) rAdr = n L + 4
  obtain ⟨s3, hC, hCv, hCm⟩ :=
    ldList_runs_of s2 [(rAdr, SBw n L + 3)] (fun _ => n * L + 4) 5 rfl
      (by simp) (by show rLdTmp ∉ [rAdr]; decide)
      (by
        intro a ha
        obtain ⟨r, hr⟩ := ha
        simp only [List.mem_singleton, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact SBw_add_lt_width n L 3 (by norm_num))
      (by
        intro r a hr
        simp only [List.mem_singleton, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hcell3)
  have hCadr : regVal s3 rAdr = n * L + 4 := hCv rAdr (SBw n L + 3) (by simp)
  have hCone : regVal s3 rOne = 1 :=
    (regVal_of_preserves hC (ldList_preserves _ (by decide) (by show rOne ∉ [rAdr]; decide))).trans hBone
  have hCtmp : regVal s3 rTmp = 0 :=
    (regVal_of_preserves hC (ldList_preserves _ (by decide) (by show rTmp ∉ [rAdr]; decide))).trans hBtmp
  -- (D) zero the sums
  obtain ⟨s4, hD, hDz, hDadr, hDone, hDtmp, hDfr⟩ :=
    zero4_runs s3 (n * L + 4) hCadr hCone hCtmp (by have := h.hAccW; omega)
  have hcell4 : memVal s4 (SBw n L + 4) = n * L + 8 := by
    rw [hDfr _ (SBw_add_lt_width n L 4 (by norm_num)) (by omega),
      memVal_congr hCm, hBfr _ (SBw_add_lt_width n L 4 (by norm_num)) (by omega),
      memVal_congr hAm]
    exact h.hNL8
  -- (E) rAdr = n L + 8
  obtain ⟨s5, hE, hEv, hEm⟩ :=
    ldList_runs_of s4 [(rAdr, SBw n L + 4)] (fun _ => n * L + 8) 5 rfl
      (by simp) (by show rLdTmp ∉ [rAdr]; decide)
      (by
        intro a ha
        obtain ⟨r, hr⟩ := ha
        simp only [List.mem_singleton, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact SBw_add_lt_width n L 4 (by norm_num))
      (by
        intro r a hr
        simp only [List.mem_singleton, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hcell4)
  have hEadr : regVal s5 rAdr = n * L + 8 := hEv rAdr (SBw n L + 4) (by simp)
  have hEone : regVal s5 rOne = 1 :=
    (regVal_of_preserves hE (ldList_preserves _ (by decide) (by show rOne ∉ [rAdr]; decide))).trans hDone
  have hEtmp : regVal s5 rTmp = 0 :=
    (regVal_of_preserves hE (ldList_preserves _ (by decide) (by show rTmp ∉ [rAdr]; decide))).trans hDtmp
  -- (F) zero the square sums
  obtain ⟨s6, hF, hFz, hFadr, hFone, hFtmp, hFfr⟩ :=
    zero4_runs s5 (n * L + 8) hEadr hEone hEtmp (by have := h.hAccW; omega)
  have hAll : Runs (zeroAll n L) st s6 73 := by
    have h0 := Runs.seq hA (Runs.seq hB (Runs.seq hC (Runs.seq hD (Runs.seq hE hF))))
    have hc : 1 + 13 + (1 + 15 + (1 + 5 + (1 + 15 + (1 + 5 + 15)))) = 73 := by norm_num
    exact hc ▸ h0
  have hframe : ∀ x, x < 2 ^ width n L → ¬(cb ≤ x ∧ x < cb + 4) →
      ¬(n * L + 4 ≤ x ∧ x < n * L + 12) → memVal s6 x = memVal st x := by
    intro x hx hcb hacc
    have h6 : memVal s6 x = memVal s5 x := hFfr x hx (by omega)
    have h5 : memVal s5 x = memVal s4 x := memVal_congr hEm
    have h4 : memVal s4 x = memVal s3 x := hDfr x hx (by omega)
    have h3 : memVal s3 x = memVal s2 x := memVal_congr hCm
    have h2 : memVal s2 x = memVal s1 x := hBfr x hx hcb
    have h1 : memVal s1 x = memVal st x := memVal_congr hAm
    rw [h6, h5, h4, h3, h2, h1]
  refine ⟨s6, hAll, ?_, ?_, hFadr, hFtmp, hFone, hframe⟩
  · -- the count table is zero
    intro a
    have ha : a.val < 4 := a.isLt
    have hz : memVal s6 (cb + a.val) = 0 := by
      have h6 : memVal s6 (cb + a.val) = memVal s5 (cb + a.val) :=
        hFfr _ (by have := h.hCb4; omega) (by omega)
      have h5 : memVal s5 (cb + a.val) = memVal s4 (cb + a.val) := memVal_congr hEm
      have h4 : memVal s4 (cb + a.val) = memVal s3 (cb + a.val) :=
        hDfr _ (by have := h.hCb4; omega) (by omega)
      have h3 : memVal s3 (cb + a.val) = memVal s2 (cb + a.val) := memVal_congr hCm
      rw [h6, h5, h4, h3]
      exact hBz a
    apply Fin.ext
    show (s6.mem (encode (width n L) (cb + a.val))).val = (encode (width n L) 0).val
    rw [← memVal_def, hz, encode_zero]
    rfl
  · constructor
    · intro a
      have ha : a.val < 4 := a.isLt
      have hz : memVal s6 (n * L + 4 + a.val) = 0 := by
        have h6 : memVal s6 (n * L + 4 + a.val) = memVal s5 (n * L + 4 + a.val) :=
          hFfr _ (by have := h.hAccW; omega) (by omega)
        have h5 : memVal s5 (n * L + 4 + a.val) = memVal s4 (n * L + 4 + a.val) :=
          memVal_congr hEm
        rw [h6, h5]
        exact hDz a
      apply Fin.ext
      show (s6.mem (encode (width n L) (n * L + 4 + a.val))).val =
        (encode (width n L) 0).val
      rw [← memVal_def, hz, encode_zero]
      rfl
    · intro a
      have hz : memVal s6 (n * L + 8 + a.val) = 0 := hFz a
      apply Fin.ext
      show (s6.mem (encode (width n L) (n * L + 8 + a.val))).val =
        (encode (width n L) 0).val
      rw [← memVal_def, hz, encode_zero]
      rfl


theorem letterAcc_reduced_runs {n L u : ℕ} (hLa : LayoutW n L u) (hF : UWordFits n L)
    (hnL : 17 ≤ n * L) {g : DNARead L} {rr : Fin n → DNARead L}
    {st : State (width n L)}
    (h : GuardIn20W0 st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) :
    ∃ t, Runs (letterAccCode n L) st t (16 * (n * L) + 136 * n + 105) ∧
      AccMem t (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr) ∧
      CntMem t cbW (fun _ => 0) ∧
      regVal t 0 = n ∧ regVal t 1 = L ∧
      (∀ x, x < 2 ^ width n L → ¬(gBaseW n L u ≤ x ∧ x < gBaseW n L u + L) →
        ¬(cbW ≤ x ∧ x < cbW + 4) → ¬(n * L + 4 ≤ x ∧ x < n * L + 12) →
        memVal t x = memVal st x) := by
  have hd := dataDisj_layout hLa hnL
  have hCbNL : cbW ≤ n * L := hd.hCbNL
  have hSB : n * L + 4 < SBw n L := nL_lt_SBw n L
  have hnL12 : n * L + 12 ≤ SBw n L := hLa.hnL12_SB
  have hgSB : gBaseW n L u + L ≤ SBw n L := hLa.hg_SB
  have hrbSB : SBw n L + 32 ≤ rbW n L u := hLa.hrbSB
  have hSB17 : 17 ≤ SBw n L := hLa.hSB17
  have hCb17 : cbW = 17 := rfl
  -- 1. the zeroing
  obtain ⟨s1, h1, h1cnt, h1acc, _h1adr, _h1tmp, _h1one, h1fr⟩ := zeroAll_reduced_runs h hCbNL
  -- 2. the four bundle cells survive the zeroing
  have hout : ∀ x, x < 2 ^ width n L → ¬(n * L + 4 ≤ x ∧ x < n * L + 12) →
      ¬(cbW ≤ x ∧ x < cbW + 4) → memVal s1 x = memVal st x := by
    intro x hx hacc hcb
    exact h1fr x hx hcb hacc
  have hc0 : memVal s1 (SBw n L + 0) = cbW := by
    rw [hout _ (SBw_add_lt_width n L 0 (by norm_num)) (by omega) (by omega)]
    exact h.hCb
  have hc3 : memVal s1 (SBw n L + 3) = n * L + 4 := by
    rw [hout _ (SBw_add_lt_width n L 3 (by norm_num)) (by omega) (by omega)]
    exact h.hNL4
  have hc4 : memVal s1 (SBw n L + 4) = n * L + 8 := by
    rw [hout _ (SBw_add_lt_width n L 4 (by norm_num)) (by omega) (by omega)]
    exact h.hNL8
  have hcrb : memVal s1 cellRb = rbW n L u := by
    rw [hout _ (by unfold cellRb; exact lt_pow_width (n := n) (L := L) (c := 3) (by norm_num))
      (by unfold cellRb; omega) (by unfold cellRb cbW; omega)]
    exact h.hMemRb
  -- 3. the register setup
  obtain ⟨s2, h2, h2cntR, h2sumB, h2sqB, h2base, h2mem⟩ :=
    letterSetup_runs_of hc0 hc3 hc4 hcrb
  have h2N : regVal s2 rN = n := by
    have hp : preserves rN (block (letterSetup n L)) :=
      ldList_preserves _ (by decide) (by show rN ∉ [rCnt, rSumBase, rSqBase, rBase]; decide)
    have h1N : regVal s1 rN = n :=
      (regVal_zeroAll_of h1 (r := rN) (by decide) (by decide) (by decide) (by decide)).trans
        h.hN
    exact (regVal_of_preserves h2 hp).trans h1N
  have h2L : regVal s2 rL = L := by
    have hp : preserves rL (block (letterSetup n L)) :=
      ldList_preserves _ (by decide) (by show rL ∉ [rCnt, rSumBase, rSqBase, rBase]; decide)
    have h1L : regVal s1 rL = L :=
      (regVal_zeroAll_of h1 (r := rL) (by decide) (by decide) (by decide) (by decide)).trans
        h.hL
    exact (regVal_of_preserves h2 hp).trans h1L
  -- 4. the read region survives the zeroing
  have hReads1 : ReadsFlat s1 (rbW n L u) rr := by
    intro i j
    have hi : i.val < n := i.isLt
    have hj : j.val < L := j.isLt
    have hx : rbW n L u + i.val * L + j.val < 2 ^ width n L := by
      have hw := h.hRbW
      have h1 : i.val * L + j.val < n * L := by
        calc i.val * L + j.val < i.val * L + L := by omega
          _ = (i.val + 1) * L := by ring
          _ ≤ n * L := Nat.mul_le_mul_right _ (by omega)
      omega
    have h1 : memVal s1 (rbW n L u + i.val * L + j.val) =
        memVal st (rbW n L u + i.val * L + j.val) :=
      h1fr _ hx (by omega) (by omega)
    calc s1.mem (encode (width n L) (rbW n L u + i.val * L + j.val))
        = st.mem (encode (width n L) (rbW n L u + i.val * L + j.val)) := Fin.ext h1
      _ = encode (width n L) (rr i j) := h.hReads i j
  have hReads2 : ReadsFlat s2 (rbW n L u) rr := by
    intro i j
    rw [h2mem]
    exact hReads1 i j
  have hCnt2 : CntMem s2 cbW (fun _ => 0) := by
    intro a
    rw [h2mem]
    exact h1cnt a
  have hAcc2 : AccMem s2 (n * L + 4) (n * L + 8) (fun _ => 0) (fun _ => 0) := by
    constructor
    · intro a; rw [h2mem]; exact h1acc.1 a
    · intro a; rw [h2mem]; exact h1acc.2 a
  -- 5. the letter pass, with its frame
  obtain ⟨s3, h3, h3acc, h3cnt, _h3one, _h3cntR, _h3sumB, _h3sqB, h3L, _h3I, h3N, h3fr⟩ :=
    letterPassAt_runs_frame s2 rr (rbW n L u) cbW (n * L + 4) (n * L + 8)
      hLa.hLW h.hRbW hF.h4w hF.hfitS hF.hfitQ hF.hfit2 hF.hw1
      (by right; omega) (by right; omega) (by right; omega)
      h.hCb4 (by have := hLa.hAccW; omega) (by have := hLa.hAccW; omega)
      (by omega) (by omega) (by omega)
      h2N h2L h2base h2cntR h2sumB h2sqB hReads2 hCnt2 hAcc2
  -- 6. the frame from `st` to `s3`
  have hframe : ∀ x, x < 2 ^ width n L → ¬(gBaseW n L u ≤ x ∧ x < gBaseW n L u + L) →
      ¬(cbW ≤ x ∧ x < cbW + 4) → ¬(n * L + 4 ≤ x ∧ x < n * L + 12) →
      memVal s3 x = memVal st x := by
    intro x hx hg hcb hnoacc
    by_cases hacc : n * L + 4 ≤ x ∧ x < n * L + 12
    · exact absurd hacc hnoacc
    · have hnc : ∀ b : DNA, encode (width n L) x ≠ encode (width n L) (cbW + b.val) := by
        intro b
        have hb4 : cbW + b.val < 2 ^ width n L := by
          have := b.isLt; have := h.hCb4; omega
        exact encode_ne hx hb4 (by have := b.isLt; omega)
      have hns : ∀ b : DNA, encode (width n L) x ≠ encode (width n L) (n * L + 4 + b.val) := by
        intro b
        have hb4 : n * L + 4 + b.val < 2 ^ width n L := by
          have := b.isLt; have := hLa.hAccW; omega
        exact encode_ne hx hb4 (by have := b.isLt; omega)
      have hnq : ∀ b : DNA, encode (width n L) x ≠ encode (width n L) (n * L + 8 + b.val) := by
        intro b
        have hb4 : n * L + 8 + b.val < 2 ^ width n L := by
          have := b.isLt; have := hLa.hAccW; omega
        exact encode_ne hx hb4 (by have := b.isLt; omega)
      have h3' : memVal s3 x = memVal s2 x :=
        congrArg Fin.val (h3fr (encode (width n L) x) hnc hns hnq)
      have h2' : memVal s2 x = memVal s1 x := congrArg Fin.val (congrFun h2mem (encode (width n L) x))
      rw [h3', h2']
      exact h1fr x hx hcb hacc
  refine ⟨s3, ?_, h3acc, h3cnt, h3N, h3L, hframe⟩
  have h0 := Runs.seq h1 (Runs.seq h2 h3)
  have hc : 1 + 73 + (1 + 17 + (16 * (n * L) + 136 * n + 13)) =
      16 * (n * L) + 136 * n + 105 := by ring
  exact hc ▸ h0


/-- The preprocessing cost is linear: with `u ≤ n` the exact cost
`32 nL + 272 n + 96 GQ u + 36 L + 217` is at most `3533 (nL + 1)`. -/
theorem pre_cost_bound {n L u : ℕ} (hn : 0 < n) (hL : 0 < L) (hu : u ≤ n) :
    32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217 ≤ 3533 * (n * L + 1) := by
  have hGQ : GQ u ≤ 6 * n + 25 := by unfold GQ; omega
  have hGQ96 : 96 * GQ u ≤ 576 * n + 2400 := by
    have := Nat.mul_le_mul_left 96 hGQ
    omega
  have hnL1 : 1 ≤ n * L := Nat.mul_pos hn hL
  have hLx : L ≤ n * L := by
    calc L = 1 * L := (one_mul L).symm
      _ ≤ n * L := Nat.mul_le_mul_right L hn
  have hnx : n ≤ n * L := by
    calc n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * L := Nat.mul_le_mul_left n (by omega)
  omega

/-! ## 5. The global E43 theorem -/

/-- The preprocessing prefix: `B2`, the letter accumulators, the `(Q)` table,
the genome copy and the count table. -/
def preCode (n L : ℕ) : Code :=
  .seq (.seq b2Code (letterAccCode n L)) (.seq (qTabCode n L) (preCodeW n L))

/-- The whole pipeline: preprocessing, then the guard. -/
def globalCode (n L : ℕ) : Code := .seq (preCode n L) (e43CodeW n L)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- **E43 globally, with an explicit total constant.**  At the concrete layout
and gate facts, from the reduced bundle `GuardIn20W0` (no `hAcc`, no `hQTab`)
and the word fit of `B2`, the whole pipeline
`b2Code; letterAccCode; qTabCode; preCodeW; e43CodeW` runs in at most
`803542 (nL + 1)` steps and outputs `psiOK`.  This covers the preprocessing,
the guard and the output. -/
theorem e43_global_runsW {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hfit : 2 * 56 ^ (L - 1) < 2 ^ width n L)
    (h : GuardIn20W0 st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) :
    ∃ t K, Runs (globalCode n L) st t K ∧ K ≤ 803542 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  have hLa := layoutW_facts hF hL2
  have hnL : 17 ≤ n * L := nL_ge hF.hW hL2 hF.hLN
  have hd : DataDisj n L u cbW (gBaseW n L u) (qBaseW n L) (rbW n L u) (gbW n L u) :=
    dataDisj_layout hLa hnL
  have hCbNL := hd.hCbNL
  have hAccG := hd.hAccGBase
  have hScratchG := hd.hScratchGBase
  have hGBaseRb := hd.hGBaseRb
  have hGBaseGb := hd.hGBaseGb
  have hCbGBase := hd.cbGBase
  have hCbQBase := hd.cbQBase
  have hQBaseG := hd.hQBaseGBase
  have hCb5 := hd.hCb5
  have hcb17 : cbW = 17 := rfl
  have hq16 : qBaseW n L = n * L + 16 := rfl
  have hgBase : gBaseW n L u = n * L + 16 + 9 * GQ u := rfl
  have hSBfar : ∀ k, k < 32 →
      ¬(gBaseW n L u ≤ SBw n L + k ∧ SBw n L + k < gBaseW n L u + L) ∧
      ¬(cbW ≤ SBw n L + k ∧ SBw n L + k < cbW + 4) ∧
      ¬(n * L + 4 ≤ SBw n L + k ∧ SBw n L + k < n * L + 12) :=
    fun k hk => not_regions_SBw hLa hk
  have hLowfar : ∀ k, k < cbW →
      ¬(gBaseW n L u ≤ k ∧ k < gBaseW n L u + L) ∧
      ¬(cbW ≤ k ∧ k < cbW + 4) ∧
      ¬(n * L + 4 ≤ k ∧ k < n * L + 12) :=
    fun k hk => not_regions_low hnL hk
  -- (1) `B2` in cell 2
  obtain ⟨s1, hb2, _hAccB, hB2cell, h0b2, h1b2, hfrb2⟩ :=
    b2Code_runs st L (by omega) (lt_pow_width (by norm_num)) h.hL hfit
  have h1 : GuardIn20W0 s1 L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr :=
    GuardIn20W0.of_mem_eq_at_two hLa h hfrb2 (by rw [h0b2, h.hN]) (by rw [h1b2, h.hL])
  -- (2) the letter pass
  obtain ⟨s2, hLet, hAcc2, hCnt2, hN2, hL2r, hFrame2⟩ :=
    letterAcc_reduced_runs hLa (uWordFits_of_gate hgate hL2 hu3) hnL h1
  -- (3) the `(Q)` table
  have hReads2 : ReadsFlat s2 (rbW n L u) rr := by
    intro i j
    have hx : rbW n L u + i.val * L + j.val < 2 ^ width n L := by
      have hlt : i.val * L + j.val < n * L := by
        calc i.val * L + j.val < i.val * L + L := by omega
          _ = (i.val + 1) * L := by ring
          _ ≤ n * L := Nat.mul_le_mul_right _ (by omega)
      have := h1.hRbW
      omega
    have hacc : ¬(n * L + 4 ≤ rbW n L u + i.val * L + j.val ∧
        rbW n L u + i.val * L + j.val < n * L + 12) := by
      have := hGBaseRb
      have := hAccG
      omega
    calc s2.mem (encode (width n L) (rbW n L u + i.val * L + j.val))
        = s1.mem (encode (width n L) (rbW n L u + i.val * L + j.val)) :=
          mem_eq_of_memVal_eq (hFrame2 _ hx (by omega) (by omega) hacc)
      _ = encode (width n L) (rr i j).val := h1.hReads i j
  have hSB0_2 : memVal s2 (SBw n L + 0) = cbW :=
    (hFrame2 _ (SBw_add_lt_width n L 0 (by norm_num)) (hSBfar 0 (by norm_num)).1 (hSBfar 0 (by norm_num)).2.1 (hSBfar 0 (by norm_num)).2.2).trans
      h1.hCb
  have hSB2_2 : memVal s2 (SBw n L + 2) = qBaseW n L :=
    (hFrame2 _ (SBw_add_lt_width n L 2 (by norm_num)) (hSBfar 2 (by norm_num)).1 (hSBfar 2 (by norm_num)).2.1 (hSBfar 2 (by norm_num)).2.2).trans
      h1.hQBase
  have hSB5_2 : memVal s2 (SBw n L + 5) = u + 2 :=
    (hFrame2 _ (SBw_add_lt_width n L 5 (by norm_num)) (hSBfar 5 (by norm_num)).1 (hSBfar 5 (by norm_num)).2.1 (hSBfar 5 (by norm_num)).2.2).trans
      h1.hU2
  have hRb2 : memVal s2 cellRb = rbW n L u :=
    (hFrame2 _ (lt_pow_width (by norm_num)) (hLowfar 3 (by decide)).1 (hLowfar 3 (by decide)).2.1 (hLowfar 3 (by decide)).2.2).trans h1.hMemRb
  obtain ⟨s3, hTabRuns, hQTab3, hG3, hGr3, hReads3, hCnt3, hL3, hN3, hFrame3⟩ :=
    qTabCode_memEqExcept hF hLa hL2 s2 rr hReads2 hSB2_2 hRb2 hSB5_2 hSB0_2 hL2r hN2
  -- (4) the genome copy and the count table
  have hSB0_3 : memVal s3 (SBw n L + 0) = cbW :=
    (hFrame3 _ (SBw_add_lt_width n L 0 (by norm_num)) (by
      rintro (hp | hp)
      · exact not_qtab_of_ge_end (n := n) (L := L) (u := u) (x := SBw n L + 0) (le_trans hLa.hq_SB (Nat.le_add_right _ _)) hp
      · exact not_cb_region_of_ge (by have := hCbGBase; have := hScratchG; omega) hp)).trans
      hSB0_2
  have hSB1_2 : memVal s2 (SBw n L + 1) = gBaseW n L u :=
    (hFrame2 _ (SBw_add_lt_width n L 1 (by norm_num)) (hSBfar 1 (by norm_num)).1
      (hSBfar 1 (by norm_num)).2.1 (hSBfar 1 (by norm_num)).2.2).trans h1.hGBase
  have hSB1_3 : memVal s3 (SBw n L + 1) = gBaseW n L u :=
    (hFrame3 _ (SBw_add_lt_width n L 1 (by norm_num)) (by
      rintro (hp | hp)
      · exact not_qtab_of_ge_end (n := n) (L := L) (u := u) (x := SBw n L + 1) (le_trans hLa.hq_SB (Nat.le_add_right _ _)) hp
      · exact not_cb_region_of_ge (by have := hCbGBase; have := hScratchG; omega) hp)).trans
      hSB1_2
  have hGb2 : memVal s2 cellGb = gbW n L u :=
    (hFrame2 _ (lt_pow_width (by norm_num)) (hLowfar 4 (by decide)).1 (hLowfar 4 (by decide)).2.1 (hLowfar 4 (by decide)).2.2).trans h1.hMemGb
  have hGb3 : memVal s3 cellGb = gbW n L u :=
    (hFrame3 _ (lt_pow_width (by norm_num)) (by
      rintro (hp | hp)
      · exact not_qtab_low hnL (by decide) hp
      · exact (hLowfar 4 (by decide)).2.1 hp)).trans hGb2
  have hGen2 : GenomeFlat s2 (gbW n L u) g := by
    intro j
    have hx : gbW n L u + j.val < 2 ^ width n L := by have := h1.hGbW; omega
    have hacc : ¬(n * L + 4 ≤ gbW n L u + j.val ∧ gbW n L u + j.val < n * L + 12) :=
      not_acc_of_ge (n := n) (L := L) (u := u) (x := gbW n L u + j.val) (by have := hGBaseGb; omega)
    calc s2.mem (encode (width n L) (gbW n L u + j.val))
        = s1.mem (encode (width n L) (gbW n L u + j.val)) :=
          mem_eq_of_memVal_eq (hFrame2 _ hx (not_gbase_region_of_ge (by have := hGBaseGb; omega)) (not_cb_region_of_ge (by have := hd.cbGb; omega)) hacc)
      _ = encode (width n L) (g j).val := h1.hGenome j
  have hGen3 : GenomeFlat s3 (gbW n L u) g := by
    intro j
    have hx : gbW n L u + j.val < 2 ^ width n L := by have := h1.hGbW; omega
    have hP : ¬((qBaseW n L ≤ gbW n L u + j.val ∧
          gbW n L u + j.val < qBaseW n L + 9 * GQ u) ∨
        (cbW ≤ gbW n L u + j.val ∧ gbW n L u + j.val < cbW + 4)) := by
      rintro (hp | hp)
      · have := hQBaseG
        omega
      · have := hd.cbGb
        omega
    calc s3.mem (encode (width n L) (gbW n L u + j.val))
        = s2.mem (encode (width n L) (gbW n L u + j.val)) :=
          mem_eq_of_memVal_eq (hFrame3 _ hx hP)
      _ = encode (width n L) (g j).val := hGen2 j
  have hAcc3 : AccMem s3 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr) := by
    constructor
    · intro a
      have ha : a.val < 4 := a.isLt
      have hx : n * L + 4 + a.val < 2 ^ width n L := by have := hLa.hAccW; omega
      have hP : ¬((qBaseW n L ≤ n * L + 4 + a.val ∧
            n * L + 4 + a.val < qBaseW n L + 9 * GQ u) ∨
          (cbW ≤ n * L + 4 + a.val ∧ n * L + 4 + a.val < cbW + 4)) := by
        rintro (hp | hp)
        · unfold qBaseW at hp
          omega
        · unfold cbW at hp
          omega
      calc s3.mem (encode (width n L) (n * L + 4 + a.val))
          = s2.mem (encode (width n L) (n * L + 4 + a.val)) :=
            mem_eq_of_memVal_eq (hFrame3 _ hx hP)
        _ = encode (width n L) (letterSum rr a) := hAcc2.1 a
    · intro a
      have ha : a.val < 4 := a.isLt
      have hx : n * L + 8 + a.val < 2 ^ width n L := by have := hLa.hAccW; omega
      have hP : ¬((qBaseW n L ≤ n * L + 8 + a.val ∧
            n * L + 8 + a.val < qBaseW n L + 9 * GQ u) ∨
          (cbW ≤ n * L + 8 + a.val ∧ n * L + 8 + a.val < cbW + 4)) := by
        rintro (hp | hp)
        · unfold qBaseW at hp
          omega
        · unfold cbW at hp
          omega
      calc s3.mem (encode (width n L) (n * L + 8 + a.val))
          = s2.mem (encode (width n L) (n * L + 8 + a.val)) :=
            mem_eq_of_memVal_eq (hFrame3 _ hx hP)
        _ = encode (width n L) (letterSqSum rr a) := hAcc2.2 a
  have hL3' : regVal s3 rL = L := hL3.trans hL2r
  have hGenLt : gbW n L u + L < 2 ^ width n L := by have := hLa.hRbW; unfold gbW; omega
  obtain ⟨s4, K4, hPc, hK4, hGMem4, hCnt4, _hGen4, hAcc4, hFrame4⟩ :=
    preCodeW_runs (u := u) (_rb := rbW n L u) (gb := gbW n L u) (cb := cbW)
      (gBase := gBaseW n L u) (_qbase := qBaseW n L) (_bndBase := bndBaseW n L u)
      hLa (by omega) hnL hCbNL hCbGBase hGBaseGb hGenLt hAccG s3 hL3' hSB0_3 hSB1_3 hGb3
      hGen3 hAcc3
  -- (5) the full bundle at the end of the preprocessing
  have hQTab4 : AssemblyP1.Noisy5BLGuardRAM6.QTabMem s4 (qBaseW n L) n L u rr :=
    qTabMem_frame hFrame4 hQBaseG hCbQBase h1.hQw hQTab3
  have hN4 : regVal s4 0 = n := by
    have h := (regVal_zero_one_of_runs hPc).1
    exact h.trans (hN3.trans hN2)
  have hL4 : regVal s4 1 = L := by
    have h := (regVal_zero_one_of_runs hPc).2
    exact h.trans (hL3.trans hL2r)
  have hB2' : memVal s4 2 = 2 * 56 ^ (L - 1) := by
    have h24 : memVal s4 2 = memVal s3 2 :=
      hFrame4 2 (lt_pow_width (by norm_num)) (by omega) (by omega)
    have h23 : memVal s3 2 = memVal s2 2 :=
      hFrame3 2 (lt_pow_width (by norm_num)) (by
        rintro (hp | hp)
        · unfold qBaseW at hp
          omega
        · unfold cbW at hp
          omega)
    have h12 : memVal s2 2 = memVal s1 2 :=
      hFrame2 2 (lt_pow_width (by norm_num)) (by omega) (by omega) (by omega)
    rw [h24, h23, h12]
    exact hB2cell
  have hCompFrame : ∀ x, x < 2 ^ width n L → ¬(gBaseW n L u ≤ x ∧ x < gBaseW n L u + L) →
      ¬(cbW ≤ x ∧ x < cbW + 4) → ¬(n * L + 4 ≤ x ∧ x < n * L + 12) →
      ¬(qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) → memVal s4 x = memVal s1 x := by
    intro x hx hg hcb hacc htab
    have hP : ¬((qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) ∨
        (cbW ≤ x ∧ x < cbW + 4)) := by
      rintro (hp | hp)
      · exact htab hp
      · exact hcb hp
    have h34 : memVal s4 x = memVal s3 x := hFrame4 x hx hg hcb
    have h23 : memVal s3 x = memVal s2 x := hFrame3 x hx hP
    have h12 : memVal s2 x = memVal s1 x := hFrame2 x hx hg hcb hacc
    rw [h34, h23, h12]
  have hFull : GuardIn20W s4 L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr :=
    guardIn20W_frame_of hLa hnL h1 hd hCompFrame hGMem4 hCnt4 hAcc4 hQTab4 hN4 hL4
  -- (6) the `(S)`-chain input
  have hSup4 : SupIn s4 L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) g rr :=
    { hL := hL4
      h8r := by have := hLa.hrbSB; omega
      h8g := by have := hLa.hgbSB; omega
      hReads := hFull.hReads
      hGenome := hFull.hGenome
      hN := hFull.hMem0
      hU := hFull.hU
      hB2 := hB2'
      hRb := hFull.hMemRb
      hGb := hFull.hMemGb }
  -- (7) the preprocessing run
  rw [hK4] at hPc
  have hpre : Runs (preCode n L) st s4
      (32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217) := by
    have h0 := Runs.seq (Runs.seq hb2 hLet) (Runs.seq hTabRuns hPc)
    have hc : 1 + (1 + (6 * L + 11) + (16 * (n * L) + 136 * n + 105)) +
        (1 + ((16 * L + 136) * n + 96 * GQ u + 55) + (30 * L + 43)) =
        32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217 := by ring
    exact hc ▸ h0
  -- (8) the guard
  have hgateS : gateSmall L (u + 34) n = true := gateSmall_at_u34_of_gate hgate hL2
  have hUw : u + 34 < 2 ^ width n L := by
    have h34 : 34 ≤ AssemblyP1.Noisy5BLGuardCost.Pw n L :=
      le_trans (by norm_num) hF.h235
    have h1 : u + 34 ≤ AssemblyP1.Noisy5BLGuardCost.Pw n L +
        AssemblyP1.Noisy5BLGuardCost.Pw n L := Nat.add_le_add hF.huP h34
    exact lt_of_le_of_lt (le_trans h1 hLa.hPP) hLa.hPw2W
  have hCb1 : 1 < cbW := by unfold cbW; norm_num
  have hG6 : 6 ≤ gBaseW n L u := by unfold gBaseW; omega
  obtain ⟨t, Kg, hguard, hKg, hout⟩ :=
    e43_after_pre_runs hLa hF.hn0 (by omega) hL2 hu3 hu6 hgate hgateS rfl (preCode n L)
      st s4 (32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217) hpre hFull hSup4 hCb1 hG6 hUw
  refine ⟨t, 1 + (32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217) + Kg, hguard, ?_, hout⟩
  -- (9) the constant
  have hu : u ≤ n := hF.huN
  have hGQ : GQ u ≤ 6 * n + 25 := by unfold GQ; omega
  have hGQ96 : 96 * GQ u ≤ 576 * n + 2400 := by
    have := Nat.mul_le_mul_left 96 hGQ
    omega
  have hn0 : 0 < n := hF.hn0
  have hL0 : 0 < L := by omega
  have hnL1 : 1 ≤ n * L := Nat.mul_pos hn0 hL0
  have hLx : L ≤ n * L := by
    calc L = 1 * L := (one_mul L).symm
      _ ≤ n * L := Nat.mul_le_mul_right L hn0
  have hnx : n ≤ n * L := by
    calc n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * L := Nat.mul_le_mul_left n (by omega)
  have hKpre : 32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217 ≤ 3533 * (n * L + 1) :=
    pre_cost_bound hn0 hL0 hF.huN
  have hKg' : Kg ≤ 800008 * (n * L + 1) := hKg
  have hfin : 1 + (32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217) + Kg
      ≤ 803542 * (n * L + 1) := by
    have hstep : 1 + (32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217) + Kg
        ≤ 1 + 3533 * (n * L + 1) + 800008 * (n * L + 1) :=
      Nat.add_le_add (Nat.add_le_add_left hKpre 1) hKg'
    have hx1 : 1 ≤ n * L + 1 := by omega
    have hcalc : 1 + 3533 * (n * L + 1) + 800008 * (n * L + 1)
        ≤ 803542 * (n * L + 1) := by
      calc 1 + 3533 * (n * L + 1) + 800008 * (n * L + 1)
          = 1 + 803541 * (n * L + 1) := by ring
        _ ≤ (n * L + 1) + 803541 * (n * L + 1) := Nat.add_le_add_right hx1 _
        _ = 803542 * (n * L + 1) := by ring
    exact le_trans hstep hcalc
  exact hfin

end AssemblyP1.Noisy5BLGuardRAM45
