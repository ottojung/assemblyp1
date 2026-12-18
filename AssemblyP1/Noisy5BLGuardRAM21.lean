import AssemblyP1.Noisy5BLGuardRAM20

/-!
# Operational word-RAM refinement of the whole guard assembly, part 3
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

The final assembly of the q30 packet: `bndGuardCode` builds the `(BND)`
table (framed), reloads the low registers, tests the `(BND)` bit and on
success runs the q29 fragment `guardMidCode`; `bndGuard_runs` bounds its cost
by `7000 * (nL + 1)` and its output bit by the conjunction of the six stage
bits.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM21

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM6 (memSafeCode_block)
open AssemblyP1.Noisy5BLGuardRAM19 (SB SB_add_lt_width ldList ldList_length cellN outOK
  GuardIn guardMidCode guardMid_runs fail_val)
open AssemblyP1.Noisy5BLGuardRAM20 (bndSetup20 bndSetup20_length bndStage_runs_frame BndRegs
  bndSetup20_spec frame_low frame_high memVal_frame mem_frame GuardIn.of_frame
  GuardIn.of_mem_eq guardLd guardLd_spec guardLd_length bndEqTest bndEqTest_length
  bndEqTest_runs bndEqTest_val GuardIn20)
open AssemblyP1.Noisy5BLGuardRAM10 (bndStage wOK bndStage_cost_le)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM (ReadsFlat)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val regVal_execBlock_of_preserves mem_execBlock_of_all
  preserves_of_all)
open AssemblyP1.Noisy5BLGuardPsi (gate gate_eq_true_iff ceilLog2)
open AssemblyP1.Noisy5BLGuardExact (qConjOK vConjOK umConjOK primOK bndConjOK)
open AssemblyP1.ResearchQuestions (DNARead)

/-! ## 1. The conjunction bits -/

/-- The bit computed by the q29 fragment: gate, `(Q)`, `(V)`, `(UM)` and
primitivity. -/
def midOK (L n u : ℕ) (hn : 0 < n) (hL0 : 0 < L) (g : DNARead L)
    (rr : Fin n → DNARead L) : Bool :=
  gate L u n && qConjOK hn u rr && vConjOK hn (u + 2) g rr && umConjOK hn hL0 u g rr &&
    primOK g

/-- The bit computed by `bndGuardCode`: `midOK` and `(BND)`. -/
def allOK (L n u : ℕ) (hn : 0 < n) (hL0 : 0 < L) (g : DNARead L)
    (rr : Fin n → DNARead L) : Bool :=
  midOK L n u hn hL0 g rr && bndConjOK hn hL0 u g rr

theorem midOK_eq (L n u : ℕ) (hn : 0 < n) (hL0 : 0 < L) (g : DNARead L)
    (rr : Fin n → DNARead L) :
    midOK L n u hn hL0 g rr = (gate L u n && qConjOK hn u rr && vConjOK hn (u + 2) g rr &&
      umConjOK hn hL0 u g rr && primOK g) := rfl

theorem allOK_eq (L n u : ℕ) (hn : 0 < n) (hL0 : 0 < L) (g : DNARead L)
    (rr : Fin n → DNARead L) :
    allOK L n u hn hL0 g rr = (gate L u n && qConjOK hn u rr && vConjOK hn (u + 2) g rr &&
      umConjOK hn hL0 u g rr && primOK g && bndConjOK hn hL0 u g rr) := rfl

/-! ## 2. The assembled guard with `(BND)` -/

/-- The tail of the guard: test the `(BND)` bit and on success run the q29
fragment. -/
def tailCode : Code :=
  .seq (block bndEqTest)
    (.branch 7 AssemblyP1.Noisy5BLGuardRAM19.guardMidCode (block [.imm outOK 0]))

/-- The guard with the `(BND)` table build in front. -/
def bndGuardCode : Code :=
  .seq (block bndSetup20)
    (.seq bndStage (.seq (block (ldList guardLd)) tailCode))

/-- The cost arithmetic of the `(BND)` chain. -/
theorem cost_arith (K1 K2 nL : ℕ) (h1 : K1 ≤ 2944 * nL + 25) (h2 : K2 ≤ 4006 * (nL + 1)) :
    1 + 63 + (1 + K1 + (1 + 9 + K2)) ≤ 7000 * (nL + 1) := by omega

/-- The cost arithmetic of the tail. -/
theorem tail_cost (K4 nL : ℕ) (h2 : 2 ≤ nL) (h : K4 ≤ 4000 * (nL + 1)) :
    1 + 5 + (1 + K4) ≤ 4006 * (nL + 1) := by omega

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
/-- **The tail.**  With the `(BND)` bit already in `wOK` (as `hbnd`), the tail
costs at most `4006 * (nL + 1)` and outputs `midOK && hbnd`. -/
theorem tail_runs {L n u B2 rb gb cb gBase qbase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 6 ≤ u)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbnd : Bool) (_hbndOK : bndConjOK hn hL0 u g rr = hbnd)
    (hiff : regVal st wOK = 1 ↔ hbnd = true) :
    ∃ t K, Runs tailCode st t K ∧ K ≤ 4006 * (n * L + 1) ∧
      regVal t outOK = (if midOK L n u hn hL0 g rr && hbnd then 1 else 0) := by
  have hR3 := bndEqTest_runs st
  have hval3 : regVal (execBlock bndEqTest st) 7 =
      (if regVal st wOK = 1 then 1 else 0) := bndEqTest_val st
  have hmem3 : (execBlock bndEqTest st).mem = st.mem :=
    AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hR3 (memSafeCode_block (by decide))
  have hN3 : regVal (execBlock bndEqTest st) 0 = n := by
    have h : ((execBlock bndEqTest st).get 0).val = n := by
      rw [run_frame hR3 (preserves_block 0 bndEqTest (by decide))]
      exact hin.hN
    exact h
  have hL3 : regVal (execBlock bndEqTest st) 1 = L := by
    have h : ((execBlock bndEqTest st).get 1).val = L := by
      rw [run_frame hR3 (preserves_block 1 bndEqTest (by decide))]
      exact hin.hL
    exact h
  have hgin : GuardIn (execBlock bndEqTest st) L n u B2 rb gb cb gBase qbase g rr :=
    GuardIn.of_mem_eq hin hmem3 hN3 hL3
  by_cases hb : hbnd = true
  · have hw1 : regVal st wOK = 1 := hiff.mpr hb
    have hne : ((execBlock bndEqTest st).get 7).val ≠ 0 := by
      rw [show ((execBlock bndEqTest st).get 7).val = regVal (execBlock bndEqTest st) 7 from rfl,
        hval3, hw1]
      norm_num
    obtain ⟨t4, K4, hR4, hK4, hout4⟩ :=
      guardMid_runs (L := L) (n := n) (u := u) (B2 := B2) (rb := rb) (gb := gb) (cb := cb)
        (gBase := gBase) (qbase := qbase) (hn := hn) (hL0 := hL0) (hL2 := hL2) (hu := hu)
        (st := execBlock bndEqTest st) (g := g) (rr := rr) (hin := hgin)
    have hout4' : regVal t4 outOK = (if midOK L n u hn hL0 g rr then 1 else 0) := hout4
    refine ⟨t4, _, Runs.seq hR3 (Runs.yes hne hR4), ?_, ?_⟩
    · exact tail_cost K4 (n * L) (by have := hn; have := hL2; nlinarith) hK4
    · rw [hout4', hb, Bool.and_true]
  · have hbf : hbnd = false := by
      cases h : hbnd
      · rfl
      · exact absurd h hb
    have hw1 : regVal st wOK ≠ 1 := by
      intro h
      exact hb (hiff.mp h)
    have hval0 : ((execBlock bndEqTest st).get 7).val = 0 := by
      rw [show ((execBlock bndEqTest st).get 7).val = regVal (execBlock bndEqTest st) 7 from rfl,
        hval3, ite_eq_right hw1]
    have hleaf : Runs (block [.imm outOK 0]) (execBlock bndEqTest st)
        (execBlock [Instr.imm outOK 0] (execBlock bndEqTest st)) 3 := by
      have h := block_runs [.imm outOK 0] (execBlock bndEqTest st)
      simpa using h
    refine ⟨_, _, Runs.seq hR3 (Runs.no hval0 hleaf), ?_, ?_⟩
    · exact tail_cost 3 (n * L) (by have := hn; have := hL2; nlinarith) (by omega)
    · rw [fail_val]
      have hcond : (midOK L n u hn hL0 g rr && hbnd) = false := by rw [hbf, Bool.and_false]
      rw [hcond]
      rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
/-- **The guard with `(BND)`.**  From the prepared inputs, one run of
`bndGuardCode` costs at most `7000 * (nL + 1)` steps and leaves `allOK`
in `outOK`. -/
theorem bndGuard_runs {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 6 ≤ u) (hgate : gate L u n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) :
    ∃ t K, Runs bndGuardCode st t K ∧ K ≤ 7000 * (n * L + 1) ∧
      regVal t outOK = (if allOK L n u hn hL0 g rr then 1 else 0) := by
  obtain ⟨hreg, hmem⟩ := bndSetup20_spec st g rr hbin
  have hR0 : Runs (block bndSetup20) st (execBlock bndSetup20 st) 63 := by
    have h := block_runs bndSetup20 st
    rwa [show 2 * bndSetup20.length + 1 = 63 by rw [bndSetup20_length]] at h
  obtain ⟨t1, K1, hR1, hK1, hiff, hfr⟩ :=
    bndStage_runs_frame hgate hL2 (by omega) hn hL0 g rr (execBlock bndSetup20 st)
      hreg.hN hreg.hLr hreg.hOne hreg.hZero hreg.hC0 hreg.hL59 hreg.hBase hreg.hRb
      hreg.hGb hreg.hAi hreg.hBi hreg.hTwo hreg.hS0 hreg.hOut0 hreg.hRem0
      hbin.hRbW hbin.hGbW hbin.hBndW hbin.hBndDisjR hbin.hDisjG hbin.hReads hbin.hGenome
  have hLn : L ≤ n := by
    have h := (gate_eq_true_iff L u n).mp hgate
    have h1 : L ≤ 10 ^ 7 * L := Nat.le_mul_of_pos_left L (by norm_num)
    have hpos : 0 < u + ceilLog2 L + 3 := by positivity
    have h2 : 10 ^ 7 * L ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) :=
      Nat.le_mul_of_pos_right (10 ^ 7 * L) hpos
    exact le_trans h1 (le_trans h2 h)
  have hK1le : K1 ≤ 2944 * n * L + 25 := by
    rw [hK1]
    exact bndStage_cost_le hL2 hLn
  have hbase0 : memVal (execBlock bndSetup20 st) cellN = memVal st cellN := by
    unfold memVal; rw [hmem]
  have hbaseL : memVal (execBlock bndSetup20 st) (SB + 16) = memVal st (SB + 16) := by
    unfold memVal; rw [hmem]
  have hmem0 : memVal t1 cellN = n :=
    (memVal_frame (a := cellN) hfr (lt_pow_width (by norm_num))
      (Or.inl (by have h := hbin.hLow; simp only [cellN]; omega))).trans (hbase0.trans hbin.hMem0)
  have hmemL : memVal t1 (SB + 16) = L :=
    (memVal_frame (a := SB + 16) hfr (SB_add_lt_width n L 16 (by norm_num))
      (Or.inr (by have := hbin.hSB; omega))).trans (hbaseL.trans hbin.hMemL)
  have hR2' : Runs (block (ldList guardLd)) t1 (execBlock (ldList guardLd) t1) 9 := by
    have h := block_runs (ldList guardLd) t1
    rw [show 2 * (ldList guardLd).length + 1 = 9 by rw [ldList_length, guardLd_length]] at h
    exact h
  obtain ⟨hN2, hL2', _hmem2⟩ := guardLd_spec t1 hmem0 hmemL
  have hwOK2 : regVal (execBlock (ldList guardLd) t1) wOK = regVal t1 wOK := by
    show ((execBlock (ldList guardLd) t1).get wOK).val = (t1.get wOK).val
    rw [run_frame hR2' (preserves_block wOK (ldList guardLd) (by decide))]
  have hgin : GuardIn (execBlock (ldList guardLd) t1) L n u B2 rb gb cb gBase qbase g rr :=
    GuardIn.of_frame hin hfr hbin.hLow hbin.hSB hbin.hBndDisjR hbin.hDisjG hbin.hRbW
      hbin.hGbW hin.hGw hbin.hCbOut hbin.hAcc4Out hbin.hAcc8Out hbin.hAccW hbin.hQOut
      hin.hQw hbin.hGBaseOut hN2 hL2'
  obtain ⟨t2, K2, hR2, hK2, hout2⟩ :=
    tail_runs hn hL0 hL2 hu (execBlock (ldList guardLd) t1) g rr hgin
      (bndConjOK hn hL0 u g rr) rfl (by rw [hwOK2]; exact hiff)
  refine ⟨t2, _, Runs.seq hR0 (Runs.seq hR1 (Runs.seq hR2' hR2)), ?_, ?_⟩
  · exact cost_arith K1 K2 (n * L) (by rwa [show 2944 * (n * L) = 2944 * n * L by ring]) hK2
  · rw [hout2]
    rfl

end AssemblyP1.Noisy5BLGuardRAM21
