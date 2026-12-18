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
open AssemblyP1.Noisy5BLGuardRAM19 (cellN outOK GuardIn guardMidCode guardMid_runs)
open AssemblyP1.Noisy5BLGuardRAM20 (SB bndSetup20 bndStage_runs_frame BndRegs bndSetup20_spec
  bndStage_cost_le frame_low frame_high memVal_frame mem_frame GuardIn.of_frame guardLd
  guardLd_spec bndEqTest bndEqTest_length bndEqTest_runs bndEqTest_val)
open AssemblyP1.Noisy5BLGuardRAM10 (bndStage wOK)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM (ReadsFlat)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val regVal_execBlock_of_preserves mem_execBlock_of_all
  preserves_of_all)
open AssemblyP1.Noisy5BLGuardPsi (gate gate_eq_true_iff ceilLog2)
open AssemblyP1.Noisy5BLGuardExact (qConjOK vConjOK umConjOK primOK bndConjOK)
open AssemblyP1.ResearchQuestions (DNARead)

/-! ## 9. The assembled guard with `(BND)` -/

/-- The guard with the `(BND)` table build in front: build the table (framed),
reload the low registers, test the `(BND)` bit, and on success run the q29
fragment. -/
def bndGuardCode : Code :=
  .seq (block bndSetup20)
    (.seq bndStage
      (.seq (block (ldList guardLd))
        (.seq (block bndEqTest)
          (.branch 7 AssemblyP1.Noisy5BLGuardRAM19.guardMidCode (block [.imm outOK 0])))))

/-- The cost arithmetic of the `(BND)` chain. -/
theorem cost_arith (K1 K4 nL : ℕ) (h1 : K1 ≤ 2944 * nL + 25) (h2 : K4 ≤ 4000 * (nL + 1)) :
    63 + K1 + (9 + (5 + (1 + K4))) ≤ 7000 * (nL + 1) := by omega

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
/-- **The guard with `(BND)`.**  From the prepared inputs, one run of
`bndGuardCode` costs at most `7000 * (nL + 1)` steps and leaves the
conjunction bit of the gate, `(Q)`, `(V)`, `(UM)`, primitivity and `(BND)`
stages in `outOK`. -/
theorem bndGuard_runs {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 6 ≤ u) (hgate : gate L u n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) :
    ∃ t K, Runs bndGuardCode st t K ∧ K ≤ 7000 * (n * L + 1) ∧
      regVal t outOK = (if (gate L u n && qConjOK hn u rr && vConjOK hn (u + 2) g rr &&
        umConjOK hn hL0 u g rr && primOK g && bndConjOK hn hL0 u g rr) then 1 else 0) := by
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
    have h2 : 10 ^ 7 * L ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) := by
      calc 10 ^ 7 * L = 10 ^ 7 * L * 1 := by ring
        _ ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hK1le : K1 ≤ 2944 * n * L + 25 := by
    rw [hK1]
    exact bndStage_cost_le hL2 hLn
  -- the reload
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
  have hR2 : Runs (block (ldList guardLd)) t1 (execBlock (ldList guardLd) t1) 9 := by
    have h := block_runs (ldList guardLd) t1
    rw [show 2 * (ldList guardLd).length + 1 = 9 by rw [ldList_length, guardLd_length]] at h
    exact h
  obtain ⟨hN2, hL2', _hmem2⟩ := guardLd_spec t1 hmem0 hmemL
  have hgin : GuardIn (execBlock (ldList guardLd) t1) L n u B2 rb gb cb gBase qbase g rr :=
    GuardIn.of_frame hin hfr hbin.hLow hbin.hSB hbin.hBndDisjR hbin.hDisjG hbin.hRbW
      hbin.hGbW hin.hGw hbin.hCbOut hbin.hAcc4Out hbin.hAcc8Out hbin.hAccW hbin.hQOut
      hin.hQw hbin.hGBaseOut hN2 hL2'
  have hwOK2 : regVal (execBlock (ldList guardLd) t1) wOK = regVal t1 wOK := by
    show ((execBlock (ldList guardLd) t1).get wOK).val = (t1.get wOK).val
    rw [run_frame hR2 (preserves_block wOK (ldList guardLd) (by decide))]
  -- the equality test
  have hR3 := bndEqTest_runs (execBlock (ldList guardLd) t1)
  have hval3 : regVal (execBlock bndEqTest (execBlock (ldList guardLd) t1)) 7 =
      (if regVal t1 wOK = 1 then 1 else 0) := by
    rw [bndEqTest_val, hwOK2]
  -- branch
  cases hb : bndConjOK hn hL0 u g rr with
  | true =>
    have hw1 : regVal t1 wOK = 1 := hiff.mpr (by rw [hb])
    have hne : ((execBlock bndEqTest (execBlock (ldList guardLd) t1)).get 7).val ≠ 0 := by
      rw [show ((execBlock bndEqTest (execBlock (ldList guardLd) t1)).get 7).val =
        regVal (execBlock bndEqTest (execBlock (ldList guardLd) t1)) 7 from rfl, hval3, hw1]
      norm_num
    obtain ⟨t4, K4, hR4, hK4, hout4⟩ :=
      guardMid_runs hn hL0 hL2 hu (execBlock bndEqTest (execBlock (ldList guardLd) t1))
        g rr B2 rb gb cb gBase qbase hgin
    refine ⟨t4, _, Runs.seq hR0 (Runs.seq hR1 (Runs.seq hR2 (Runs.seq hR3 (Runs.yes hne hR4)))), ?_, ?_⟩
    · exact cost_arith K1 K4 (n * L) (by rwa [show 2944 * (n * L) = 2944 * n * L by ring]) hK4
    rw [hout4, hb, Bool.and_true]
  | false =>
    have hw1 : regVal t1 wOK ≠ 1 := by
      intro h
      have h' := hiff.mp h
      rw [hb] at h'
      exact Bool.noConfusion h'
    have hval0 : ((execBlock bndEqTest (execBlock (ldList guardLd) t1)).get 7).val = 0 := by
      rw [show ((execBlock bndEqTest (execBlock (ldList guardLd) t1)).get 7).val =
        regVal (execBlock bndEqTest (execBlock (ldList guardLd) t1)) 7 from rfl, hval3]
      rw [ite_eq_right hw1]
    have hleaf : Runs (block [.imm outOK 0]) (execBlock bndEqTest (execBlock (ldList guardLd) t1))
        (execBlock [Instr.imm outOK 0] (execBlock bndEqTest (execBlock (ldList guardLd) t1))) 3 := by
      have h := block_runs [.imm outOK 0] (execBlock bndEqTest (execBlock (ldList guardLd) t1))
      simpa using h
    have hcond : (gate L u n && qConjOK hn u rr && vConjOK hn (u + 2) g rr &&
        umConjOK hn hL0 u g rr && primOK g && bndConjOK hn hL0 u g rr) = false := by
      rw [hb, Bool.and_false]
    refine ⟨_, _, Runs.seq hR0 (Runs.seq hR1 (Runs.seq hR2 (Runs.seq hR3 (Runs.no hval0 hleaf)))), ?_, ?_⟩
    · exact cost_arith K1 3 (n * L) (by rwa [show 2944 * (n * L) = 2944 * n * L by ring])
        (by omega)
    · rw [fail_val, hcond]
      rfl


end AssemblyP1.Noisy5BLGuardRAM21
