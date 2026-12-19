import AssemblyP1.Noisy5BLGuardRAM29

/-!
# The E43 runtime theorem: the whole guard in one `Runs` with an explicit
`O(nL)` cost (#506 milestone 3, exactly `epsilon = 1/20`, E43)

The q37 packet: combine the two assembled branches into one program with an
explicit constant.

* `e43Code` is `testL17; if L < 18 then smallCode else bigCode`.
* `e43_runs`: from `GuardIn20`, `GuardIn`, `SupIn` and the strong gate at
  `u`, one run of `e43Code` costs at most `800008 * (n L + 1)` steps and
  leaves exactly `psiOK` in `outOK`.

The constant is explicit: the test costs `5`, the dispatch `1`, the sequence
`1`, and the branches cost `200600 * (nL + 1)` (`smallCode_runs`, q36) and
`800000 * (nL + 1)` (`bigCode_runs`, q34), so `7 + 800000 (nL + 1) <=
800008 (nL + 1)`.

What this is and is not: it is the exact E43 statement for the assembled
guard, with a single explicit `C`, over the `GuardIn20` bundle.  It is not
yet joined to the width-dependent inhabited bundle of
`AssemblyP1/Noisy5BLGuardRAM30.lean` (the port of this chain to `SBw` is
not done), so E43 stays OPEN as a milestone item.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM31

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn)
open AssemblyP1.Noisy5BLGuardRAM19 (GuardIn outOK)
open AssemblyP1.Noisy5BLGuardRAM20 (GuardIn20 GuardIn.of_mem_eq)
open AssemblyP1.Noisy5BLGuardRAM22 (testL17 testL17_runs testL17_val rLt
  GuardIn20.of_mem_eq SupIn.of_mem_eq)
open AssemblyP1.Noisy5BLGuardRAM24 (lGuard_runsW)
open AssemblyP1.Noisy5BLGuardRAM26 (bigCode bigCode_runs)
open AssemblyP1.Noisy5BLGuardRAM29 (smallCode smallCode_runs)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ)
open AssemblyP1.Noisy5BLGuardRAM2 (regVal_execBlock_of_preserves mem_execBlock_of_all)
open AssemblyP1.Noisy5BLGuardRAM6 (memSafeCode memSafeCode_block Runs.mem_eq)
open AssemblyP1.Noisy5BLGuardRAM7 (rL)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardQ7 (gateSmall)
open AssemblyP1.Noisy5BLGuardExact (psiOK)
open AssemblyP1.ResearchQuestions (DNARead)

/-- The `L`-conditional whole guard: the `L < 18` test, then the assembled
small-`L` branch or the assembled large-`L` branch. -/
def e43Code : Code := .seq (block testL17) (.branch rLt smallCode bigCode)

/-- **E43, exactly.**  From `GuardIn20` (hence `GuardIn`), the separate
`SupIn` hypothesis, the strong gate at `u` and the small gate at `u + 34`,
one run of the whole guard costs at most `800008 * (nL + 1)` steps and
leaves exactly `psiOK` in `outOK`. -/
theorem e43_runs {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs e43Code st t K ∧ K ≤ 800008 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0) := by
  have hrun0 := testL17_runs st
  have hmem0 : (execBlock testL17 st).mem = st.mem :=
    mem_execBlock_of_all testL17 st (by decide)
  have hN0 : regVal (execBlock testL17 st) 0 = n :=
    (regVal_execBlock_of_preserves testL17 st 0 (by decide)).trans hbin.hN
  have hL0r : regVal (execBlock testL17 st) 1 = L :=
    (regVal_execBlock_of_preserves testL17 st 1 (by decide)).trans hbin.hL
  have hbin0 : GuardIn20 (execBlock testL17 st) L n u B2 rb gb cb gBase qbase bndBase g rr :=
    GuardIn20.of_mem_eq hbin hmem0 hN0 hL0r
  have hin0 : GuardIn (execBlock testL17 st) L n u B2 rb gb cb gBase qbase g rr :=
    GuardIn.of_mem_eq hin hmem0 hN0 hL0r
  have hsup0 : SupIn (execBlock testL17 st) L n u B2 rb gb g rr :=
    SupIn.of_mem_eq hsup hmem0
      (regVal_execBlock_of_preserves testL17 st 1 (by decide))
  have hval := testL17_val st
  have hLb : regVal st 1 = L := hbin.hL
  by_cases h17 : L ≤ 17
  · have hone : regVal (execBlock testL17 st) rLt = 1 := by
      rw [hval, ite_eq_left (by rw [hbin.hL]; omega)]
    obtain ⟨t, K, hrun1, hK1, hout1⟩ :=
      smallCode_runs hn hL0 hL2 hu3 hu6 h17 hgate hgateS (execBlock testL17 st) g rr
        hB2def hin0 hbin0 hsup0 hCb1 hG6 hUw
    have hone' : ((execBlock testL17 st).get rLt).val = 1 := hone
    refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.yes (by rw [hone']; norm_num) hrun1),
      ?_, hout1⟩
    omega
  · have h18 : 18 ≤ L := by omega
    have hzero : regVal (execBlock testL17 st) rLt = 0 := by
      rw [hval, ite_eq_right (by omega)]
    obtain ⟨t, K, hrun1, hK1, hout1⟩ :=
      bigCode_runs hn hL0 hL2 hu3 hu6 hgate (execBlock testL17 st) g rr
        hB2def hin0 hbin0 hsup0 hCb1 hUw h18
    refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.no hzero hrun1), ?_, hout1⟩
    omega

end AssemblyP1.Noisy5BLGuardRAM31
