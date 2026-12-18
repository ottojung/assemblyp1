import AssemblyP1.Noisy5BLGuardRAM25

/-!
# Operational word-RAM refinement of the whole guard assembly, part 7
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

The q34 packet, first step of packet item (2): on the large-`L` branch the
`L`-conditional guard already computes `allOK`, so `psiOK` there is
`allOK && uOK`.  This module runs the `(U')` stage before the
`L`-conditional guard and branches on its decision bit:

* `uSetup` loads the `(U')` register inputs `one`, `sumBase`, `sqBase` from
  the fixed scratch cells `SB + 7`, `SB + 3`, `SB + 4`;
* `uCode` then computes the `(U')` bit (cost `111`) and leaves the memory
  unchanged;
* `uCode_preserves_zero_one` shows that `uCode` keeps the registers `0`
  and `1` (the read count and the read length), so the `GuardIn20`,
  `GuardIn` and `SupIn` bundles transfer across it;
* `bigCode` branches on the `(U')` bit and runs the `L`-conditional guard
  only when it succeeds;
* `bigCode_runs`: for `18 <= L`, one run of `bigCode` costs at most
  `800000 * (nL + 1)` steps and leaves exactly `psiOK` in `outOK`
  (`psiOK_big_iff`).

The small-`L` branch (`L <= 17`, where the common gate/primitivity/`(V)`
bits still have to be assembled) is not covered: this is one branch of
packet item (2), not the whole assembly.  E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM26

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (rN rL rOne rSumBase rSqBase rOK uCode uCode_runs
  uWordFits_of_gate uStatFits_of_gate UWordFits UStatFits uOK_value uLoop_preserves
  uBody_preserves CntMem AccMem regVal_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val mem_execBlock_of_all preserves_of_all)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM11 (if_eq_if)
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn memVal memVal_def lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM19 (SB SB_add_lt_width ldList ldList_length ldList_spec
  ldList_preserves rLdTmp outOK failCode fail_runs fail_val GuardIn)
open AssemblyP1.Noisy5BLGuardRAM20 (GuardIn20 GuardIn.of_mem_eq)
open AssemblyP1.Noisy5BLGuardRAM21 (allOK)
open AssemblyP1.Noisy5BLGuardRAM22 (lGuardCode GuardIn20.of_mem_eq SupIn.of_mem_eq)
open AssemblyP1.Noisy5BLGuardRAM23 (gateSmall_of_gate)
open AssemblyP1.Noisy5BLGuardRAM24 (lGuard_runsW psiOK_big_iff)
open AssemblyP1.Noisy5BLGuardPsi (gate gate_eq_true_iff ceilLog2)
open AssemblyP1.Noisy5BLGuardQ7 (gateSmall gateSmall_eq_true_iff)
open AssemblyP1.Noisy5BLGuardExact (psiOK uOK letterSum letterSqSum)
open AssemblyP1.ResearchQuestions (DNARead)

/-! ## 1. The `(U')` setup -/

/-- The `(U')` register loads: constant one, letter-sum base and
letter-square-sum base, from the fixed scratch cells. -/
def uSetup : List (Reg × ℕ) := [(rOne, SB + 7), (rSumBase, SB + 3), (rSqBase, SB + 4)]

theorem uSetup_length : uSetup.length = 3 := rfl

/-- The values loaded by `uSetup`. -/
def uVals (n L : ℕ) : Reg → ℕ
  | 10 => 1
  | 15 => n * L + 4
  | 16 => n * L + 8
  | _ => 0

theorem uVals_one (n L : ℕ) : uVals n L rOne = 1 := rfl
theorem uVals_sum (n L : ℕ) : uVals n L rSumBase = n * L + 4 := rfl
theorem uVals_sq (n L : ℕ) : uVals n L rSqBase = n * L + 8 := rfl

/-- The setup block reads its three cells and changes no memory. -/
theorem uSetup_spec {L n u B2 rb gb cb gBase qbase : ℕ} {g : DNARead L}
    {rr : Fin n → DNARead L} (st : State (width n L))
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) :
    regVal (execBlock (ldList uSetup) st) rOne = 1 ∧
      regVal (execBlock (ldList uSetup) st) rSumBase = n * L + 4 ∧
      regVal (execBlock (ldList uSetup) st) rSqBase = n * L + 8 ∧
      (execBlock (ldList uSetup) st).mem = st.mem := by
  have h := ldList_spec st uSetup (uVals n L) (by decide) (by decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [uSetup, List.mem_cons, List.mem_nil_iff, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
      · exact SB_add_lt_width n L 7 (by norm_num)
      · exact SB_add_lt_width n L 3 (by norm_num)
      · exact SB_add_lt_width n L 4 (by norm_num)
      · exact absurd h (by simp))
    (by
      intro r a hr
      simp only [uSetup, List.mem_cons, List.mem_nil_iff, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
      · show memVal st (SB + 7) = uVals n L rOne
        rw [uVals_one]
        exact hin.hOne
      · show memVal st (SB + 3) = uVals n L rSumBase
        rw [uVals_sum]
        exact hin.hNL4
      · show memVal st (SB + 4) = uVals n L rSqBase
        rw [uVals_sq]
        exact hin.hNL8
      · exact absurd h (by simp))
  refine ⟨?_, ?_, ?_, h.2⟩
  · have := h.1 rOne (SB + 7) (by simp [uSetup])
    rwa [uVals_one] at this
  · have := h.1 rSumBase (SB + 3) (by simp [uSetup])
    rwa [uVals_sum] at this
  · have := h.1 rSqBase (SB + 4) (by simp [uSetup])
    rwa [uVals_sq] at this

/-! ## 2. `(U')` preserves the read count and length registers -/

/-- The `(U')` program preserves the registers `0` and `1` (read count and
read length). -/
theorem uCode_preserves_zero_one : preserves rN uCode ∧ preserves rL uCode := by
  constructor
  · unfold uCode
    refine ⟨preserves_block _ _ (by decide), ?_, preserves_block _ _ (by decide)⟩
    exact uLoop_preserves (r := rN) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · unfold uCode
    refine ⟨preserves_block _ _ (by decide), ?_, preserves_block _ _ (by decide)⟩
    exact uLoop_preserves (r := rL) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)

/-! ## 3. The weak gate at the bumped exponent -/

/-- The strong gate at `u` implies the weak gate at `u + 34` (the exponent
of the `(S)` branch). -/
theorem gateSmall_at_u34_of_gate {L u n : ℕ} (h : gate L u n = true) (hL2 : 2 ≤ L) :
    gateSmall L (u + 34) n = true := by
  rw [gateSmall_eq_true_iff, gate_eq_true_iff] at *
  have hc : 1 ≤ ceilLog2 L := Nat.clog_pos (by norm_num) (by omega)
  have h1 : u + 34 + ceilLog2 L + 1 ≤ 10 * (u + ceilLog2 L + 3) := by omega
  calc 10 ^ 6 * L * (u + 34 + ceilLog2 L + 1)
      ≤ 10 ^ 6 * L * (10 * (u + ceilLog2 L + 3)) := Nat.mul_le_mul_left _ h1
    _ = 10 ^ 7 * L * (u + ceilLog2 L + 3) := by ring
    _ ≤ n := h

/-! ## 4. The large-`L` assembly -/

/-- The assembled large-`L` fragment: `(U')` setup, `(U')` decision, and on
success the `L`-conditional guard; on failure the output is cleared. -/
def bigCode : Code := .seq (block (ldList uSetup)) (.seq uCode (.branch rOK lGuardCode failCode))

set_option maxHeartbeats 1200000 in
/-- **The large-`L` branch of the whole guard.**  From `GuardIn20` (hence
`GuardIn` and `SupIn`) and the strong gate at `u`, one run of `bigCode`
costs at most `800000 * (nL + 1)` steps and leaves exactly `psiOK` in
`outOK` for `18 <= L`. -/
theorem bigCode_runs {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (hgate : gate L u n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) (h18 : 18 ≤ L) :
    ∃ t K, Runs bigCode st t K ∧ K ≤ 800000 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0) := by
  have hrun0 : Runs (block (ldList uSetup)) st (execBlock (ldList uSetup) st) 13 := by
    have h := block_runs (ldList uSetup) st
    rw [show 2 * (ldList uSetup).length + 1 = 13 by rw [ldList_length, uSetup_length]] at h
    exact h
  obtain ⟨hOne, hSumB, hSqB, hmem0⟩ := uSetup_spec st hin
  have hN0 : regVal (execBlock (ldList uSetup) st) rN = n :=
    (regVal_of_preserves hrun0
      (ldList_preserves uSetup (r := rN) (by decide) (by decide))).trans hin.hN
  have hL0r : regVal (execBlock (ldList uSetup) st) rL = L :=
    (regVal_of_preserves hrun0
      (ldList_preserves uSetup (r := rL) (by decide) (by decide))).trans hin.hL
  have hAcc0 : AccMem (execBlock (ldList uSetup) st) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨hA1, hA2⟩ := hin.hAcc
    constructor
    · intro a; rw [hmem0]; exact hA1 a
    · intro a; rw [hmem0]; exact hA2 a
  have wf := uWordFits_of_gate hgate hL2 hu3
  have sf := uStatFits_of_gate hgate hL2 hu3 rr
  obtain ⟨t1, hrunU, hOK1, hmem1⟩ :=
    uCode_runs (execBlock (ldList uSetup) st) rr (n * L + 4) (n * L + 8)
      hN0 hL0r hOne hSumB hSqB hAcc0
      (by have := wf.hlayout; omega) (by have := wf.hlayout; omega)
      wf.h4w wf.hw1 wf.hw2 sf.hsfit sf.hqfit sf.hsqmul sf.hS1 sf.hS2
      sf.hfit1 wf.h180 sf.hfit2 sf.hfit3 sf.hfit4 sf.hfit5 wf.h37 sf.hfit6 sf.hfit7
  have hOK : regVal t1 outOK = (if uOK rr then 1 else 0) := by
    show regVal t1 rOK = (if uOK rr then 1 else 0)
    rw [hOK1]
    exact uOK_value (by omega) rr
  have hN1 : regVal t1 rN = n :=
    (regVal_of_preserves hrunU uCode_preserves_zero_one.1).trans hN0
  have hL1 : regVal t1 rL = L :=
    (regVal_of_preserves hrunU uCode_preserves_zero_one.2).trans hL0r
  have hmem : t1.mem = st.mem := hmem1.trans hmem0
  have hbin1 : GuardIn20 t1 L n u B2 rb gb cb gBase qbase bndBase g rr :=
    GuardIn20.of_mem_eq hbin hmem hN1 hL1
  have hin1 : GuardIn t1 L n u B2 rb gb cb gBase qbase g rr :=
    GuardIn.of_mem_eq hin hmem hN1 hL1
  have hsup1 : SupIn t1 L n u B2 rb gb g rr :=
    SupIn.of_mem_eq hsup hmem (hL1.trans hin.hL.symm)
  have hgateS : gateSmall L (u + 34) n = true := gateSmall_at_u34_of_gate hgate hL2
  cases hu : uOK rr with
  | false =>
    have hz : (t1.get outOK).val = 0 := hOK.trans (by simp [hu])
    have hrunB : Runs (.branch rOK lGuardCode failCode) t1
        (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hz (fail_runs t1)
    refine ⟨_, _, Runs.seq hrun0 (Runs.seq hrunU hrunB), by omega, ?_⟩
    rw [fail_val]
    have hpsi : ¬ psiOK hn hL0 hL2 u g rr = true := by
      intro hp
      have := (psiOK_big_iff hn hL0 hL2 u g rr h18).mp hp
      rw [hu] at this
      exact Bool.noConfusion this.2
    rw [ite_eq_right hpsi]
  | true =>
    have ho : (t1.get outOK).val = 1 := hOK.trans (by simp [hu])
    obtain ⟨t2, K, hrunL, hKL, hout⟩ :=
      lGuard_runsW hn hL0 hL2 hu6 hgate hgateS t1 g rr hB2def hin1 hbin1 hsup1 hCb1 hUw
    have hrunB : Runs (.branch rOK lGuardCode failCode) t1 t2 (1 + K) :=
      Runs.yes (by rw [ho]; norm_num) hrunL
    refine ⟨t2, 1 + 13 + (1 + 111 + (1 + K)), Runs.seq hrun0 (Runs.seq hrunU hrunB), by omega, ?_⟩
    rw [hout, ite_eq_right (by omega)]
    have hiff : psiOK hn hL0 hL2 u g rr = true ↔ allOK L n u hn hL0 g rr = true := by
      rw [psiOK_big_iff hn hL0 hL2 u g rr h18]
      simp [hu]
    exact (if_eq_if hiff).symm

end AssemblyP1.Noisy5BLGuardRAM26
