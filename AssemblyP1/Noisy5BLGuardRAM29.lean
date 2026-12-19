import AssemblyP1.Noisy5BLGuardRAM28

/-!
# Operational word-RAM refinement of the whole guard assembly, part 10
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

The q36 packet, small-`L` branch: the register restore and the
`(U')`/`(S)`/primitivity tail.

* `restoreLd`/`restoreCode` reload the registers `0`, `2` and `17` (read
  count, exponent, count-table base) from the scratch cells `0`, `1` and
  `SB + 0`, which the `(S)` branch footprint of `Noisy5BLGuardRAM28`
  preserves; `restore_spec` gives the three values and the unchanged
  memory, `restore_preserves_one` keeps the read length.
* `restore_sBranch_runs`: the restore followed by the `(S)` branch is one
  `Runs` at exponent `u + 34`, with the `(U')`/`(S)` inputs transferred.
* `primTail_runs`: the primitivity stage guarded by the running output bit.
* `uThenS_runs`: `(U')` setup, `(U')` decision, and on success the restore
  and the `(S)` branch; the output bit is `uOK && SconjSmall (u+34)`.
* `uSPrim_runs`: the same together with the primitivity tail.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM29

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other)
open AssemblyP1.Noisy5BLGuardRAM (uCode rOK rN rL regVal_of_preserves CntMem AccMem)
open AssemblyP1.Noisy5BLGuardRAM2 (mem_execBlock_of_all)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem primCode primCode_runs)
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn memVal memVal_def lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM19 (SB SB_add_lt_width ldList ldList_length ldList_spec
  ldList_preserves cellN cellU outOK rLdTmp GuardIn pOK failCode fail_runs fail_val
  succCode succ_runs succ_val primSetup primSetup_length primSetup_spec
  vumSetup vumSetup_length vumSetup_spec vOK gOK gateSetup gateSetup_length
  gateSetup_spec vumCode_memSafe vumCode_preserves_one gateCode_memSafe gateCode_preserves)
open AssemblyP1.Noisy5BLGuardRAM2 (vumCode)
open AssemblyP1.Noisy5BLGuardRAM4 (gateCode gateCode_runs)
open AssemblyP1.Noisy5BLGuardRAM18 (bit_eq_zero_of_eq_false bit_eq_one_of_eq_true)
open AssemblyP1.Noisy5BLGuardRAM11 (if_eq_if)
open AssemblyP1.Noisy5BLGuardRAM20 (GuardIn20 GuardIn.of_mem_eq)
open AssemblyP1.Noisy5BLGuardRAM22 (sBranchCode SupIn.of_mem_eq GuardIn20.of_mem_eq)
open AssemblyP1.Noisy5BLGuardRAM24 (sBranch_runsW psiOK_small_iff)
open AssemblyP1.Noisy5BLGuardRAM26 (uSetup uSetup_length uSetup_spec uCode_preserves_zero_one)
open AssemblyP1.Noisy5BLGuardRAM28 (sBranch_GMem sBranch_memVal_of_six not_mem_one_five)
open AssemblyP1.Noisy5BLGuardQ7 (SconjSmall gateSmall)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardExact (uOK primOK vConjOK psiOK letterSum letterSqSum)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.ResearchQuestions (DNARead)

/-! ## 1. The register restore -/

/-- The registers restored before the `(S)` chain: read count, exponent and
count-table base, from the scratch cells `0`, `1` and `SB + 0`. -/
def restoreLd : List (Reg × ℕ) := [(0, cellN), (2, cellU), (17, SB + 0)]

theorem restoreLd_length : restoreLd.length = 3 := rfl

/-- The restore block. -/
def restoreCode : Code := block (ldList restoreLd)

/-- The restore block runs in `13` steps. -/
theorem restore_runs {L n : ℕ} (st : State (width n L)) :
    Runs restoreCode st (execBlock (ldList restoreLd) st) 13 := by
  have h := block_runs (ldList restoreLd) st
  rw [show 2 * (ldList restoreLd).length + 1 = 13 by rw [ldList_length]; rfl] at h
  exact h

/-- The restore block keeps the read-length register `1`. -/
theorem restore_preserves_one {L n : ℕ} (st : State (width n L)) :
    regVal (execBlock (ldList restoreLd) st) 1 = regVal st 1 :=
  regVal_of_preserves (block_runs (ldList restoreLd) st)
    (ldList_preserves restoreLd (r := 1) (by decide) (by decide))

/-- The restore block loads the read count, the exponent and the count-table
base from the scratch cells and changes no memory. -/
theorem restore_spec {L n u cb : ℕ} (st : State (width n L))
    (hN : memVal st cellN = n) (hU : memVal st cellU = u)
    (hCb : memVal st (SB + 0) = cb) :
    regVal (execBlock (ldList restoreLd) st) 0 = n ∧
      regVal (execBlock (ldList restoreLd) st) 2 = u ∧
      regVal (execBlock (ldList restoreLd) st) 17 = cb ∧
      (execBlock (ldList restoreLd) st).mem = st.mem := by
  have h := ldList_spec st restoreLd
    (fun r => if r = 0 then n else if r = 2 then u else cb)
    (by decide) (by decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [restoreLd, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact lt_pow_width (by norm_num)
      · exact lt_pow_width (by norm_num)
      · exact SB_add_lt_width n L 0 (by norm_num))
    (by
      intro r a hr
      simp only [restoreLd, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hN
      · exact hU
      · exact hCb)
  refine ⟨?_, ?_, ?_, h.2⟩
  · exact (h.1 0 cellN (by simp [restoreLd])).trans (by simp)
  · exact (h.1 2 cellU (by simp [restoreLd])).trans (by simp)
  · exact (h.1 17 (SB + 0) (by simp [restoreLd])).trans (by simp)

/-! ## 2. The restore followed by the `(S)` branch -/

/-- **Restore, then `(S)`.**  From the prepared inputs, the restore loads the
three register inputs of the `(S)` branch from the preserved cells and one run
of `restoreCode; sBranchCode` costs at most `200000 * (nL + 1) + 14` steps,
leaving the small-`L` `(S)` bit in `outOK`. -/
theorem restore_sBranch_runs {L n u B2 rb gb cb : ℕ} (hn : 0 < n) (hL0 : 0 < L)
    (hL2 : 2 ≤ L) (hu6 : 6 ≤ u) (h17 : L ≤ 17)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb : memVal st (SB + 0) = cb) (hCb4 : cb + 4 ≤ 2 ^ width n L) (hCb1 : 1 < cb)
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hAccW : n * L + 12 < 2 ^ width n L)
    (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs (restoreCode.seq sBranchCode) st t K ∧
      K ≤ 200000 * (n * L + 1) + 14 ∧
      regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0) := by
  have hrun0 : Runs restoreCode st (execBlock (ldList restoreLd) st) 13 := restore_runs st
  obtain ⟨h0, h2, _h17r, hmem⟩ := restore_spec st hsup.hN hsup.hU hCb
  have hsup' : SupIn (execBlock (ldList restoreLd) st) L n u B2 rb gb g rr :=
    SupIn.of_mem_eq hsup hmem (restore_preserves_one st)
  have hCb' : memVal (execBlock (ldList restoreLd) st) (SB + 0) = cb := by
    rw [memVal_def, hmem]; exact hCb
  have hCnt' : CntMem (execBlock (ldList restoreLd) st) cb (fun a => readCount g a) := by
    intro a; rw [hmem]; exact hCnt a
  have hAcc' : AccMem (execBlock (ldList restoreLd) st) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨h1, h2'⟩ := hAcc
    constructor
    · intro a; rw [hmem]; exact h1 a
    · intro a; rw [hmem]; exact h2' a
  obtain ⟨t, K, hrunS, hK, hout⟩ :=
    sBranch_runsW hn hL0 hL2 hu6 h17 hgateS (execBlock (ldList restoreLd) st) g rr
      hB2def hGenW hReadW hsup' h0 hCb' hCb4 hCb1 hCnt' hAcc' hAccW hUw
  exact ⟨t, 1 + 13 + K, Runs.seq hrun0 hrunS, by omega, hout⟩

/-! ## 3. The primitivity tail -/

/-- The primitivity stage guarded by the running output bit: on a nonzero
output run primitivity and leave `primOK`, otherwise clear the output. -/
def primTailCode : Code :=
  .branch outOK
    (.seq (block (ldList primSetup)) (.seq primCode (.branch pOK succCode failCode)))
    failCode

/-- **The primitivity tail.**  If the output register holds the bit `b`, one
run costs at most `64 nL + 80` steps and leaves `b && primOK` in `outOK`.
The genome copy is read at `gBase`, which the earlier stages must preserve. -/
theorem primTail_runs {L n gBase : ℕ} (hn : 1 ≤ n) (hL2 : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (b : Bool)
    (hOut : regVal st outOK = (if b then 1 else 0))
    (hLr : regVal st 1 = L)
    (hGBase : memVal st (SB + 1) = gBase)
    (hGw : gBase + 2 * L < 2 ^ width n L) (hGmem : GMem st gBase g) :
    ∃ t K, Runs primTailCode st t K ∧ K ≤ 64 * (n * L) + 80 ∧
      regVal t outOK = (if b && primOK g then 1 else 0) := by
  cases b with
  | false =>
    have hz : (st.get outOK).val = 0 := by show regVal st outOK = 0; rw [hOut]; simp
    refine ⟨_, 4, Runs.no hz (fail_runs st), by omega, ?_⟩
    rw [fail_val]; simp
  | true =>
    have ho : (st.get outOK).val = 1 := by show regVal st outOK = 1; rw [hOut]; simp
    have hne : (st.get outOK).val ≠ 0 := by rw [ho]; norm_num
    have hrun0 : Runs (block (ldList primSetup)) st (execBlock (ldList primSetup) st) 5 := by
      have h := block_runs (ldList primSetup) st
      rw [show 2 * (ldList primSetup).length + 1 = 5 by
        rw [ldList_length, primSetup_length]] at h
      exact h
    obtain ⟨h2, hmem⟩ := primSetup_spec st hGBase
    have hL1 : regVal (execBlock (ldList primSetup) st) 1 = L :=
      (regVal_of_preserves hrun0
        (ldList_preserves primSetup (r := 1) (by decide) (by decide))).trans hLr
    have hGmem1 : GMem (execBlock (ldList primSetup) st) gBase g := by
      intro j; rw [hmem]; exact hGmem j
    obtain ⟨t1, K1, hrun1, hOK1, hK1⟩ :=
      primCode_runs (execBlock (ldList primSetup) st) g gBase hn hL2 hL1 h2 hGw hGmem1
    cases hp : primOK g with
    | false =>
      have hOK0 : (t1.get pOK).val = 0 := by show regVal t1 pOK = 0; rw [hOK1, hp]; rfl
      have hrunB : Runs (.branch pOK succCode failCode) t1
          (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
        Runs.no hOK0 (fail_runs t1)
      refine ⟨_, 1 + (1 + 5 + (1 + K1 + (1 + 3))),
        Runs.yes hne (Runs.seq hrun0 (Runs.seq hrun1 hrunB)), by omega, ?_⟩
      rw [fail_val]; simp
    | true =>
      have hOK1v : (t1.get pOK).val = 1 := by show regVal t1 pOK = 1; rw [hOK1, hp]; rfl
      have hrunB : Runs (.branch pOK succCode failCode) t1
          (execBlock [Instr.imm outOK 1] t1) (1 + 3) :=
        Runs.yes (by rw [hOK1v]; norm_num) (succ_runs t1)
      refine ⟨_, 1 + (1 + 5 + (1 + K1 + (1 + 3))),
        Runs.yes hne (Runs.seq hrun0 (Runs.seq hrun1 hrunB)), by omega, ?_⟩
      rw [succ_val]; simp

/-! ## 4. The `(U')`-then-`(S)` tail -/

/-- `(U')` setup and decision, then on success the restore and the `(S)`
branch; on failure the output is cleared. -/
def uThenSCode : Code :=
  .seq (block (ldList uSetup)) (.seq uCode (.branch rOK (restoreCode.seq sBranchCode) failCode))

set_option maxHeartbeats 1200000 in
/-- **The `(U')`/`(S)` tail.**  From `GuardIn20` (hence `GuardIn`), the
separate `SupIn` hypothesis and the strong gate at `u`, one run costs at most
`200000 * (nL + 1) + 200` steps, leaves `uOK && SconjSmall (u+34)` in
`outOK`, keeps the read-length register and the primitivity inputs. -/
theorem uThenS_runs {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (h17 : L ≤ 17) (hgate : gate L u n = true)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs uThenSCode st t K ∧ K ≤ 200000 * (n * L + 1) + 200 ∧
      (regVal t outOK =
        (if uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)) ∧
      regVal t 1 = L ∧ memVal t (SB + 1) = gBase ∧ GMem t gBase g := by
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
  have wf := AssemblyP1.Noisy5BLGuardRAM.uWordFits_of_gate hgate hL2 hu3
  have sf := AssemblyP1.Noisy5BLGuardRAM.uStatFits_of_gate hgate hL2 hu3 rr
  obtain ⟨t1, hrunU, hOK1, hmem1⟩ :=
    AssemblyP1.Noisy5BLGuardRAM.uCode_runs (execBlock (ldList uSetup) st) rr
      (n * L + 4) (n * L + 8) hN0 hL0r hOne hSumB hSqB hAcc0
      (by have := wf.hlayout; omega) (by have := wf.hlayout; omega)
      wf.h4w wf.hw1 wf.hw2 sf.hsfit sf.hqfit sf.hsqmul sf.hS1 sf.hS2
      sf.hfit1 wf.h180 sf.hfit2 sf.hfit3 sf.hfit4 sf.hfit5 wf.h37 sf.hfit6 sf.hfit7
  have hOK : regVal t1 outOK = (if uOK rr then 1 else 0) := by
    show regVal t1 rOK = (if uOK rr then 1 else 0)
    rw [hOK1]
    exact AssemblyP1.Noisy5BLGuardRAM.uOK_value (by omega) rr
  have hN1 : regVal t1 rN = n :=
    (regVal_of_preserves hrunU uCode_preserves_zero_one.1).trans hN0
  have hL1 : regVal t1 rL = L :=
    (regVal_of_preserves hrunU uCode_preserves_zero_one.2).trans hL0r
  have hmem : t1.mem = st.mem := hmem1.trans hmem0
  have hbin1 : GuardIn20 t1 L n u B2 rb gb cb gBase qbase bndBase g rr :=
    GuardIn20.of_mem_eq hbin hmem hN1 hL1
  have hsup1 : SupIn t1 L n u B2 rb gb g rr :=
    SupIn.of_mem_eq hsup hmem (hL1.trans hin.hL.symm)
  cases hu : uOK rr with
  | false =>
    have hz : (t1.get outOK).val = 0 := hOK.trans (by simp [hu])
    have hrunB : Runs (.branch rOK (restoreCode.seq sBranchCode) failCode) t1
        (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hz (fail_runs t1)
    refine ⟨_, 1 + 13 + (1 + 111 + (1 + 3)),
      Runs.seq hrun0 (Runs.seq hrunU hrunB), by omega, ?_, ?_, ?_, ?_⟩
    · rw [fail_val]; simp
    · exact hL1
    · rw [memVal_def, mem_execBlock_of_all [Instr.imm outOK 0] t1 (by decide), hmem]
      exact hin.hGBase
    · intro j
      rw [mem_execBlock_of_all [Instr.imm outOK 0] t1 (by decide), hmem]
      exact hin.hGMem j
  | true =>
    have ho : (t1.get outOK).val = 1 := hOK.trans (by simp [hu])
    obtain ⟨t2, K, hrunS, hK, hout⟩ :=
      restore_sBranch_runs hn hL0 hL2 hu6 h17 hgateS t1 g rr hB2def
        hbin.hGbW hbin.hRbW hsup1
        (by rw [memVal_def, hmem]; exact hbin.hCb) hbin.hCb4 hCb1
        (fun a => by rw [hmem]; exact hbin.hCnt a)
        (by
          constructor
          · intro a; rw [hmem]; exact hbin.hAcc.1 a
          · intro a; rw [hmem]; exact hbin.hAcc.2 a)
        hbin.hAccW hUw
    obtain ⟨kS, hrunS'⟩ : ∃ k, Runs sBranchCode (execBlock (ldList restoreLd) t1) t2 k := by
      cases hrunS with
      | seq h1 h2 =>
        have h1' : Runs restoreCode t1 (execBlock (ldList restoreLd) t1) 13 := restore_runs t1
        have he : _ = _ := AssemblyP1.Noisy5BLGuardRAM20.Runs.det h1 h1'
        rw [he] at h2
        exact ⟨_, h2⟩
    have hrunB : Runs (.branch rOK (restoreCode.seq sBranchCode) failCode) t1 t2 (1 + K) :=
      Runs.yes (by rw [ho]; norm_num) hrunS
    refine ⟨t2, 1 + 13 + (1 + 111 + (1 + K)),
      Runs.seq hrun0 (Runs.seq hrunU hrunB), by omega, ?_, ?_, ?_, ?_⟩
    · rw [hout]; simp
    · have h := congrArg Fin.val
          (AssemblyP1.Noisy5BLGuardRAM28.Runs.get_frame hrunS 1 (by decide))
      exact h.trans hL1
    · rw [sBranch_memVal_of_six hrunS' (SB_add_lt_width n L 1 (by norm_num))
          (by unfold SB; omega), memVal_def,
        mem_execBlock_of_all (ldList restoreLd) t1 (by decide), hmem]
      exact hin.hGBase
    · exact sBranch_GMem hrunS' hG6 (by have := hbin.hGw; omega)
        (fun j => by
          rw [mem_execBlock_of_all (ldList restoreLd) t1 (by decide), hmem]
          exact hin.hGMem j)

/-! ## 5. `(U')`/`(S)` together with the primitivity tail -/

/-- The `(U')`/`(S)` tail followed by the guarded primitivity stage. -/
def uSPrimCode : Code := .seq uThenSCode primTailCode

/-- **The `(U')`/`(S)`/primitivity tail.**  One run costs at most
`200100 * (nL + 1)` steps and leaves `uOK && SconjSmall (u+34) && primOK`
in `outOK`.  The primitivity genome copy at `gBase` must start at `6`. -/
theorem uSPrim_runs {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (h17 : L ≤ 17) (hgate : gate L u n = true)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs uSPrimCode st t K ∧ K ≤ 200300 * (n * L + 1) ∧
      regVal t outOK =
        (if uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g then 1 else 0) := by
  obtain ⟨t1, K1, hrun1, hK1, hout1, hlen1, hcell1, hGmem1⟩ :=
    uThenS_runs hn hL0 hL2 hu3 hu6 h17 hgate hgateS st g rr hB2def hin hbin hsup
      hCb1 hG6 hUw
  obtain ⟨t2, K2, hrun2, hK2, hout2⟩ :=
    primTail_runs (by omega) hL2 t1 g (uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr)
      hout1 hlen1 hcell1 hbin.hGw hGmem1
  refine ⟨t2, 1 + K1 + K2, Runs.seq hrun1 hrun2, ?_, ?_⟩
  · have h1 : K1 + K2 ≤ (200000 * (n * L + 1) + 200) + (64 * (n * L) + 80) :=
      Nat.add_le_add hK1 hK2
    have h64 : 64 * (n * L) ≤ 64 * (n * L + 1) :=
      Nat.mul_le_mul_left 64 (by omega)
    have hNL2 : 2 ≤ n * L := by
      have h : 1 * 2 ≤ n * L := Nat.mul_le_mul hn hL2
      omega
    omega
  · rw [hout2]


/-! ## 6. The `(V)` stage -/

/-- The `(V)`/`(UM)` setup and decision, then on the `(V)` bit a continuation;
on failure the output is cleared. -/
def vThenCode (k : Code) : Code :=
  .seq (block (ldList vumSetup)) (.seq vumCode (.branch vOK k failCode))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- **The `(V)` stage.**  From the prepared inputs, one run costs at most
`200500 * (nL + 1)` steps and leaves `vConjOK (u+2) && (uOK && SconjSmall
(u+34) && primOK)` in `outOK`. -/
theorem vThen_runs {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (h17 : L ≤ 17) (hgate : gate L u n = true)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs (vThenCode (restoreCode.seq uSPrimCode)) st t K ∧
      K ≤ 200500 * (n * L + 1) ∧
      regVal t outOK =
        (if vConjOK hn (u + 2) g rr &&
            (uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g) then 1 else 0) := by
  obtain ⟨hV2, hOne', hSumB, hSqB, hCntG, hmem⟩ :=
    vumSetup_spec st hin.hU2 hin.hOne hin.hNL4 hin.hNL8 hin.hCb
  have hrunVS : Runs (block (ldList vumSetup)) st (execBlock (ldList vumSetup) st) 21 := by
    have h := block_runs (ldList vumSetup) st
    rw [show 2 * (ldList vumSetup).length + 1 = 21 by
      rw [ldList_length, vumSetup_length]] at h
    exact h
  have hN1 : regVal (execBlock (ldList vumSetup) st) 0 = n :=
    (regVal_of_preserves hrunVS
      (ldList_preserves vumSetup (r := 0) (by decide) (by decide))).trans hin.hN
  have hL1 : regVal (execBlock (ldList vumSetup) st) 1 = L :=
    (regVal_of_preserves hrunVS
      (ldList_preserves vumSetup (r := 1) (by decide) (by decide))).trans hin.hL
  have hCnt1 : CntMem (execBlock (ldList vumSetup) st) cb (fun a => readCount g a) := by
    intro a; rw [hmem]; exact hin.hCnt a
  have hAcc1 : AccMem (execBlock (ldList vumSetup) st) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨h1, h2⟩ := hin.hAcc
    exact ⟨fun a => by rw [hmem]; exact h1 a, fun a => by rw [hmem]; exact h2 a⟩
  obtain ⟨t1, hrun1, hOKV, _hOKU, _hK1⟩ :=
    AssemblyP1.Noisy5BLGuardRAM2.vumCode_runs (execBlock (ldList vumSetup) st) g rr cb
      hn hL2 hu3 hgate hN1 hL1 hV2 hOne' hSumB hSqB hCntG hin.hCb4 hCnt1 hAcc1
  have hmemV : t1.mem = st.mem :=
    (AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun1 vumCode_memSafe).trans hmem
  have hL1' : regVal t1 1 = L :=
    (regVal_of_preserves hrun1 vumCode_preserves_one).trans hL1
  cases hv : vConjOK hn (u + 2) g rr with
  | false =>
    have hV0 : (t1.get vOK).val = 0 := by
      show regVal t1 vOK = 0
      rw [hOKV, hv]; rfl
    refine ⟨_, 1 + 21 + (1 + 525 + (1 + 3)),
      Runs.seq hrunVS (Runs.seq hrun1 (Runs.no hV0 (fail_runs t1))), by omega, ?_⟩
    rw [fail_val]; simp
  | true =>
    have hV1 : (t1.get vOK).val = 1 := by
      show regVal t1 vOK = 1
      rw [hOKV, hv]; rfl
    have hrunR : Runs restoreCode t1 (execBlock (ldList restoreLd) t1) 13 := restore_runs t1
    have hN1' : memVal t1 cellN = n := by rw [memVal_def, hmemV]; exact hbin.hMem0
    have hU1' : memVal t1 cellU = u := by rw [memVal_def, hmemV]; exact hin.hU
    have hCb1' : memVal t1 (SB + 0) = cb := by rw [memVal_def, hmemV]; exact hin.hCb
    obtain ⟨h0, h2, _h17, hmemR⟩ := restore_spec t1 hN1' hU1' hCb1'
    have hmemR2 : (execBlock (ldList restoreLd) t1).mem = st.mem := hmemR.trans hmemV
    have hLR : regVal (execBlock (ldList restoreLd) t1) 1 = L :=
      (restore_preserves_one t1).trans hL1'
    have hsupR : SupIn (execBlock (ldList restoreLd) t1) L n u B2 rb gb g rr :=
      SupIn.of_mem_eq hsup hmemR2 (hLR.trans hin.hL.symm)
    have hbinR : GuardIn20 (execBlock (ldList restoreLd) t1) L n u B2 rb gb cb gBase qbase
        bndBase g rr :=
      GuardIn20.of_mem_eq hbin hmemR2 h0 hLR
    have hinR : GuardIn (execBlock (ldList restoreLd) t1) L n u B2 rb gb cb gBase qbase g rr :=
      GuardIn.of_mem_eq hin hmemR2 h0 hLR
    obtain ⟨t2, K2, hrun2, hK2, hout2⟩ :=
      uSPrim_runs hn hL0 hL2 hu3 hu6 h17 hgate hgateS _ g rr hB2def hinR hbinR hsupR
        hCb1 hG6 hUw
    have hrunRest : Runs (restoreCode.seq uSPrimCode) t1 t2 (1 + 13 + K2) :=
      Runs.seq hrunR hrun2
    have hrunB : Runs (.branch vOK (restoreCode.seq uSPrimCode) failCode) t1 t2
        (1 + (1 + 13 + K2)) :=
      Runs.yes (by rw [hV1]; norm_num) hrunRest
    have hA : 3 ≤ n * L + 1 := by
      have h : 1 * 2 ≤ n * L := Nat.mul_le_mul hn hL2
      omega
    refine ⟨t2, 1 + 21 + (1 + 525 + (1 + (1 + 13 + K2))),
      Runs.seq hrunVS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [hout2]; simp

/-! ## 7. The gate stage and the assembled small branch -/

/-- The gate setup and decision, then on the gate bit a continuation; on
failure the output is cleared. -/
def gThenCode (k : Code) : Code :=
  .seq (block (ldList gateSetup)) (.seq gateCode (.branch gOK k failCode))

/-- The assembled small-`L` branch: gate, then `(V)`, then `(U')`, the restore,
the `(S)` chain and primitivity, each guarded by the previous bit. -/
def smallCode : Code := gThenCode (vThenCode (restoreCode.seq uSPrimCode))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- **The gate stage.**  One run costs at most `200600 * (nL + 1)` steps and
leaves the conjunction of the gate, `(V)`, `(U')`, `(S)` and primitivity bits
in `outOK`. -/
theorem gThen_runs {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (h17 : L ≤ 17) (hgate : gate L u n = true)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs smallCode st t K ∧ K ≤ 200600 * (n * L + 1) ∧
      regVal t outOK =
        (if gate L u n &&
            (vConjOK hn (u + 2) g rr &&
              (uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g)) then 1 else 0) := by
  obtain ⟨h2, hmem⟩ := gateSetup_spec st hin.hU
  have hrunGS : Runs (block (ldList gateSetup)) st (execBlock (ldList gateSetup) st) 5 := by
    have h := block_runs (ldList gateSetup) st
    rw [show 2 * (ldList gateSetup).length + 1 = 5 by
      rw [ldList_length, gateSetup_length]] at h
    exact h
  have hN1 : regVal (execBlock (ldList gateSetup) st) 0 = n :=
    (regVal_of_preserves hrunGS
      (ldList_preserves gateSetup (r := 0) (by decide) (by decide))).trans hin.hN
  have hL1 : regVal (execBlock (ldList gateSetup) st) 1 = L :=
    (regVal_of_preserves hrunGS
      (ldList_preserves gateSetup (r := 1) (by decide) (by decide))).trans hin.hL
  obtain ⟨t1, K1, hrun1, hOK1, _hK1, hK1le⟩ :=
    gateCode_runs (execBlock (ldList gateSetup) st) (by omega) hL2 hN1 hL1 h2
  have hmemG : t1.mem = st.mem :=
    (AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun1 gateCode_memSafe).trans hmem
  have hN2 : regVal t1 0 = n :=
    (regVal_of_preserves hrun1 (gateCode_preserves (by decide))).trans hN1
  have hL2r : regVal t1 1 = L :=
    (regVal_of_preserves hrun1 (gateCode_preserves (by decide))).trans hL1
  cases hg : gate L u n with
  | false =>
    have hG0 : (t1.get gOK).val = 0 := by
      show regVal t1 gOK = 0
      rw [hOK1, hg]; rfl
    refine ⟨_, 1 + 5 + (1 + K1 + (1 + 3)),
      Runs.seq hrunGS (Runs.seq hrun1 (Runs.no hG0 (fail_runs t1))), by omega, ?_⟩
    rw [fail_val]; simp
  | true =>
    have hG1 : (t1.get gOK).val = 1 := by
      show regVal t1 gOK = 1
      rw [hOK1, hg]; rfl
    have hbin1 : GuardIn20 t1 L n u B2 rb gb cb gBase qbase bndBase g rr :=
      GuardIn20.of_mem_eq hbin hmemG hN2 hL2r
    have hin1 : GuardIn t1 L n u B2 rb gb cb gBase qbase g rr :=
      GuardIn.of_mem_eq hin hmemG hN2 hL2r
    have hsup1 : SupIn t1 L n u B2 rb gb g rr :=
      SupIn.of_mem_eq hsup hmemG (hL2r.trans hin.hL.symm)
    obtain ⟨t2, K2, hrun2, hK2, hout2⟩ :=
      vThen_runs hn hL0 hL2 hu3 hu6 h17 hgate hgateS t1 g rr hB2def hin1 hbin1 hsup1
        hCb1 hG6 hUw
    have hA : 3 ≤ n * L + 1 := by
      have h : 1 * 2 ≤ n * L := Nat.mul_le_mul hn hL2
      omega
    refine ⟨t2, 1 + 5 + (1 + K1 + (1 + K2)),
      Runs.seq hrunGS (Runs.seq hrun1 (Runs.yes (by rw [hG1]; norm_num) hrun2)), ?_, ?_⟩
    · omega
    · rw [hout2]; simp

/-- **The assembled small-`L` branch.**  For `L <= 17`, from `GuardIn20`
(hence `GuardIn`), the separate `SupIn` hypothesis and the strong gate at
`u`, one run of `smallCode` costs at most `200600 * (nL + 1)` steps and
leaves exactly `psiOK` in `outOK`. -/
theorem smallCode_runs {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (h17 : L ≤ 17) (hgate : gate L u n = true)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs smallCode st t K ∧ K ≤ 200600 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0) := by
  obtain ⟨t, K, hrun, hK, hout⟩ :=
    gThen_runs hn hL0 hL2 hu3 hu6 h17 hgate hgateS st g rr hB2def hin hbin hsup
      hCb1 hG6 hUw
  refine ⟨t, K, hrun, hK, ?_⟩
  rw [hout]
  have hiff :
      (gate L u n &&
          (vConjOK hn (u + 2) g rr &&
            (uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g))) = true ↔
        psiOK hn hL0 hL2 u g rr = true := by
    rw [psiOK_small_iff hn hL0 hL2 u g rr h17]
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    constructor
    · intro h
      exact ⟨h.1, h.2.2.2, h.2.1, h.2.2.1.1, h.2.2.1.2⟩
    · intro h
      exact ⟨h.1, h.2.2.1, ⟨⟨h.2.2.2.1, h.2.2.2.2⟩, h.2.1⟩⟩
  exact if_eq_if hiff

end AssemblyP1.Noisy5BLGuardRAM29
