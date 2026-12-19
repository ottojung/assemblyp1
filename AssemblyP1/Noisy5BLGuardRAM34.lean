import AssemblyP1.Noisy5BLGuardRAM33
import AssemblyP1.Noisy5BLGuardRAM28
import AssemblyP1.Noisy5BLGuardRAM31

/-!
# The small-`L` branch and the E43 assembly at the width-dependent scratch
base (#506 milestone 3, exactly `epsilon = 1/20`, E43)

The q39 module `AssemblyP1/Noisy5BLGuardRAM33.lean` ported the mid assembly,
the `(BND)` assembly, the `(S)` branch, the `L`-conditional guard and the
large-`L` branch of the guard `Runs` chain from the fixed scratch base
`SB = 2^100` to `SBw n L`.  This module completes the port:

* the register restore `restoreLdW`/`restoreCodeW` with `restore_specW`,
  and `restore_sBranch_runsW` (restore followed by the `(S)` branch);
* the footprint of the `(S)` branch at `SBw` (`sBranchCodeW_writesOnly`,
  `sBranchW_mem_frame`, `sBranchW_memVal_of_six`, `sBranchW_GMem`);
* the primitivity tail `primTailCodeW` with `primTail_runsW`;
* `uThenSCodeW`/`uThenS_runsW` and `uSPrimCodeW`/`uSPrim_runsW`;
* `vThenCodeW`/`vThen_runsW`, `gThenCodeW`/`gThen_runsW` and the assembled
  small branch `smallCodeW`/`smallCode_runsW`;
* the whole guard `e43CodeW` and `e43_runsW`: in the clean word-RAM model one
  run of the guard computes `psiOK` in at most `800008 * (n L + 1)` steps,
  over the inhabited width-dependent bundle `GuardIn20W` of
  `AssemblyP1/Noisy5BLGuardRAM32.lean`;
* `e43_runsW_at`: the same theorem applied to the concrete inhabited state
  `guardState`.

The old fixed-`SB` statements remain in their earlier modules and are also
kept here as wrappers (`smallCode_runs_fixed`, `e43_runs_fixed`).

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM34

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other)
open AssemblyP1.Noisy5BLGuardRAM (uCode rOK rN rL regVal_of_preserves CntMem AccMem
  uCode_runs uWordFits_of_gate uStatFits_of_gate uOK_value rOne rSumBase rSqBase)
open AssemblyP1.Noisy5BLGuardRAM2 (mem_execBlock_of_all vumCode)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem primCode primCode_runs)
open AssemblyP1.Noisy5BLGuardRAM4 (gateCode gateCode_runs)
open AssemblyP1.Noisy5BLGuardRAM6 (Runs.mem_eq QTabMem)
open AssemblyP1.Noisy5BLGuardRAM11 (if_eq_if)
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn memVal memVal_def lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM18 (bit_eq_zero_of_eq_false bit_eq_one_of_eq_true)
open AssemblyP1.Noisy5BLGuardRAM19 (ldList ldList_length ldList_spec ldList_preserves
  cellN cellU outOK pOK gOK vOK failCode succCode fail_runs fail_val succ_runs succ_val
  gateSetup gateSetup_length gateSetup_spec vumCode_memSafe vumCode_preserves_one
  gateCode_memSafe gateCode_preserves rLdTmp)
open AssemblyP1.Noisy5BLGuardRAM20 (Runs.det)
open AssemblyP1.Noisy5BLGuardRAM22 (SupIn.of_mem_eq testL17 testL17_runs testL17_val rLt)
open AssemblyP1.Noisy5BLGuardRAM24 (psiOK_small_iff)
open AssemblyP1.Noisy5BLGuardRAM26 (uCode_preserves_zero_one gateSmall_at_u34_of_gate)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw)
open AssemblyP1.Noisy5BLGuardRAM28 (CodeWritesOnly one_five_lt_width not_mem_one_five)
open AssemblyP1.Noisy5BLGuardRAM30 (GuardInW GuardIn20W LayoutW cbW gBaseW layoutW_facts
  guardState rbW gbW qBaseW bndBaseW)
open AssemblyP1.Noisy5BLGuardRAM32 (SBw_add_lt_width exists_guardIn20W_small guardIn20W_at
  supIn_at)
open AssemblyP1.Noisy5BLGuardRAM33 (sBranchCodeW sBranch_runsW primSetupW primSetupW_spec
  uSetupW uSetupW_length uSetupW_spec vumSetupW vumSetupW_length vumSetupW_spec GuardInW.of_mem_eq
  GuardIn20W.of_mem_eq lGuardCodeW lGuard_runsW bigCodeW bigCode_runsW)
open AssemblyP1.Noisy5BLGuardCost (GateFacts Pw)
open AssemblyP1.Noisy5BLGuardQ7 (SconjSmall gateSmall)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardExact (uOK primOK vConjOK psiOK letterSum letterSqSum)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.ResearchQuestions (DNARead)

/-! ## 1. The register restore at `SBw n L` -/

/-- The registers restored before the `(S)` chain: read count, exponent and
count-table base, from the scratch cells `0`, `1` and `SBw n L + 0`. -/
def restoreLdW (n L : ℕ) : List (Reg × ℕ) := [(0, cellN), (2, cellU), (17, SBw n L + 0)]

theorem restoreLdW_length {n L : ℕ} : (restoreLdW n L).length = 3 := rfl

/-- The restore block at `SBw n L`. -/
def restoreCodeW (n L : ℕ) : Code := block (ldList (restoreLdW n L))

/-- The restore block runs in `13` steps. -/
theorem restore_runsW {L n : ℕ} (st : State (width n L)) :
    Runs (restoreCodeW n L) st (execBlock (ldList (restoreLdW n L)) st) 13 := by
  have h := block_runs (ldList (restoreLdW n L)) st
  rw [show 2 * (ldList (restoreLdW n L)).length + 1 = 13 by
    rw [ldList_length, restoreLdW_length]] at h
  exact h

/-- The restore block keeps the read-length register `1`. -/
theorem restore_preserves_oneW {L n : ℕ} (st : State (width n L)) :
    regVal (execBlock (ldList (restoreLdW n L)) st) 1 = regVal st 1 :=
  regVal_of_preserves (block_runs (ldList (restoreLdW n L)) st)
    (ldList_preserves (restoreLdW n L) (r := 1) (by decide)
      (by simp [restoreLdW]))

/-- The restore block loads the read count, the exponent and the count-table
base from the scratch cells and changes no memory. -/
theorem restore_specW {L n u cb : ℕ} (hLa : LayoutW n L u) (st : State (width n L))
    (hN : memVal st cellN = n) (hU : memVal st cellU = u)
    (hCb : memVal st (SBw n L + 0) = cb) :
    regVal (execBlock (ldList (restoreLdW n L)) st) 0 = n ∧
      regVal (execBlock (ldList (restoreLdW n L)) st) 2 = u ∧
      regVal (execBlock (ldList (restoreLdW n L)) st) 17 = cb ∧
      (execBlock (ldList (restoreLdW n L)) st).mem = st.mem := by
  have h := ldList_spec st (restoreLdW n L)
    (fun r => if r = 0 then n else if r = 2 then u else cb)
    (by simp [restoreLdW]) (by simp [restoreLdW]; decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [restoreLdW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact lt_pow_width (by norm_num)
      · exact lt_pow_width (by norm_num)
      · exact SBw_add_lt_width hLa (by norm_num))
    (by
      intro r a hr
      simp only [restoreLdW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hN
      · exact hU
      · exact hCb)
  refine ⟨?_, ?_, ?_, h.2⟩
  · exact (h.1 0 cellN (by simp [restoreLdW])).trans (by simp)
  · exact (h.1 2 cellU (by simp [restoreLdW])).trans (by simp)
  · exact (h.1 17 (SBw n L + 0) (by simp [restoreLdW])).trans (by simp)

/-! ## 2. The footprint of the `(S)` branch at `SBw n L` -/

/-- The `(S)` branch at `SBw` stores only to the exponent cell `1` and the
linear-test accumulator cell `5`, exactly as the fixed-`SB` branch. -/
theorem sBranchCodeW_writesOnly (n L : ℕ) :
    CodeWritesOnly ({1, 5} : Finset ℕ) (sBranchCodeW n L) := by
  show AssemblyP1.Noisy5BLGuardRAM28.writesOnly ({1, 5} : Finset ℕ) (sBranchCodeW n L) = true
  exact of_decide_eq_true rfl

/-- A run of the `(S)` branch at `SBw` preserves every memory cell except `1`
and `5`. -/
theorem sBranchW_mem_frame {L n : ℕ} {s t : State (width n L)} {k : ℕ}
    (h : Runs (sBranchCodeW n L) s t k) :
    ∀ a, a < 2 ^ width n L → a ∉ ({1, 5} : Finset ℕ) → memVal t a = memVal s a :=
  AssemblyP1.Noisy5BLGuardRAM28.Runs.mem_frame h _ (one_five_lt_width n L)
    (sBranchCodeW_writesOnly n L)

/-- The `(S)` branch at `SBw` preserves any cell at least `6`. -/
theorem sBranchW_memVal_of_six {L n : ℕ} {s t : State (width n L)} {k : ℕ}
    (h : Runs (sBranchCodeW n L) s t k) {a : ℕ} (ha : a < 2 ^ width n L) (h6 : 6 ≤ a) :
    memVal t a = memVal s a :=
  sBranchW_mem_frame h a ha (not_mem_one_five h6)

/-- The `(S)` branch at `SBw` preserves the memory word at any cell except `1`
and `5`. -/
theorem sBranchW_mem_addr {L n : ℕ} {s t : State (width n L)} {k : ℕ}
    (h : Runs (sBranchCodeW n L) s t k) {a : ℕ} (ha : a < 2 ^ width n L)
    (haA : a ∉ ({1, 5} : Finset ℕ)) :
    t.mem (encode (width n L) a) = s.mem (encode (width n L) a) := by
  have hv := sBranchW_mem_frame h a ha haA
  calc t.mem (encode (width n L) a)
      = encode (width n L) (memVal t a) := (AssemblyP1.Noisy5BLGuardRAM28.encode_val _).symm
    _ = encode (width n L) (memVal s a) := by rw [hv]
    _ = s.mem (encode (width n L) a) := AssemblyP1.Noisy5BLGuardRAM28.encode_val _

/-- The `(S)` branch at `SBw` preserves the genome copy. -/
theorem sBranchW_GMem {L n : ℕ} {s t : State (width n L)} {k : ℕ}
    (h : Runs (sBranchCodeW n L) s t k) {gBase : ℕ} {g : DNARead L}
    (h6 : 6 ≤ gBase) (hw : gBase + L < 2 ^ width n L) (hm : GMem s gBase g) :
    GMem t gBase g := by
  intro j
  rw [sBranchW_mem_addr h (by have := j.isLt; omega) (not_mem_one_five (by omega))]
  exact hm j

/-! ## 3. The restore followed by the `(S)` branch -/

/-- **Restore, then `(S)`.**  From the prepared inputs, the restore loads the
three register inputs of the `(S)` branch from the preserved cells and one run
of `restoreCodeW; sBranchCodeW` costs at most `200000 * (nL + 1) + 14` steps,
leaving the small-`L` `(S)` bit in `outOK`. -/
theorem restore_sBranch_runsW {L n u B2 rb gb cb : ℕ} (hLa : LayoutW n L u)
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu6 : 6 ≤ u) (h17 : L ≤ 17)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb : memVal st (SBw n L + 0) = cb) (hCb4 : cb + 4 ≤ 2 ^ width n L) (hCb1 : 1 < cb)
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hAccW : n * L + 12 < 2 ^ width n L)
    (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs ((restoreCodeW n L).seq (sBranchCodeW n L)) st t K ∧
      K ≤ 200000 * (n * L + 1) + 14 ∧
      regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0) := by
  have hrun0 : Runs (restoreCodeW n L) st (execBlock (ldList (restoreLdW n L)) st) 13 :=
    restore_runsW st
  obtain ⟨h0, h2, _h17r, hmem⟩ := restore_specW hLa st hsup.hN hsup.hU hCb
  have hsup' : SupIn (execBlock (ldList (restoreLdW n L)) st) L n u B2 rb gb g rr :=
    SupIn.of_mem_eq hsup hmem (restore_preserves_oneW st)
  have hCb' : memVal (execBlock (ldList (restoreLdW n L)) st) (SBw n L + 0) = cb := by
    rw [memVal_def, hmem]; exact hCb
  have hCnt' : CntMem (execBlock (ldList (restoreLdW n L)) st) cb
      (fun a => readCount g a) := by
    intro a; rw [hmem]; exact hCnt a
  have hAcc' : AccMem (execBlock (ldList (restoreLdW n L)) st) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨h1, h2'⟩ := hAcc
    constructor
    · intro a; rw [hmem]; exact h1 a
    · intro a; rw [hmem]; exact h2' a
  obtain ⟨t, K, hrunS, hK, hout⟩ :=
    sBranch_runsW hLa hn hL0 hL2 hu6 h17 hgateS (execBlock (ldList (restoreLdW n L)) st)
      g rr hB2def hGenW hReadW hsup' h0 hCb' hCb4 hCb1 hCnt' hAcc' hAccW hUw
  exact ⟨t, 1 + 13 + K, Runs.seq hrun0 hrunS, by omega, hout⟩

/-! ## 4. The primitivity tail at `SBw n L` -/

/-- The primitivity stage guarded by the running output bit: on a nonzero
output run primitivity and leave `primOK`, otherwise clear the output. -/
def primTailCodeW (n L : ℕ) : Code :=
  .branch outOK
    (.seq (block (ldList (primSetupW n L))) (.seq primCode (.branch pOK succCode failCode)))
    failCode

/-- **The primitivity tail.**  If the output register holds the bit `b`, one
run costs at most `64 nL + 80` steps and leaves `b && primOK` in `outOK`.
The genome copy is read at `gBase`, which the earlier stages must preserve. -/
theorem primTail_runsW {L n u gBase : ℕ} (hLa : LayoutW n L u) (hn : 1 ≤ n) (hL2 : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (b : Bool)
    (hOut : regVal st outOK = (if b then 1 else 0))
    (hLr : regVal st 1 = L)
    (hGBase : memVal st (SBw n L + 1) = gBase)
    (hGw : gBase + 2 * L < 2 ^ width n L) (hGmem : GMem st gBase g) :
    ∃ t K, Runs (primTailCodeW n L) st t K ∧ K ≤ 64 * (n * L) + 80 ∧
      regVal t outOK = (if b && primOK g then 1 else 0) := by
  cases b with
  | false =>
    have hz : (st.get outOK).val = 0 := by show regVal st outOK = 0; rw [hOut]; simp
    refine ⟨_, 4, Runs.no hz (fail_runs st), by omega, ?_⟩
    rw [fail_val]; simp
  | true =>
    have ho : (st.get outOK).val = 1 := by show regVal st outOK = 1; rw [hOut]; simp
    have hne : (st.get outOK).val ≠ 0 := by rw [ho]; norm_num
    have hrun0 : Runs (block (ldList (primSetupW n L))) st
        (execBlock (ldList (primSetupW n L)) st) 5 := by
      have h := block_runs (ldList (primSetupW n L)) st
      rw [show 2 * (ldList (primSetupW n L)).length + 1 = 5 by
        rw [ldList_length, AssemblyP1.Noisy5BLGuardRAM33.primSetupW_length]] at h
      exact h
    obtain ⟨h2, hmem⟩ := primSetupW_spec hLa st hGBase
    have hL1 : regVal (execBlock (ldList (primSetupW n L)) st) 1 = L :=
      (regVal_of_preserves hrun0
        (ldList_preserves (primSetupW n L) (r := 1) (by decide)
          (by simp [primSetupW]))).trans hLr
    have hGmem1 : GMem (execBlock (ldList (primSetupW n L)) st) gBase g := by
      intro j; rw [hmem]; exact hGmem j
    obtain ⟨t1, K1, hrun1, hOK1, hK1⟩ :=
      primCode_runs (execBlock (ldList (primSetupW n L)) st) g gBase hn hL2 hL1 h2 hGw hGmem1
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

/-! ## 5. The `(U')`-then-`(S)` tail at `SBw n L` -/

/-- `(U')` setup and decision, then on success the restore and the `(S)`
branch; on failure the output is cleared. -/
def uThenSCodeW (n L : ℕ) : Code :=
  .seq (block (ldList (uSetupW n L)))
    (.seq uCode (.branch rOK ((restoreCodeW n L).seq (sBranchCodeW n L)) failCode))

set_option maxHeartbeats 1200000 in
/-- **The `(U')`/`(S)` tail.**  From `GuardIn20W`, the separate `SupIn`
hypothesis and the strong gate at `u`, one run costs at most
`200000 * (nL + 1) + 200` steps, leaves `uOK && SconjSmall (u+34)` in `outOK`,
keeps the read-length register and the primitivity inputs. -/
theorem uThenS_runsW {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (h17 : L ≤ 17) (hgate : gate L u n = true)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs (uThenSCodeW n L) st t K ∧ K ≤ 200000 * (n * L + 1) + 200 ∧
      (regVal t outOK =
        (if uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)) ∧
      regVal t 1 = L ∧ memVal t (SBw n L + 1) = gBase ∧ GMem t gBase g := by
  have hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr := hbin.toGuardInW
  have hrun0 : Runs (block (ldList (uSetupW n L))) st
      (execBlock (ldList (uSetupW n L)) st) 13 := by
    have h := block_runs (ldList (uSetupW n L)) st
    rw [show 2 * (ldList (uSetupW n L)).length + 1 = 13 by
      rw [ldList_length, uSetupW_length]] at h
    exact h
  obtain ⟨hOne, hSumB, hSqB, hmem0⟩ := uSetupW_spec hLa st hin
  have hN0 : regVal (execBlock (ldList (uSetupW n L)) st) rN = n :=
    (regVal_of_preserves hrun0
      (ldList_preserves (uSetupW n L) (r := rN) (by decide)
        (by simp [uSetupW]; decide))).trans hin.hN
  have hL0r : regVal (execBlock (ldList (uSetupW n L)) st) rL = L :=
    (regVal_of_preserves hrun0
      (ldList_preserves (uSetupW n L) (r := rL) (by decide)
        (by simp [uSetupW]; decide))).trans hin.hL
  have hAcc0 : AccMem (execBlock (ldList (uSetupW n L)) st) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨hA1, hA2⟩ := hin.hAcc
    constructor
    · intro a; rw [hmem0]; exact hA1 a
    · intro a; rw [hmem0]; exact hA2 a
  have wf := uWordFits_of_gate hgate hL2 hu3
  have sf := uStatFits_of_gate hgate hL2 hu3 rr
  obtain ⟨t1, hrunU, hOK1, hmem1⟩ :=
    uCode_runs (execBlock (ldList (uSetupW n L)) st) rr
      (n * L + 4) (n * L + 8) hN0 hL0r hOne hSumB hSqB hAcc0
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
  have hbin1 : GuardIn20W t1 L n u B2 rb gb cb gBase qbase bndBase g rr :=
    GuardIn20W.of_mem_eq hbin hmem hN1 hL1
  have hsup1 : SupIn t1 L n u B2 rb gb g rr :=
    SupIn.of_mem_eq hsup hmem (hL1.trans hin.hL.symm)
  cases hu : uOK rr with
  | false =>
    have hz : (t1.get outOK).val = 0 := hOK.trans (by simp [hu])
    have hrunB : Runs (.branch rOK ((restoreCodeW n L).seq (sBranchCodeW n L)) failCode) t1
        (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hz (fail_runs t1)
    refine ⟨_, 1 + 13 + (1 + 111 + (1 + 3)),
      Runs.seq hrun0 (Runs.seq hrunU hrunB), by omega, ?_, ?_, ?_, ?_⟩
    · rw [fail_val]; simp
    · exact hL1
    · rw [memVal_def, mem_execBlock_of_all [Instr.imm outOK 0] t1 (by decide), hmem]
      exact hbin.hGBase
    · intro j
      rw [mem_execBlock_of_all [Instr.imm outOK 0] t1 (by decide), hmem]
      exact hbin.hGMem j
  | true =>
    have ho : (t1.get outOK).val = 1 := hOK.trans (by simp [hu])
    obtain ⟨t2, K, hrunS, hK, hout⟩ :=
      restore_sBranch_runsW hLa hn hL0 hL2 hu6 h17 hgateS t1 g rr hB2def
        hbin.hGbW hbin.hRbW hsup1
        (by rw [memVal_def, hmem]; exact hbin.hCb) hbin.hCb4 hCb1
        (fun a => by rw [hmem]; exact hbin.hCnt a)
        (by
          constructor
          · intro a; rw [hmem]; exact hbin.hAcc.1 a
          · intro a; rw [hmem]; exact hbin.hAcc.2 a)
        hbin.hAccW hUw
    obtain ⟨kS, hrunS'⟩ : ∃ k, Runs (sBranchCodeW n L)
        (execBlock (ldList (restoreLdW n L)) t1) t2 k := by
      cases hrunS with
      | seq h1 h2 =>
        have h1' : Runs (restoreCodeW n L) t1 (execBlock (ldList (restoreLdW n L)) t1) 13 :=
          restore_runsW t1
        have he : _ = _ := Runs.det h1 h1'
        rw [he] at h2
        exact ⟨_, h2⟩
    have hrunB : Runs (.branch rOK ((restoreCodeW n L).seq (sBranchCodeW n L)) failCode)
        t1 t2 (1 + K) :=
      Runs.yes (by rw [ho]; norm_num) hrunS
    refine ⟨t2, 1 + 13 + (1 + 111 + (1 + K)),
      Runs.seq hrun0 (Runs.seq hrunU hrunB), by omega, ?_, ?_, ?_, ?_⟩
    · rw [hout]; simp
    · have h := congrArg Fin.val
          (AssemblyP1.Noisy5BLGuardRAM28.Runs.get_frame hrunS' 1 (by exact of_decide_eq_true rfl))
      exact h.trans hL1
    · rw [sBranchW_memVal_of_six hrunS' (SBw_add_lt_width hLa (k := 1) (by norm_num))
          (by have := hLa.hSB17; omega), memVal_def,
        mem_execBlock_of_all (ldList (restoreLdW n L)) t1 (by exact of_decide_eq_true rfl), hmem]
      exact hbin.hGBase
    · exact sBranchW_GMem hrunS' hG6 (by have := hbin.hGw; omega)
        (fun j => by
          rw [mem_execBlock_of_all (ldList (restoreLdW n L)) t1 (by exact of_decide_eq_true rfl), hmem]
          exact hbin.hGMem j)

/-! ## 6. `(U')`/`(S)` together with the primitivity tail -/

/-- The `(U')`/`(S)` tail followed by the guarded primitivity stage. -/
def uSPrimCodeW (n L : ℕ) : Code := .seq (uThenSCodeW n L) (primTailCodeW n L)

/-- **The `(U')`/`(S)`/primitivity tail.**  One run costs at most
`200300 * (nL + 1)` steps and leaves `uOK && SconjSmall (u+34) && primOK`
in `outOK`.  The primitivity genome copy at `gBase` must start at `6`. -/
theorem uSPrim_runsW {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (h17 : L ≤ 17) (hgate : gate L u n = true)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs (uSPrimCodeW n L) st t K ∧ K ≤ 200300 * (n * L + 1) ∧
      regVal t outOK =
        (if uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g then 1 else 0) := by
  obtain ⟨t1, K1, hrun1, hK1, hout1, hlen1, hcell1, hGmem1⟩ :=
    uThenS_runsW hLa hn hL0 hL2 hu3 hu6 h17 hgate hgateS st g rr hB2def hbin hsup
      hCb1 hG6 hUw
  obtain ⟨t2, K2, hrun2, hK2, hout2⟩ :=
    primTail_runsW hLa (by omega) hL2 t1 g
      (uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr) hout1 hlen1 hcell1 hbin.hGw hGmem1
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

/-! ## 7. The `(V)` stage at `SBw n L` -/

/-- The `(V)`/`(UM)` setup and decision, then on the `(V)` bit a continuation;
on failure the output is cleared. -/
def vThenCodeW (n L : ℕ) (k : Code) : Code :=
  .seq (block (ldList (vumSetupW n L))) (.seq vumCode (.branch vOK k failCode))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- **The `(V)` stage.**  From the prepared inputs, one run costs at most
`200500 * (nL + 1)` steps and leaves `vConjOK (u+2) && (uOK && SconjSmall
(u+34) && primOK)` in `outOK`. -/
theorem vThen_runsW {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (h17 : L ≤ 17) (hgate : gate L u n = true)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs (vThenCodeW n L ((restoreCodeW n L).seq (uSPrimCodeW n L))) st t K ∧
      K ≤ 200500 * (n * L + 1) ∧
      regVal t outOK =
        (if vConjOK hn (u + 2) g rr &&
            (uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g) then 1 else 0) := by
  have hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr := hbin.toGuardInW
  obtain ⟨hV2, hOne', hSumB, hSqB, hCntG, hmem⟩ :=
    vumSetupW_spec hLa st hin.hU2 hin.hOne hin.hNL4 hin.hNL8 hin.hCb
  have hrunVS : Runs (block (ldList (vumSetupW n L))) st
      (execBlock (ldList (vumSetupW n L)) st) 21 := by
    have h := block_runs (ldList (vumSetupW n L)) st
    rw [show 2 * (ldList (vumSetupW n L)).length + 1 = 21 by
      rw [ldList_length, AssemblyP1.Noisy5BLGuardRAM33.vumSetupW_length]] at h
    exact h
  have hN1 : regVal (execBlock (ldList (vumSetupW n L)) st) 0 = n :=
    (regVal_of_preserves hrunVS
      (ldList_preserves (vumSetupW n L) (r := 0) (by decide)
        (by simp [vumSetupW]))).trans hin.hN
  have hL1 : regVal (execBlock (ldList (vumSetupW n L)) st) 1 = L :=
    (regVal_of_preserves hrunVS
      (ldList_preserves (vumSetupW n L) (r := 1) (by decide)
        (by simp [vumSetupW]))).trans hin.hL
  have hCnt1 : CntMem (execBlock (ldList (vumSetupW n L)) st) cb
      (fun a => readCount g a) := by
    intro a; rw [hmem]; exact hin.hCnt a
  have hAcc1 : AccMem (execBlock (ldList (vumSetupW n L)) st) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨h1, h2⟩ := hin.hAcc
    exact ⟨fun a => by rw [hmem]; exact h1 a, fun a => by rw [hmem]; exact h2 a⟩
  obtain ⟨t1, hrun1, hOKV, _hOKU, _hK1⟩ :=
    AssemblyP1.Noisy5BLGuardRAM2.vumCode_runs (execBlock (ldList (vumSetupW n L)) st)
      g rr cb hn hL2 hu3 hgate hN1 hL1 hV2 hOne' hSumB hSqB hCntG hin.hCb4 hCnt1 hAcc1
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
    have hrunR : Runs (restoreCodeW n L) t1 (execBlock (ldList (restoreLdW n L)) t1) 13 :=
      restore_runsW t1
    have hN1' : memVal t1 cellN = n := by rw [memVal_def, hmemV]; exact hbin.hMem0
    have hU1' : memVal t1 cellU = u := by rw [memVal_def, hmemV]; exact hin.hU
    have hCb1' : memVal t1 (SBw n L + 0) = cb := by rw [memVal_def, hmemV]; exact hin.hCb
    obtain ⟨h0, h2, _h17, hmemR⟩ := restore_specW hLa t1 hN1' hU1' hCb1'
    have hmemR2 : (execBlock (ldList (restoreLdW n L)) t1).mem = st.mem := hmemR.trans hmemV
    have hLR : regVal (execBlock (ldList (restoreLdW n L)) t1) 1 = L :=
      (restore_preserves_oneW t1).trans hL1'
    have hsupR : SupIn (execBlock (ldList (restoreLdW n L)) t1) L n u B2 rb gb g rr :=
      SupIn.of_mem_eq hsup hmemR2 (hLR.trans hin.hL.symm)
    have hbinR : GuardIn20W (execBlock (ldList (restoreLdW n L)) t1) L n u B2 rb gb cb
        gBase qbase bndBase g rr :=
      GuardIn20W.of_mem_eq hbin hmemR2 h0 hLR
    obtain ⟨t2, K2, hrun2, hK2, hout2⟩ :=
      uSPrim_runsW hLa hn hL0 hL2 hu3 hu6 h17 hgate hgateS _ g rr hB2def hbinR hsupR
        hCb1 hG6 hUw
    have hrunRest : Runs ((restoreCodeW n L).seq (uSPrimCodeW n L)) t1 t2 (1 + 13 + K2) :=
      Runs.seq hrunR hrun2
    have hrunB : Runs (.branch vOK ((restoreCodeW n L).seq (uSPrimCodeW n L)) failCode)
        t1 t2 (1 + (1 + 13 + K2)) :=
      Runs.yes (by rw [hV1]; norm_num) hrunRest
    refine ⟨t2, 1 + 21 + (1 + 525 + (1 + (1 + 13 + K2))),
      Runs.seq hrunVS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [hout2]; simp

/-! ## 8. The gate stage and the assembled small branch at `SBw n L` -/

/-- The gate setup and decision, then on the gate bit a continuation; on
failure the output is cleared. -/
def gThenCodeW (_n _L : ℕ) (k : Code) : Code :=
  .seq (block (ldList gateSetup)) (.seq gateCode (.branch gOK k failCode))

/-- The assembled small-`L` branch at `SBw n L`: gate, then `(V)`, then
`(U')`, the restore, the `(S)` chain and primitivity, each guarded by the
previous bit. -/
def smallCodeW (n L : ℕ) : Code :=
  gThenCodeW n L (vThenCodeW n L ((restoreCodeW n L).seq (uSPrimCodeW n L)))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- **The gate stage.**  One run costs at most `200600 * (nL + 1)` steps and
leaves the conjunction of the gate, `(V)`, `(U')`, `(S)` and primitivity bits
in `outOK`. -/
theorem gThen_runsW {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (h17 : L ≤ 17) (hgate : gate L u n = true)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs (smallCodeW n L) st t K ∧ K ≤ 200600 * (n * L + 1) ∧
      regVal t outOK =
        (if gate L u n &&
            (vConjOK hn (u + 2) g rr &&
              (uOK rr && SconjSmall hL0 hL2 (u + 34) n g rr && primOK g)) then 1 else 0) := by
  have hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr := hbin.toGuardInW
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
    have hbin1 : GuardIn20W t1 L n u B2 rb gb cb gBase qbase bndBase g rr :=
      GuardIn20W.of_mem_eq hbin hmemG hN2 hL2r
    have hsup1 : SupIn t1 L n u B2 rb gb g rr :=
      SupIn.of_mem_eq hsup hmemG (hL2r.trans hin.hL.symm)
    obtain ⟨t2, K2, hrun2, hK2, hout2⟩ :=
      vThen_runsW hLa hn hL0 hL2 hu3 hu6 h17 hgate hgateS t1 g rr hB2def hbin1 hsup1
        hCb1 hG6 hUw
    have hA : 3 ≤ n * L + 1 := by
      have h : 1 * 2 ≤ n * L := Nat.mul_le_mul hn hL2
      omega
    refine ⟨t2, 1 + 5 + (1 + K1 + (1 + K2)),
      Runs.seq hrunGS (Runs.seq hrun1 (Runs.yes (by rw [hG1]; norm_num) hrun2)), ?_, ?_⟩
    · omega
    · rw [hout2]; simp

/-- **The assembled small-`L` branch.**  For `L <= 17`, from `GuardIn20W`, the
separate `SupIn` hypothesis and the strong gate at `u`, one run of
`smallCodeW` costs at most `200600 * (nL + 1)` steps and leaves exactly
`psiOK` in `outOK`. -/
theorem smallCode_runsW {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (h17 : L ≤ 17) (hgate : gate L u n = true)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs (smallCodeW n L) st t K ∧ K ≤ 200600 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0) := by
  obtain ⟨t, K, hrun, hK, hout⟩ :=
    gThen_runsW hLa hn hL0 hL2 hu3 hu6 h17 hgate hgateS st g rr hB2def hbin hsup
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

/-! ## 9. The whole guard: E43 over the inhabited bundle -/

/-- The `L`-conditional whole guard at `SBw n L`: the `L < 18` test, then the
assembled small-`L` branch or the assembled large-`L` branch. -/
def e43CodeW (n L : ℕ) : Code := .seq (block testL17) (.branch rLt (smallCodeW n L) (bigCodeW n L))

/-- **E43, exactly, over the width-dependent bundle.**  From `GuardIn20W`,
the separate `SupIn` hypothesis, the strong gate at `u` and the small gate at
`u + 34`, one run of the whole guard costs at most `800008 * (nL + 1)` steps
and leaves exactly `psiOK` in `outOK`.  In the clean word-RAM model of
`AssemblyP1/CleanRAMMachine.lean` this is worst-case `O(nL)` with the
explicit constant `800008`. -/
theorem e43_runsW {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs (e43CodeW n L) st t K ∧ K ≤ 800008 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0) := by
  have hrun0 := testL17_runs st
  have hmem0 : (execBlock testL17 st).mem = st.mem :=
    mem_execBlock_of_all testL17 st (by decide)
  have hN0 : regVal (execBlock testL17 st) 0 = n :=
    (AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves testL17 st 0 (by decide)).trans
      hbin.hN
  have hL0r : regVal (execBlock testL17 st) 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves testL17 st 1 (by decide)).trans
      hbin.hL
  have hbin0 : GuardIn20W (execBlock testL17 st) L n u B2 rb gb cb gBase qbase bndBase g rr :=
    GuardIn20W.of_mem_eq hbin hmem0 hN0 hL0r
  have hsup0 : SupIn (execBlock testL17 st) L n u B2 rb gb g rr :=
    SupIn.of_mem_eq hsup hmem0
      (AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves testL17 st 1 (by decide))
  have hval := testL17_val st
  by_cases h17 : L ≤ 17
  · have hone : regVal (execBlock testL17 st) rLt = 1 := by
      rw [hval, ite_eq_left (by rw [hbin.hL]; omega)]
    obtain ⟨t, K, hrun1, hK1, hout1⟩ :=
      smallCode_runsW hLa hn hL0 hL2 hu3 hu6 h17 hgate hgateS (execBlock testL17 st) g rr
        hB2def hbin0 hsup0 hCb1 hG6 hUw
    have hone' : ((execBlock testL17 st).get rLt).val = 1 := hone
    refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.yes (by rw [hone']; norm_num) hrun1),
      ?_, hout1⟩
    have hA : 1 ≤ n * L + 1 := by omega
    omega
  · have h18 : 18 ≤ L := by omega
    have hzero : regVal (execBlock testL17 st) rLt = 0 := by
      have hLb : regVal st 1 = L := hbin.hL
      rw [hval, ite_eq_right (by omega)]
    obtain ⟨t, K, hrun1, hK1, hout1⟩ :=
      bigCode_runsW hLa hn hL0 hL2 hu3 hu6 hgate (execBlock testL17 st) g rr
        hB2def hbin0 hsup0 hCb1 hUw h18
    refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.no hzero hrun1), ?_, hout1⟩
    have hA : 1 ≤ n * L + 1 := by omega
    omega

/-! ## 10. The E43 theorem at the concrete inhabited state -/

/-- **E43 at the inhabitant.**  For every admissible `n, L` with `L <= 17`,
every genome read and family of reads, the whole guard started at the
explicit state `guardState` (which satisfies `GuardIn20W` and `SupIn`,
`exists_guardIn20W_small`) computes `psiOK` in at most `800008 * (nL + 1)`
steps. -/
theorem e43_runsW_at {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (h17 : L ≤ 17)
    (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    (g : DNARead L) (rr : Fin n → DNARead L) :
    ∃ t K,
      Runs (e43CodeW n L)
        (AssemblyP1.Noisy5BLGuardRAM30.guardState n L u (2 * 56 ^ (L - 1))
          (AssemblyP1.Noisy5BLGuardRAM30.rbW n L u)
          (AssemblyP1.Noisy5BLGuardRAM30.gbW n L u) cbW (gBaseW n L u)
          (AssemblyP1.Noisy5BLGuardRAM30.qBaseW n L) 
          (AssemblyP1.Noisy5BLGuardRAM30.bndBaseW n L u) g rr) t K ∧
      K ≤ 800008 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  have hLa := layoutW_facts hF hL2
  have hB2 : 2 * 56 ^ (L - 1) < 2 ^ width n L :=
    AssemblyP1.Noisy5BLGuardRAM15.b2_lt_width hF.hW h17
  have hgateS : gateSmall L (u + 34) n = true :=
    AssemblyP1.Noisy5BLGuardRAM26.gateSmall_at_u34_of_gate hgate hL2
  have hUw : u + 34 < 2 ^ width n L := by
    have h34 : 34 ≤ Pw n L := le_trans (by norm_num) hF.h235
    have h1 : u + 34 ≤ Pw n L + Pw n L := Nat.add_le_add hF.huP h34
    exact lt_of_le_of_lt (le_trans h1 hLa.hPP) hLa.hPw2W
  have hG6 : 6 ≤ gBaseW n L u := by unfold gBaseW; omega
  have hCb1 : 1 < cbW := by unfold cbW; norm_num
  exact e43_runsW hLa hF.hn0 (by omega) hL2 hu3 hu6 hgate hgateS _ g rr rfl
    (AssemblyP1.Noisy5BLGuardRAM32.guardIn20W_at hF hL2)
    (AssemblyP1.Noisy5BLGuardRAM32.supIn_at hF hL2 hB2) hCb1 hG6 hUw

/-! ## 11. The old fixed-`SB` statements as wrappers -/

/-- The fixed-`SB` small branch statement (`Noisy5BLGuardRAM29`), kept as a
wrapper. -/
theorem smallCode_runs_fixed {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (h17 : L ≤ 17) (hgate : gate L u n = true)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : AssemblyP1.Noisy5BLGuardRAM19.GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : AssemblyP1.Noisy5BLGuardRAM20.GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase
      g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs AssemblyP1.Noisy5BLGuardRAM29.smallCode st t K ∧
      K ≤ 200600 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0) :=
  AssemblyP1.Noisy5BLGuardRAM29.smallCode_runs hn hL0 hL2 hu3 hu6 h17 hgate hgateS st g rr
    hB2def hin hbin hsup hCb1 hG6 hUw

/-- The fixed-`SB` E43 statement (`Noisy5BLGuardRAM31`), kept as a wrapper. -/
theorem e43_runs_fixed {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : AssemblyP1.Noisy5BLGuardRAM19.GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : AssemblyP1.Noisy5BLGuardRAM20.GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase
      g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs AssemblyP1.Noisy5BLGuardRAM31.e43Code st t K ∧
      K ≤ 800008 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0) :=
  AssemblyP1.Noisy5BLGuardRAM31.e43_runs hn hL0 hL2 hu3 hu6 hgate hgateS st g rr
    hB2def hin hbin hsup hCb1 hG6 hUw

end AssemblyP1.Noisy5BLGuardRAM34

