import AssemblyP1.Noisy5BLGuardRAM32

/-!
# Port of the assembled guard chain to the width-dependent scratch base
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

The q38 packet inhabited the width-dependent bundle (`GuardIn20W` plus
`SupIn` at `guardState`, `AssemblyP1/Noisy5BLGuardRAM32.lean`).  This module
starts the port of the `Runs` chain from the fixed scratch base `SB = 2^100`
to `SBw n L` (packet item (1) of q39):

* the setup blocks of the mid assembly (`qSetupW`, `vumSetupW`, `primSetupW`)
  and of the `(BND)` extension (`bndLdW`, `bndSetup20W`, `guardLdW`) are
  redefined at `SBw n L`, with their specs against `GuardInW`/`GuardIn20W`;
* `GuardInW.of_mem_eq` and `GuardInW.of_frame` transfer the bundle across a
  memory image and across the `(BND)` table build;
* `afterPrim_runsW`, `afterVum_runsW`, `afterQ_runsW`, `guardMid_runsW` port
  the mid assembly of `Noisy5BLGuardRAM19`;
* `tail_runsW`, `bndGuard_runsW` port the `(BND)` assembly of
  `Noisy5BLGuardRAM20`/`21`.

The old fixed-`SB` statements are untouched (they live in the earlier
modules), so no earlier endpoint breaks.  The rest of the chain (`lGuard`,
`(S)`, `bigCode`, `smallCode`, `e43_runs`) is not ported here.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM33

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM (CntMem AccMem ReadsFlat regVal_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem)
open AssemblyP1.Noisy5BLGuardRAM6 (memSafeCode_block QTabMem Runs.mem_eq)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM16 (memVal_congr)
open AssemblyP1.Noisy5BLGuardRAM19 (ldList ldList_length ldList_spec ldList_preserves
  gateSetup gateSetupCode gateSetup_length gateSetup_spec qVals vumVals primVals
  cellN cellU cellRb cellGb outOK
  gateCode_preserves gateCode_memSafe qCode6_preserves qCode6_memSafe
  vumCode_preserves_one vumCode_memSafe failCode succCode fail_runs fail_val succ_runs succ_val
  bPrim bUM bV bQ bGate)
open AssemblyP1.Noisy5BLGuardRAM20 (bndEqTest bndEqTest_length bndEqTest_runs bndEqTest_val
  memVal_frame mem_frame BndRegs bndStage_runs_frame)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw)
open AssemblyP1.Noisy5BLGuardRAM30 (GuardInW GuardIn20W LayoutW)
open AssemblyP1.Noisy5BLGuardRAM32 (SBw_add_lt_width)
open AssemblyP1.Noisy5BLGuardRAM8 (rBi)
open AssemblyP1.Noisy5BLGuardRAM18 (bit_eq_zero_of_eq_false bit_eq_one_of_eq_true)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum primOK vConjOK umConjOK
  qConjOK bndConjOK)
open AssemblyP1.Noisy5BLGuardPsi (GQ gate gate_eq_true_iff ceilLog2)
open AssemblyP1.ResearchQuestions (DNARead)

/-! ## 1. The setup blocks at `SBw n L` -/

/-- Before `(Q)`: `rBase := qbase` (the `SBw` analogue of `qSetup`). -/
def qSetupW (n L : ℕ) : List (Reg × ℕ) := [(10, SBw n L + 2)]

/-- Before `(V)`/`(UM)`: the `SBw` analogue of `vumSetup`. -/
def vumSetupW (n L : ℕ) : List (Reg × ℕ) :=
  [(2, SBw n L + 5), (10, SBw n L + 7), (15, SBw n L + 3), (16, SBw n L + 4),
   (17, SBw n L + 0)]

/-- Before primitivity: the `SBw` analogue of `primSetup`. -/
def primSetupW (n L : ℕ) : List (Reg × ℕ) := [(2, SBw n L + 1)]

theorem qSetupW_length (n L : ℕ) : (qSetupW n L).length = 1 := rfl
theorem vumSetupW_length (n L : ℕ) : (vumSetupW n L).length = 5 := rfl
theorem primSetupW_length (n L : ℕ) : (primSetupW n L).length = 1 := rfl

theorem qSetupW_spec {L n u qbase : ℕ} (hLa : LayoutW n L u) (st : State (width n L))
    (hQ : memVal st (SBw n L + 2) = qbase) :
    regVal (execBlock (ldList (qSetupW n L)) st) 10 = qbase ∧
      (execBlock (ldList (qSetupW n L)) st).mem = st.mem := by
  have h := ldList_spec st (qSetupW n L) (qVals qbase) (by simp [qSetupW]) (by simp [qSetupW]; decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [qSetupW, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hr
      obtain ⟨_, rfl⟩ := hr
      exact SBw_add_lt_width hLa (by norm_num))
    (by
      intro r a hr
      simp only [qSetupW, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hQ]
      rfl)
  refine ⟨?_, h.2⟩
  have h1 := h.1 10 (SBw n L + 2) (by simp [qSetupW])
  rwa [show qVals qbase 10 = qbase from rfl] at h1

theorem vumSetupW_spec {L n u cb : ℕ} (hLa : LayoutW n L u) (st : State (width n L))
    (hU2 : memVal st (SBw n L + 5) = u + 2) (hOne : memVal st (SBw n L + 7) = 1)
    (hNL4 : memVal st (SBw n L + 3) = n * L + 4)
    (hNL8 : memVal st (SBw n L + 4) = n * L + 8)
    (hCb : memVal st (SBw n L + 0) = cb) :
    regVal (execBlock (ldList (vumSetupW n L)) st) 2 = u + 2 ∧
      regVal (execBlock (ldList (vumSetupW n L)) st) 10 = 1 ∧
      regVal (execBlock (ldList (vumSetupW n L)) st) 15 = n * L + 4 ∧
      regVal (execBlock (ldList (vumSetupW n L)) st) 16 = n * L + 8 ∧
      regVal (execBlock (ldList (vumSetupW n L)) st) 17 = cb ∧
      (execBlock (ldList (vumSetupW n L)) st).mem = st.mem := by
  have h := ldList_spec st (vumSetupW n L) (vumVals u (n * L) cb) (by simp [vumSetupW]) (by simp [vumSetupW]; decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [vumSetupW, List.mem_cons, Prod.mk.injEq, or_false,
        List.not_mem_nil] at hr
      rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      all_goals exact SBw_add_lt_width hLa (by norm_num))
    (by
      intro r a hr
      simp only [vumSetupW, List.mem_cons, Prod.mk.injEq, or_false,
        List.not_mem_nil] at hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hU2]; rfl
      · rw [hOne]; rfl
      · rw [hNL4]; rfl
      · rw [hNL8]; rfl
      · rw [hCb]; rfl)
  exact ⟨h.1 2 (SBw n L + 5) (by simp [vumSetupW]),
    h.1 10 (SBw n L + 7) (by simp [vumSetupW]),
    h.1 15 (SBw n L + 3) (by simp [vumSetupW]),
    h.1 16 (SBw n L + 4) (by simp [vumSetupW]),
    h.1 17 (SBw n L + 0) (by simp [vumSetupW]),
    h.2⟩

theorem primSetupW_spec {L n u gBase : ℕ} (hLa : LayoutW n L u) (st : State (width n L))
    (hG : memVal st (SBw n L + 1) = gBase) :
    regVal (execBlock (ldList (primSetupW n L)) st) 2 = gBase ∧
      (execBlock (ldList (primSetupW n L)) st).mem = st.mem := by
  have h := ldList_spec st (primSetupW n L) (primVals gBase) (by simp [primSetupW]) (by simp [primSetupW]; decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [primSetupW, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hr
      obtain ⟨_, rfl⟩ := hr
      exact SBw_add_lt_width hLa (by norm_num))
    (by
      intro r a hr
      simp only [primSetupW, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hG]
      rfl)
  refine ⟨?_, h.2⟩
  have h1 := h.1 2 (SBw n L + 1) (by simp [primSetupW])
  rwa [show primVals gBase 2 = gBase from rfl] at h1

/-! ## 2. The `(BND)` setup and the guard reload at `SBw n L` -/

/-- The `(BND)` setup loads at `SBw n L`. -/
def bndLdW (n L : ℕ) : List (Reg × ℕ) :=
  [(0, cellN), (1, SBw n L + 16), (2, SBw n L + 15), (3, SBw n L + 14),
   (8, SBw n L + 9), (9, SBw n L + 10), (23, SBw n L + 8), (24, cellRb),
   (25, cellGb), (29, SBw n L + 11), (7, SBw n L + 12), (31, cellU),
   (28, SBw n L + 14), (26, SBw n L + 8), (27, SBw n L + 13)]

/-- The `(BND)` setup at `SBw n L`: the loads, then `rBi := rTmp`. -/
def bndSetup20W (n L : ℕ) : List Instr := ldList (bndLdW n L) ++ [.mov rBi 7]

theorem bndLdW_length (n L : ℕ) : (bndLdW n L).length = 15 := rfl
theorem bndSetup20W_length (n L : ℕ) : (bndSetup20W n L).length = 31 := rfl

/-- The values loaded by the `(BND)` setup at `SBw n L`. -/
def bndValsW (n L u base rb gb : ℕ) : Reg → ℕ :=
  fun r => match ([((0 : Reg), n), (1, L), (2, 1), (3, 0), (8, 3481 * L),
    (9, 59 * L), (23, base), (24, rb), (25, gb),
    (29, AssemblyP1.Noisy5BLGuardRAM7.bT L u), (7, AssemblyP1.Noisy5BLGuardRAM7.bDen n L),
    (31, u), (28, 0), (26, base), (27, AssemblyP1.Noisy5BLGuardRAM7.GB L)] :
      List (Reg × ℕ)).find? (fun p => p.1 = r) with
    | some p => p.2
    | none => 0

/-- The setup block, split into the load part and the final move. -/
theorem bndSetup20W_split {w : ℕ} (st : State w) (n L : ℕ) :
    execBlock (bndSetup20W n L) st =
      (Instr.mov rBi 7).exec (execBlock (ldList (bndLdW n L)) st) := by
  have h := AssemblyP1.Noisy5BLGuardRAM6.execBlock_append (ldList (bndLdW n L)) [.mov rBi 7] st
  simp only [bndSetup20W, execBlock, List.foldl_cons, List.foldl_nil] at h ⊢
  exact h

/-- A register different from `rBi` is not touched by the final move. -/
theorem bndSetup20W_reg {w : ℕ} (st : State w) (n L : ℕ) {q : Reg} (hq : q ≠ rBi) :
    regVal (execBlock (bndSetup20W n L) st) q =
      regVal (execBlock (ldList (bndLdW n L)) st) q := by
  rw [bndSetup20W_split]
  exact AssemblyP1.CleanRAMSparseAccum.at_put_other _ rBi q _ hq

/-- **The `(BND)` setup at `SBw n L`.** -/
theorem bndSetup20W_spec {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (st : State (width n L)) (g : DNARead L)
    (rr : Fin n → DNARead L) (hin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) :
    BndRegs (execBlock (bndSetup20W n L) st) n L u bndBase rb gb ∧
      (execBlock (bndSetup20W n L) st).mem = st.mem := by
  have h := ldList_spec st (bndLdW n L) (bndValsW n L u bndBase rb gb) (by simp [bndLdW]) (by simp [bndLdW]; decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [bndLdW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact lt_pow_width (by norm_num)
      · exact SBw_add_lt_width hLa (by norm_num)
      · exact SBw_add_lt_width hLa (by norm_num)
      · exact SBw_add_lt_width hLa (by norm_num)
      · exact SBw_add_lt_width hLa (by norm_num)
      · exact SBw_add_lt_width hLa (by norm_num)
      · exact SBw_add_lt_width hLa (by norm_num)
      · exact lt_pow_width (by norm_num)
      · exact lt_pow_width (by norm_num)
      · exact SBw_add_lt_width hLa (by norm_num)
      · exact SBw_add_lt_width hLa (by norm_num)
      · exact lt_pow_width (by norm_num)
      · exact SBw_add_lt_width hLa (by norm_num)
      · exact SBw_add_lt_width hLa (by norm_num)
      · exact SBw_add_lt_width hLa (by norm_num))
    (by
      intro r a hr
      simp only [bndLdW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
      · rw [hin.hMem0]; rfl
      · rw [hin.hMemL]; rfl
      · rw [hin.hOnev]; rfl
      · rw [hin.hZero]; rfl
      · rw [hin.hC0v]; rfl
      · rw [hin.hL59v]; rfl
      · rw [hin.hBndBase]; rfl
      · rw [hin.hMemRb]; rfl
      · rw [hin.hMemGb]; rfl
      · rw [hin.hBTv]; rfl
      · rw [hin.hBDenv]; rfl
      · rw [hin.hU]; rfl
      · rw [hin.hZero]; rfl
      · rw [hin.hBndBase]; rfl
      · rw [hin.hGBv]; rfl)
  have hmem : (execBlock (bndSetup20W n L) st).mem = st.mem := by
    rw [bndSetup20W_split]
    exact funext (fun a => AssemblyP1.Noisy5BLGuardRAM.mem_put _ rBi _ a) |>.trans h.2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hmem⟩
  · rw [bndSetup20W_reg st n L (by decide)]; exact h.1 0 0 (by simp [bndLdW])
  · rw [bndSetup20W_reg st n L (by decide)]; exact h.1 1 (SBw n L + 16) (by simp [bndLdW])
  · rw [bndSetup20W_reg st n L (by decide)]; exact h.1 2 (SBw n L + 15) (by simp [bndLdW])
  · rw [bndSetup20W_reg st n L (by decide)]; exact h.1 3 (SBw n L + 14) (by simp [bndLdW])
  · rw [bndSetup20W_reg st n L (by decide)]; exact h.1 8 (SBw n L + 9) (by simp [bndLdW])
  · rw [bndSetup20W_reg st n L (by decide)]; exact h.1 9 (SBw n L + 10) (by simp [bndLdW])
  · rw [bndSetup20W_reg st n L (by decide)]; exact h.1 23 (SBw n L + 8) (by simp [bndLdW])
  · rw [bndSetup20W_reg st n L (by decide)]; exact h.1 24 3 (by simp [bndLdW])
  · rw [bndSetup20W_reg st n L (by decide)]; exact h.1 25 4 (by simp [bndLdW])
  · rw [bndSetup20W_reg st n L (by decide)]; exact h.1 29 (SBw n L + 11) (by simp [bndLdW])
  · rw [bndSetup20W_split]
    show regVal ((execBlock (ldList (bndLdW n L)) st).put rBi
      ((execBlock (ldList (bndLdW n L)) st).get 7)) rBi = _
    rw [AssemblyP1.CleanRAMSparseAccum.at_put_same]
    exact h.1 7 (SBw n L + 12) (by simp [bndLdW])
  · rw [bndSetup20W_reg st n L (by decide)]; exact h.1 31 1 (by simp [bndLdW])
  · rw [bndSetup20W_reg st n L (by decide)]; exact h.1 28 (SBw n L + 14) (by simp [bndLdW])
  · rw [bndSetup20W_reg st n L (by decide)]; exact h.1 26 (SBw n L + 8) (by simp [bndLdW])
  · rw [bndSetup20W_reg st n L (by decide)]; exact h.1 27 (SBw n L + 13) (by simp [bndLdW])

/-- The guard reload at `SBw n L`: restore the registers `0` and `1` from the
scratch cells after the table build. -/
def guardLdW (n L : ℕ) : List (Reg × ℕ) := [(0, cellN), (1, SBw n L + 16)]

theorem guardLdW_length (n L : ℕ) : (guardLdW n L).length = 2 := rfl

theorem guardLdW_spec {L n u : ℕ} (hLa : LayoutW n L u) (st : State (width n L))
    (h0 : memVal st cellN = n) (h1 : memVal st (SBw n L + 16) = L) :
    regVal (execBlock (ldList (guardLdW n L)) st) 0 = n ∧
      regVal (execBlock (ldList (guardLdW n L)) st) 1 = L ∧
      (execBlock (ldList (guardLdW n L)) st).mem = st.mem := by
  have h := ldList_spec st (guardLdW n L) (fun r => if r = 0 then n else L)
    (by simp [guardLdW]) (by simp [guardLdW]; decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [guardLdW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact lt_pow_width (by norm_num)
      · exact SBw_add_lt_width hLa (by norm_num))
    (by
      intro r a hr
      simp only [guardLdW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h0]; rfl
      · rw [h1]; rfl)
  refine ⟨?_, ?_, h.2⟩
  · exact (h.1 0 cellN (by simp [guardLdW])).trans (by simp)
  · exact (h.1 1 (SBw n L + 16) (by simp [guardLdW])).trans (by simp)

/-! ## 3. `GuardInW` across a memory image and across the table build -/

/-- `GuardInW` is determined by the memory image plus the two register values. -/
theorem GuardInW.of_mem_eq {L n u B2 rb gb cb gBase qbase : ℕ}
    {st t : State (width n L)} {g : DNARead L} {rr : Fin n → DNARead L}
    (hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr) (hmem : t.mem = st.mem)
    (hN : regVal t 0 = n) (hL : regVal t 1 = L) :
    GuardInW t L n u B2 rb gb cb gBase qbase g rr := by
  refine ⟨hN, hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [AssemblyP1.Noisy5BLGuardRAM15.memVal_def, hmem]; exact hin.hU
  · rw [AssemblyP1.Noisy5BLGuardRAM15.memVal_def, hmem]; exact hin.hCb
  · rw [AssemblyP1.Noisy5BLGuardRAM15.memVal_def, hmem]; exact hin.hGBase
  · rw [AssemblyP1.Noisy5BLGuardRAM15.memVal_def, hmem]; exact hin.hQBase
  · rw [AssemblyP1.Noisy5BLGuardRAM15.memVal_def, hmem]; exact hin.hNL4
  · rw [AssemblyP1.Noisy5BLGuardRAM15.memVal_def, hmem]; exact hin.hNL8
  · rw [AssemblyP1.Noisy5BLGuardRAM15.memVal_def, hmem]; exact hin.hU2
  · rw [AssemblyP1.Noisy5BLGuardRAM15.memVal_def, hmem]; exact hin.hOne
  · intro a b; rw [hmem]; exact hin.hReads a b
  · intro j; rw [hmem]; exact hin.hGenome j
  · intro j; rw [hmem]; exact hin.hGMem j
  · intro a; rw [hmem]; exact hin.hCnt a
  · obtain ⟨h1, h2⟩ := hin.hAcc
    exact ⟨fun a => by rw [hmem]; exact h1 a, fun a => by rw [hmem]; exact h2 a⟩
  · intro j; rw [hmem]; exact hin.hQTab j
  · exact hin.hCb4
  · exact hin.hQw
  · exact hin.hGw

/-- `GuardInW` transfers across a table write that avoids all its regions. -/
theorem GuardInW.of_frame {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    {st t : State (width n L)} {g : DNARead L} {rr : Fin n → DNARead L}
    (hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr)
    (hfr : ∀ a : ℕ, a < 2 ^ width n L →
      (∀ j : Fin (AssemblyP1.Noisy5BLGuardRAM7.GB L),
        a ≠ bndBase + 2 * j.val ∧ a ≠ bndBase + 2 * j.val + 1) →
      t.mem (encode (width n L) a) = st.mem (encode (width n L) a))
    (hLow : 17 ≤ bndBase) (hSB : SBw n L + 32 ≤ bndBase)
    (hBndW : bndBase + 2 * AssemblyP1.Noisy5BLGuardRAM7.GB L < 2 ^ width n L)
    (hDisjR : bndBase + 2 * AssemblyP1.Noisy5BLGuardRAM7.GB L ≤ rb)
    (hDisjG : rb + n * L ≤ gb)
    (hRbW : rb + n * L + L < 2 ^ width n L) (hGbW : gb + L ≤ 2 ^ width n L)
    (hGw : gBase + 2 * L < 2 ^ width n L)
    (hCbOut : cb + 4 ≤ bndBase ∨ bndBase + 2 * AssemblyP1.Noisy5BLGuardRAM7.GB L ≤ cb)
    (hAcc4Out : n * L + 8 ≤ bndBase ∨
      bndBase + 2 * AssemblyP1.Noisy5BLGuardRAM7.GB L ≤ n * L + 4)
    (hAcc8Out : n * L + 12 ≤ bndBase ∨
      bndBase + 2 * AssemblyP1.Noisy5BLGuardRAM7.GB L ≤ n * L + 8)
    (hAccW : n * L + 12 < 2 ^ width n L)
    (hQOut : qbase + 9 * AssemblyP1.Noisy5BLGuardPsi.GQ u ≤ bndBase ∨
      bndBase + 2 * AssemblyP1.Noisy5BLGuardRAM7.GB L ≤ qbase)
    (hQw : qbase + 9 * AssemblyP1.Noisy5BLGuardPsi.GQ u < 2 ^ width n L)
    (hGBaseOut : gBase + 2 * L ≤ bndBase ∨
      bndBase + 2 * AssemblyP1.Noisy5BLGuardRAM7.GB L ≤ gBase)
    (hN : regVal t 0 = n) (hL : regVal t 1 = L) :
    GuardInW t L n u B2 rb gb cb gBase qbase g rr := by
  have hcell : ∀ a : ℕ, a < 17 → a < 2 ^ width n L := fun a ha => lt_pow_width (by omega)
  have hSBcell : ∀ k : ℕ, k < 32 → SBw n L + k < 2 ^ width n L :=
    fun k hk => by omega
  have hlow : ∀ a : ℕ, a < 17 → a < bndBase ∨
      bndBase + 2 * AssemblyP1.Noisy5BLGuardRAM7.GB L ≤ a :=
    fun a ha => Or.inl (by have := hLow; omega)
  refine ⟨hN, hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [memVal_frame hfr (hcell 1 (by norm_num)) (hlow 1 (by norm_num))]
    exact hin.hU
  · rw [memVal_frame hfr (hSBcell 0 (by norm_num)) (Or.inl (by omega))]
    exact hin.hCb
  · rw [memVal_frame hfr (hSBcell 1 (by norm_num)) (Or.inl (by omega))]
    exact hin.hGBase
  · rw [memVal_frame hfr (hSBcell 2 (by norm_num)) (Or.inl (by omega))]
    exact hin.hQBase
  · rw [memVal_frame hfr (hSBcell 3 (by norm_num)) (Or.inl (by omega))]
    exact hin.hNL4
  · rw [memVal_frame hfr (hSBcell 4 (by norm_num)) (Or.inl (by omega))]
    exact hin.hNL8
  · rw [memVal_frame hfr (hSBcell 5 (by norm_num)) (Or.inl (by omega))]
    exact hin.hU2
  · rw [memVal_frame hfr (hSBcell 7 (by norm_num)) (Or.inl (by omega))]
    exact hin.hOne
  · intro a b
    have hlt : rb + a.val * L + b.val < 2 ^ width n L := by
      have h1 : a.val * L + b.val < n * L := by
        have h2 : a.val * L + b.val < (a.val + 1) * L := by
          rw [Nat.add_mul, one_mul]; omega
        have h3 : a.val + 1 ≤ n := by have := a.isLt; omega
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right L h3)
      omega
    have hout : rb + a.val * L + b.val < bndBase ∨
        bndBase + 2 * AssemblyP1.Noisy5BLGuardRAM7.GB L ≤ rb + a.val * L + b.val :=
      Or.inr (by have := a.isLt; have := b.isLt; omega)
    rw [mem_frame hfr hlt hout]
    exact hin.hReads a b
  · intro j
    have hout : gb + j.val < bndBase ∨
        bndBase + 2 * AssemblyP1.Noisy5BLGuardRAM7.GB L ≤ gb + j.val :=
      Or.inr (by have := j.isLt; omega)
    rw [mem_frame hfr (by have := j.isLt; omega) hout]
    exact hin.hGenome j
  · intro j
    have hout : gBase + j.val < bndBase ∨
        bndBase + 2 * AssemblyP1.Noisy5BLGuardRAM7.GB L ≤ gBase + j.val := by
      rcases hGBaseOut with h | h
      · exact Or.inl (by have := j.isLt; omega)
      · exact Or.inr (by have := j.isLt; omega)
    rw [mem_frame hfr (by have := j.isLt; omega) hout]
    exact hin.hGMem j
  · intro a
    have hout : cb + a.val < bndBase ∨
        bndBase + 2 * AssemblyP1.Noisy5BLGuardRAM7.GB L ≤ cb + a.val := by
      rcases hCbOut with h | h
      · exact Or.inl (by have := a.isLt; omega)
      · exact Or.inr (by have := a.isLt; omega)
    rw [mem_frame hfr (by have := a.isLt; have := hin.hCb4; omega) hout]
    exact hin.hCnt a
  · obtain ⟨h1, h2⟩ := hin.hAcc
    constructor
    · intro a
      have hout : n * L + 4 + a.val < bndBase ∨
          bndBase + 2 * AssemblyP1.Noisy5BLGuardRAM7.GB L ≤ n * L + 4 + a.val := by
        rcases hAcc4Out with h | h
        · exact Or.inl (by have := a.isLt; omega)
        · exact Or.inr (by have := a.isLt; omega)
      rw [mem_frame hfr (by have := a.isLt; omega) hout]
      exact h1 a
    · intro a
      have hout : n * L + 8 + a.val < bndBase ∨
          bndBase + 2 * AssemblyP1.Noisy5BLGuardRAM7.GB L ≤ n * L + 8 + a.val := by
        rcases hAcc8Out with h | h
        · exact Or.inl (by have := a.isLt; omega)
        · exact Or.inr (by have := a.isLt; omega)
      rw [mem_frame hfr (by have := a.isLt; omega) hout]
      exact h2 a
  · intro j
    obtain ⟨h0, h1, h2⟩ := hin.hQTab j
    have hj := j.isLt
    have hQ1 : qbase + 9 * j.val < qbase + 9 * AssemblyP1.Noisy5BLGuardPsi.GQ u := by
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_frame hfr (by omega) (by
        rcases hQOut with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))]
      exact h0
    · intro a
      rw [mem_frame hfr (by omega) (by
        rcases hQOut with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))]
      exact h1 a
    · intro a
      rw [mem_frame hfr (by omega) (by
        rcases hQOut with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))]
      exact h2 a
  · exact hin.hCb4
  · exact hin.hQw
  · exact hin.hGw

/-! ## 4. The mid assembly at `SBw n L` -/

/-- The `(Q)` setup at `SBw n L` as an instruction list. -/
def qSetupWCode (n L : ℕ) : List Instr := ldList (qSetupW n L)
/-- The `(V)`/`(UM)` setup at `SBw n L` as an instruction list. -/
def vumSetupWCode (n L : ℕ) : List Instr := ldList (vumSetupW n L)
/-- The primitivity setup at `SBw n L` as an instruction list. -/
def primSetupWCode (n L : ℕ) : List Instr := ldList (primSetupW n L)

/-- Run primitivity and its branch, at `SBw n L`. -/
def afterPrimW (n L : ℕ) : Code :=
  .seq (block (primSetupWCode n L))
    (.seq AssemblyP1.Noisy5BLGuardRAM3.primCode bPrim)

/-- Branch on the `(UM)` bit, at `SBw n L`. -/
def bUMW (n L : ℕ) : Code := .branch AssemblyP1.Noisy5BLGuardRAM19.uOKU (afterPrimW n L) failCode

/-- Branch on the `(V)` bit, at `SBw n L`. -/
def bVW (n L : ℕ) : Code := .branch AssemblyP1.Noisy5BLGuardRAM19.vOK (bUMW n L) failCode

/-- Run `(V)`/`(UM)` and its branches, at `SBw n L`. -/
def afterVumW (n L : ℕ) : Code :=
  .seq (block (vumSetupWCode n L)) (.seq AssemblyP1.Noisy5BLGuardRAM2.vumCode (bVW n L))

/-- Branch on the `(Q)` bit, at `SBw n L`. -/
def bQW (n L : ℕ) : Code := .branch AssemblyP1.Noisy5BLGuardRAM19.qOK (afterVumW n L) failCode

/-- Run `(Q)` and its branch, at `SBw n L`. -/
def afterQW (n L : ℕ) : Code :=
  .seq (block (qSetupWCode n L)) (.seq AssemblyP1.Noisy5BLGuardRAM6.qCode6 (bQW n L))

/-- Branch on the gate bit, at `SBw n L`. -/
def bGateW (n L : ℕ) : Code := .branch AssemblyP1.Noisy5BLGuardRAM19.gOK (afterQW n L) failCode

/-- The assembled guard fragment at `SBw n L`. -/
def guardMidCodeW (n L : ℕ) : Code :=
  .seq (block gateSetupCode) (.seq AssemblyP1.Noisy5BLGuardRAM4.gateCode (bGateW n L))

theorem afterPrim_runsW {L n u : ℕ} (hLa : LayoutW n L u) (hL : 2 ≤ L) (hn : 1 ≤ n)
    (st : State (width n L)) (g : DNARead L) (gBase : ℕ)
    (hLr : regVal st 1 = L) (hGBase : memVal st (SBw n L + 1) = gBase)
    (hGw : gBase + 2 * L < 2 ^ width n L) (hGmem : GMem st gBase g) :
    ∃ t K, Runs (afterPrimW n L) st t K ∧ K ≤ 64 * (n * L) + 200 ∧
      regVal t outOK = (if primOK g then 1 else 0) := by
  obtain ⟨h2, hmem⟩ := primSetupW_spec hLa st hGBase
  have hrunS : Runs (block (ldList (primSetupW n L))) st
      (execBlock (ldList (primSetupW n L)) st) 5 := by
    have h := AssemblyP1.CleanRAMMachine.block_runs (ldList (primSetupW n L)) st
    rw [show 2 * (ldList (primSetupW n L)).length + 1 = 5 by
      rw [ldList_length, primSetupW_length]] at h
    exact h
  have hL1 : regVal (execBlock (ldList (primSetupW n L)) st) 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunS
      (ldList_preserves (primSetupW n L) (r := 1) (by decide)
        (by simp [primSetupW]))).trans hLr
  have hGmem1 : GMem (execBlock (ldList (primSetupW n L)) st) gBase g := by
    intro j
    rw [hmem]
    exact hGmem j
  obtain ⟨t1, K1, hrun1, hOK1, hK1⟩ :=
    AssemblyP1.Noisy5BLGuardRAM3.primCode_runs
      (execBlock (ldList (primSetupW n L)) st) g gBase hn hL hL1 h2 hGw hGmem1
  have hK1le : K1 ≤ 64 * (n * L) + 64 := hK1
  cases hp : primOK g with
  | false =>
    have hOK0 : (t1.get AssemblyP1.Noisy5BLGuardRAM19.pOK).val = 0 :=
      hOK1.trans (AssemblyP1.Noisy5BLGuardRAM18.bit_eq_zero_of_eq_false hp)
    have hrunB : Runs bPrim t1 (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hOK0 (fail_runs t1)
    refine ⟨_, _, Runs.seq hrunS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [fail_val]
    simp
  | true =>
    have hOK1v : (t1.get AssemblyP1.Noisy5BLGuardRAM19.pOK).val = 1 :=
      hOK1.trans (AssemblyP1.Noisy5BLGuardRAM18.bit_eq_one_of_eq_true hp)
    have hrunB : Runs bPrim t1 (execBlock [Instr.imm outOK 1] t1) (1 + 3) :=
      Runs.yes (by rw [hOK1v]; norm_num) (succ_runs t1)
    refine ⟨_, _, Runs.seq hrunS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [succ_val]
    simp

theorem afterVum_runsW {L n u : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L)
    (hL2 : 2 ≤ L) (hu : 3 ≤ u)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb gBase : ℕ)
    (hgate : AssemblyP1.Noisy5BLGuardPsi.gate L u n = true)
    (hN : regVal st 0 = n) (hLr : regVal st 1 = L)
    (hU2 : memVal st (SBw n L + 5) = u + 2) (hOne : memVal st (SBw n L + 7) = 1)
    (hNL4 : memVal st (SBw n L + 3) = n * L + 4)
    (hNL8 : memVal st (SBw n L + 4) = n * L + 8)
    (hCb : memVal st (SBw n L + 0) = cb) (hcb4 : cb + 4 ≤ 2 ^ width n L)
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hGBase : memVal st (SBw n L + 1) = gBase) (hGw : gBase + 2 * L < 2 ^ width n L)
    (hGmem : GMem st gBase g) :
    ∃ t K, Runs (afterVumW n L) st t K ∧ K ≤ 64 * (n * L) + 800 ∧
      regVal t outOK = (if (vConjOK hn (u + 2) g rr && umConjOK hn hL0 u g rr &&
        primOK g) then 1 else 0) := by
  obtain ⟨hV2, hOne', hSumB, hSqB, hCntG, hmem⟩ :=
    vumSetupW_spec hLa st hU2 hOne hNL4 hNL8 hCb
  have hrunVS : Runs (block (ldList (vumSetupW n L))) st
      (execBlock (ldList (vumSetupW n L)) st) 21 := by
    have h := AssemblyP1.CleanRAMMachine.block_runs (ldList (vumSetupW n L)) st
    rw [show 2 * (ldList (vumSetupW n L)).length + 1 = 21 by
      rw [ldList_length, vumSetupW_length]] at h
    exact h
  have hN1 : regVal (execBlock (ldList (vumSetupW n L)) st) 0 = n :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunVS
      (ldList_preserves (vumSetupW n L) (r := 0) (by decide)
        (by simp [vumSetupW]))).trans hN
  have hL1 : regVal (execBlock (ldList (vumSetupW n L)) st) 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunVS
      (ldList_preserves (vumSetupW n L) (r := 1) (by decide)
        (by simp [vumSetupW]))).trans hLr
  have hCnt1 : CntMem (execBlock (ldList (vumSetupW n L)) st) cb
      (fun a => readCount g a) := by
    intro a
    unfold CntMem at hCnt
    rw [hmem]
    exact hCnt a
  have hAcc1 : AccMem (execBlock (ldList (vumSetupW n L)) st) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨hA1, hA2⟩ := hAcc
    exact ⟨fun a => by rw [hmem]; exact hA1 a, fun a => by rw [hmem]; exact hA2 a⟩
  obtain ⟨t1, hrun1, hOKV, hOKU, hK1⟩ :=
    AssemblyP1.Noisy5BLGuardRAM2.vumCode_runs (execBlock (ldList (vumSetupW n L)) st)
      g rr cb hn hL2 hu hgate hN1 hL1 hV2 hOne' hSumB hSqB hCntG hcb4 hCnt1 hAcc1
  have hmemV : t1.mem = st.mem :=
    ((AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun1 vumCode_memSafe).trans hmem)
  have hL1' : regVal t1 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1 vumCode_preserves_one).trans hL1
  have hGmem1 : GMem t1 gBase g := by
    intro j
    rw [hmemV]
    exact hGmem j
  have hGBase1 : memVal t1 (SBw n L + 1) = gBase := (memVal_congr (a := SBw n L + 1) hmemV).trans hGBase
  cases hv : vConjOK hn (u + 2) g rr with
  | false =>
    have hV0 : (t1.get AssemblyP1.Noisy5BLGuardRAM19.vOK).val = 0 :=
      hOKV.trans (AssemblyP1.Noisy5BLGuardRAM18.bit_eq_zero_of_eq_false hv)
    have hrunB : Runs (bVW n L) t1 (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hV0 (fail_runs t1)
    refine ⟨_, _, Runs.seq hrunVS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [fail_val]
    simp
  | true =>
    have hV1 : (t1.get AssemblyP1.Noisy5BLGuardRAM19.vOK).val = 1 :=
      hOKV.trans (AssemblyP1.Noisy5BLGuardRAM18.bit_eq_one_of_eq_true hv)
    cases hu' : umConjOK hn hL0 u g rr with
    | false =>
      have hU0 : (t1.get AssemblyP1.Noisy5BLGuardRAM19.uOKU).val = 0 :=
        hOKU.trans (AssemblyP1.Noisy5BLGuardRAM18.bit_eq_zero_of_eq_false hu')
      have hrunB : Runs (bVW n L) t1 (execBlock [Instr.imm outOK 0] t1) (1 + (1 + 3)) :=
        Runs.yes (by rw [hV1]; norm_num) (Runs.no hU0 (fail_runs t1))
      refine ⟨_, _, Runs.seq hrunVS (Runs.seq hrun1 hrunB), by omega, ?_⟩
      rw [fail_val]
      simp
    | true =>
      have hU1 : (t1.get AssemblyP1.Noisy5BLGuardRAM19.uOKU).val = 1 :=
        hOKU.trans (AssemblyP1.Noisy5BLGuardRAM18.bit_eq_one_of_eq_true hu')
      obtain ⟨t2, K2, hrun2, hK2, hout2⟩ :=
        afterPrim_runsW hLa hL2 (by omega) t1 g gBase hL1' hGBase1 hGw hGmem1
      have hrunB : Runs (bVW n L) t1 t2 (1 + (1 + K2)) :=
        Runs.yes (by rw [hV1]; norm_num)
          (Runs.yes (by rw [hU1]; norm_num) hrun2)
      refine ⟨_, _, Runs.seq hrunVS (Runs.seq hrun1 hrunB), by omega, ?_⟩
      rw [hout2]
      simp

theorem afterQ_runsW {L n u : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L)
    (hL2 : 2 ≤ L) (hu : 6 ≤ u)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb gBase qbase : ℕ)
    (hgate : AssemblyP1.Noisy5BLGuardPsi.gate L u n = true)
    (hN : regVal st 0 = n) (hLr : regVal st 1 = L) (hU : regVal st 2 = u)
    (hQBase : memVal st (SBw n L + 2) = qbase)
    (hQw : qbase + 9 * AssemblyP1.Noisy5BLGuardPsi.GQ u < 2 ^ width n L)
    (hQTab : QTabMem st qbase n L u rr)
    (hU2 : memVal st (SBw n L + 5) = u + 2) (hOne : memVal st (SBw n L + 7) = 1)
    (hNL4 : memVal st (SBw n L + 3) = n * L + 4)
    (hNL8 : memVal st (SBw n L + 4) = n * L + 8)
    (hCb : memVal st (SBw n L + 0) = cb) (hcb4 : cb + 4 ≤ 2 ^ width n L)
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hGBase : memVal st (SBw n L + 1) = gBase) (hGw : gBase + 2 * L < 2 ^ width n L)
    (hGmem : GMem st gBase g) :
    ∃ t K, Runs (afterQW n L) st t K ∧ K ≤ 3400 * (n * L) + 4000 ∧
      regVal t outOK = (if (qConjOK hn u rr && vConjOK hn (u + 2) g rr &&
        umConjOK hn hL0 u g rr && primOK g) then 1 else 0) := by
  obtain ⟨hBase, hmem⟩ := qSetupW_spec hLa st hQBase
  have hrunQS : Runs (block (ldList (qSetupW n L))) st
      (execBlock (ldList (qSetupW n L)) st) 5 := by
    have h := AssemblyP1.CleanRAMMachine.block_runs (ldList (qSetupW n L)) st
    rw [show 2 * (ldList (qSetupW n L)).length + 1 = 5 by
      rw [ldList_length, qSetupW_length]] at h
    exact h
  have hN1 : regVal (execBlock (ldList (qSetupW n L)) st) 0 = n :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunQS
      (ldList_preserves (qSetupW n L) (r := 0) (by decide)
        (by simp [qSetupW]))).trans hN
  have hL1 : regVal (execBlock (ldList (qSetupW n L)) st) 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunQS
      (ldList_preserves (qSetupW n L) (r := 1) (by decide)
        (by simp [qSetupW]))).trans hLr
  have hU1 : regVal (execBlock (ldList (qSetupW n L)) st) 2 = u :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunQS
      (ldList_preserves (qSetupW n L) (r := 2) (by decide)
        (by simp [qSetupW]))).trans hU
  have hQTab1 : QTabMem (execBlock (ldList (qSetupW n L)) st) qbase n L u rr := by
    intro j
    unfold QTabMem at hQTab
    rw [hmem]
    exact hQTab j
  obtain ⟨t1, K1, hrun1, hOK1, hK1, hK1le⟩ :=
    AssemblyP1.Noisy5BLGuardRAM6.qCode_runs (execBlock (ldList (qSetupW n L)) st) rr
      hgate hL2 (by omega) hn hN1 hL1 hU1 hBase hQw hQTab1
  have hN1' : regVal t1 0 = n :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1
      (qCode6_preserves (r := 0) (by decide))).trans hN1
  have hL1' : regVal t1 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1
      (qCode6_preserves (r := 1) (by decide))).trans hL1
  have hmemQ : t1.mem = st.mem :=
    (AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun1 qCode6_memSafe).trans hmem
  cases hq : qConjOK hn u rr with
  | false =>
    have hQ0 : (t1.get AssemblyP1.Noisy5BLGuardRAM19.qOK).val = 0 :=
      hOK1.trans (AssemblyP1.Noisy5BLGuardRAM18.bit_eq_zero_of_eq_false hq)
    have hrunB : Runs (bQW n L) t1 (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hQ0 (fail_runs t1)
    refine ⟨_, _, Runs.seq hrunQS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [fail_val]
    simp
  | true =>
    have hQ1 : (t1.get AssemblyP1.Noisy5BLGuardRAM19.qOK).val = 1 :=
      hOK1.trans (AssemblyP1.Noisy5BLGuardRAM18.bit_eq_one_of_eq_true hq)
    have hU2' : memVal t1 (SBw n L + 5) = u + 2 := (memVal_congr (a := SBw n L + 5) hmemQ).trans hU2
    have hOne' : memVal t1 (SBw n L + 7) = 1 := (memVal_congr (a := SBw n L + 7) hmemQ).trans hOne
    have hNL4' : memVal t1 (SBw n L + 3) = n * L + 4 :=
      (memVal_congr (a := SBw n L + 3) hmemQ).trans hNL4
    have hNL8' : memVal t1 (SBw n L + 4) = n * L + 8 :=
      (memVal_congr (a := SBw n L + 4) hmemQ).trans hNL8
    have hCb' : memVal t1 (SBw n L + 0) = cb := (memVal_congr (a := SBw n L + 0) hmemQ).trans hCb
    have hGBase' : memVal t1 (SBw n L + 1) = gBase :=
      (memVal_congr (a := SBw n L + 1) hmemQ).trans hGBase
    have hCnt' : CntMem t1 cb (fun a => readCount g a) := by
      intro a
      unfold CntMem at hCnt
      rw [hmemQ]
      exact hCnt a
    have hAcc' : AccMem t1 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr) := by
      obtain ⟨hA1, hA2⟩ := hAcc
      exact ⟨fun a => by rw [hmemQ]; exact hA1 a, fun a => by rw [hmemQ]; exact hA2 a⟩
    have hGmem' : GMem t1 gBase g := by
      intro j
      rw [hmemQ]
      exact hGmem j
    have hu_nL : u ≤ n * L := by
      have h1 : u ≤ n := by
        have h := (AssemblyP1.Noisy5BLGuardPsi.gate_eq_true_iff L u n).mp hgate
        have hpos : 0 < 10 ^ 7 * L := Nat.mul_pos (by norm_num) (by omega)
        have h2 : u + AssemblyP1.Noisy5BLGuardPsi.ceilLog2 L + 3 ≤
            10 ^ 7 * L * (u + AssemblyP1.Noisy5BLGuardPsi.ceilLog2 L + 3) := by
          calc u + AssemblyP1.Noisy5BLGuardPsi.ceilLog2 L + 3 =
              1 * (u + AssemblyP1.Noisy5BLGuardPsi.ceilLog2 L + 3) := by ring
            _ ≤ 10 ^ 7 * L * (u + AssemblyP1.Noisy5BLGuardPsi.ceilLog2 L + 3) :=
                Nat.mul_le_mul_right _ hpos
        omega
      calc u ≤ n := h1
        _ = n * 1 := by ring
        _ ≤ n * L := Nat.mul_le_mul_left n (by omega)
    obtain ⟨t2, K2, hrun2, hK2, hout2⟩ :=
      afterVum_runsW hLa hn hL0 hL2 (by omega) t1 g rr cb gBase hgate hN1' hL1' hU2' hOne'
        hNL4' hNL8' hCb' hcb4 hCnt' hAcc' hGBase' hGw hGmem'
    have hrunB : Runs (bQW n L) t1 t2 (1 + K2) :=
      Runs.yes (by rw [hQ1]; norm_num) hrun2
    refine ⟨_, _, Runs.seq hrunQS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [hout2]
    simp

set_option maxHeartbeats 1600000 in
/-- **The assembled guard fragment at `SBw n L`.**  From `GuardInW`, one run
of `guardMidCodeW n L` costs at most `4000 * (nL + 1)` steps and leaves in
`outOK` the conjunction bit of the gate, `(Q)`, `(V)`, `(UM)` and primitivity
stages. -/
theorem guardMid_runsW {L n u : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L)
    (hL2 : 2 ≤ L) (hu : 6 ≤ u)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (B2 rb gb cb gBase qbase : ℕ) (hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr) :
    ∃ t K, Runs (guardMidCodeW n L) st t K ∧ K ≤ 4000 * (n * L + 1) ∧
      regVal t outOK = (if (AssemblyP1.Noisy5BLGuardPsi.gate L u n && qConjOK hn u rr &&
        vConjOK hn (u + 2) g rr && umConjOK hn hL0 u g rr && primOK g) then 1 else 0) := by
  obtain ⟨h2, hmem⟩ := gateSetup_spec st hin.hU
  have hrunGS : Runs (block (ldList gateSetup)) st (execBlock (ldList gateSetup) st) 5 := by
    have h := AssemblyP1.CleanRAMMachine.block_runs (ldList gateSetup) st
    rw [show 2 * (ldList gateSetup).length + 1 = 5 by
      rw [ldList_length, gateSetup_length]] at h
    exact h
  have hN1 : regVal (execBlock (ldList gateSetup) st) 0 = n :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunGS
      (ldList_preserves gateSetup (r := 0) (by decide) (by decide))).trans hin.hN
  have hL1 : regVal (execBlock (ldList gateSetup) st) 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunGS
      (ldList_preserves gateSetup (r := 1) (by decide) (by decide))).trans hin.hL
  obtain ⟨t1, K1, hrun1, hOK1, hK1, hK1le⟩ :=
    AssemblyP1.Noisy5BLGuardRAM4.gateCode_runs (execBlock (ldList gateSetup) st)
      (by omega) hL2 hN1 hL1 h2
  have hmemG : t1.mem = st.mem :=
    (AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun1 gateCode_memSafe).trans hmem
  have hN2 : regVal t1 0 = n :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1
      (gateCode_preserves (by decide))).trans hN1
  have hL2r : regVal t1 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1
      (gateCode_preserves (by decide))).trans hL1
  have hU2 : regVal t1 2 = u :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1
      (gateCode_preserves (by decide))).trans h2
  cases hg : AssemblyP1.Noisy5BLGuardPsi.gate L u n with
  | false =>
    have hG0 : (t1.get AssemblyP1.Noisy5BLGuardRAM19.gOK).val = 0 :=
      hOK1.trans (by rw [hg]; rfl)
    have hrunB : Runs (bGateW n L) t1 (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hG0 (fail_runs t1)
    refine ⟨_, _, Runs.seq hrunGS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [fail_val]
    simp
  | true =>
    have hG1 : (t1.get AssemblyP1.Noisy5BLGuardRAM19.gOK).val = 1 :=
      hOK1.trans (by rw [hg]; rfl)
    have hQBase : memVal t1 (SBw n L + 2) = qbase :=
      (memVal_congr (a := SBw n L + 2) hmemG).trans hin.hQBase
    have hQTab : QTabMem t1 qbase n L u rr := by
      intro j
      rw [hmemG]
      exact hin.hQTab j
    have hU2' : memVal t1 (SBw n L + 5) = u + 2 := (memVal_congr (a := SBw n L + 5) hmemG).trans hin.hU2
    have hOne' : memVal t1 (SBw n L + 7) = 1 := (memVal_congr (a := SBw n L + 7) hmemG).trans hin.hOne
    have hNL4' : memVal t1 (SBw n L + 3) = n * L + 4 :=
      (memVal_congr (a := SBw n L + 3) hmemG).trans hin.hNL4
    have hNL8' : memVal t1 (SBw n L + 4) = n * L + 8 :=
      (memVal_congr (a := SBw n L + 4) hmemG).trans hin.hNL8
    have hCb' : memVal t1 (SBw n L + 0) = cb := (memVal_congr (a := SBw n L + 0) hmemG).trans hin.hCb
    have hGBase' : memVal t1 (SBw n L + 1) = gBase :=
      (memVal_congr (a := SBw n L + 1) hmemG).trans hin.hGBase
    have hCnt' : CntMem t1 cb (fun a => readCount g a) := by
      intro a
      rw [hmemG]
      exact hin.hCnt a
    have hAcc' : AccMem t1 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr) := by
      obtain ⟨hA1, hA2⟩ := hin.hAcc
      exact ⟨fun a => by rw [hmemG]; exact hA1 a, fun a => by rw [hmemG]; exact hA2 a⟩
    have hGmem' : GMem t1 gBase g := by
      intro j
      rw [hmemG]
      exact hin.hGMem j
    obtain ⟨t2, K2, hrun2, hK2, hout2⟩ :=
      afterQ_runsW hLa hn hL0 hL2 hu t1 g rr cb gBase qbase hg hN2 hL2r hU2 hQBase
        hin.hQw hQTab hU2' hOne' hNL4' hNL8' hCb' hin.hCb4 hCnt' hAcc' hGBase' hin.hGw hGmem'
    have hrunB : Runs (bGateW n L) t1 t2 (1 + K2) :=
      Runs.yes (by rw [hG1]; norm_num) hrun2
    have hnL2 : 2 ≤ n * L := by
      have h1 : 1 ≤ n := hn
      have h2 := Nat.mul_le_mul h1 hL2
      simpa using h2
    refine ⟨_, _, Runs.seq hrunGS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [hout2]
    simp

/-! ## 5. The `(BND)` assembly at `SBw n L` -/

open AssemblyP1.Noisy5BLGuardRAM10 (wOK bndStage bndStage_cost_le)
open AssemblyP1.Noisy5BLGuardRAM21 (midOK allOK cost_arith)

/-- The tail of the guard at `SBw n L`: test the `(BND)` bit and on success
run the mid fragment. -/
def tailCodeW (n L : ℕ) : Code :=
  .seq (block bndEqTest) (.branch 7 (guardMidCodeW n L) (block [.imm outOK 0]))

/-- **The tail at `SBw n L`.**  With the `(BND)` bit already in `wOK` (as
`hbnd`), the tail costs at most `4006 * (nL + 1)` and outputs `midOK && hbnd`. -/
theorem tail_runsW {L n u B2 rb gb cb gBase qbase : ℕ} (hLa : LayoutW n L u)
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 6 ≤ u)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr)
    (hbnd : Bool) (_hbndOK : bndConjOK hn hL0 u g rr = hbnd)
    (hiff : regVal st wOK = 1 ↔ hbnd = true) :
    ∃ t K, Runs (tailCodeW n L) st t K ∧ K ≤ 4006 * (n * L + 1) ∧
      regVal t outOK = (if midOK L n u hn hL0 g rr && hbnd then 1 else 0) := by
  have hR3 := bndEqTest_runs st
  have hval3 : regVal (execBlock bndEqTest st) 7 =
      (if regVal st wOK = 1 then 1 else 0) := bndEqTest_val st
  have hmem3 : (execBlock bndEqTest st).mem = st.mem :=
    Runs.mem_eq hR3 (memSafeCode_block (by decide))
  have hN3 : regVal (execBlock bndEqTest st) 0 = n := by
    have h : ((execBlock bndEqTest st).get 0).val = n := by
      rw [run_frame hR3 (AssemblyP1.CleanRAMRegisterFrame.preserves_block 0 bndEqTest (by decide))]
      exact hin.hN
    exact h
  have hL3 : regVal (execBlock bndEqTest st) 1 = L := by
    have h : ((execBlock bndEqTest st).get 1).val = L := by
      rw [run_frame hR3 (AssemblyP1.CleanRAMRegisterFrame.preserves_block 1 bndEqTest (by decide))]
      exact hin.hL
    exact h
  have hgin : GuardInW (execBlock bndEqTest st) L n u B2 rb gb cb gBase qbase g rr :=
    GuardInW.of_mem_eq hin hmem3 hN3 hL3
  by_cases hb : hbnd = true
  · have hw1 : regVal st wOK = 1 := hiff.mpr hb
    have hne : ((execBlock bndEqTest st).get 7).val ≠ 0 := by
      rw [show ((execBlock bndEqTest st).get 7).val = regVal (execBlock bndEqTest st) 7 from rfl,
        hval3, hw1]
      norm_num
    obtain ⟨t4, K4, hR4, hK4, hout4⟩ :=
      guardMid_runsW (L := L) (n := n) (u := u) (B2 := B2) (rb := rb) (gb := gb) (cb := cb)
        (gBase := gBase) (qbase := qbase) (hLa := hLa) (hn := hn) (hL0 := hL0) (hL2 := hL2)
        (hu := hu) (st := execBlock bndEqTest st) (g := g) (rr := rr) (hin := hgin)
    have hout4' : regVal t4 outOK =
        (if (gate L u n && qConjOK hn u rr && vConjOK hn (u + 2) g rr &&
          umConjOK hn hL0 u g rr && primOK g) then 1 else 0) := hout4
    refine ⟨t4, _, Runs.seq hR3 (Runs.yes hne hR4), ?_, ?_⟩
    · exact AssemblyP1.Noisy5BLGuardRAM21.tail_cost K4 (n * L)
        (by have := hn; have := hL2; nlinarith) hK4
    · rw [hout4', hb, Bool.and_true]
      rfl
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
      have h := AssemblyP1.CleanRAMMachine.block_runs [.imm outOK 0] (execBlock bndEqTest st)
      simpa using h
    refine ⟨_, _, Runs.seq hR3 (Runs.no hval0 hleaf), ?_, ?_⟩
    · exact AssemblyP1.Noisy5BLGuardRAM21.tail_cost 3 (n * L)
        (by have := hn; have := hL2; nlinarith) (by omega)
    · rw [fail_val]
      have hcond : (midOK L n u hn hL0 g rr && hbnd) = false := by rw [hbf, Bool.and_false]
      rw [hcond]
      rfl

/-- The guard with `(BND)` at `SBw n L`. -/
def bndGuardCodeW (n L : ℕ) : Code :=
  .seq (block (bndSetup20W n L))
    (.seq bndStage (.seq (block (ldList (guardLdW n L))) (tailCodeW n L)))

/-- **The guard with `(BND)` at `SBw n L`.**  From the prepared inputs of
`GuardIn20W`, one run of `bndGuardCodeW n L` costs at most `7000 * (nL + 1)`
steps and leaves `allOK` in `outOK`. -/
theorem bndGuard_runsW {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 6 ≤ u)
    (hgate : AssemblyP1.Noisy5BLGuardPsi.gate L u n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) :
    ∃ t K, Runs (bndGuardCodeW n L) st t K ∧ K ≤ 7000 * (n * L + 1) ∧
      regVal t outOK = (if allOK L n u hn hL0 g rr then 1 else 0) := by
  have hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr := hbin.toGuardInW
  obtain ⟨hreg, hmem⟩ := bndSetup20W_spec hLa st g rr hbin
  have hR0 : Runs (block (bndSetup20W n L)) st (execBlock (bndSetup20W n L) st) 63 := by
    have h := AssemblyP1.CleanRAMMachine.block_runs (bndSetup20W n L) st
    rwa [show 2 * (bndSetup20W n L).length + 1 = 63 by rw [bndSetup20W_length]] at h
  obtain ⟨t1, K1, hR1, hK1, hiff, hfr⟩ :=
    AssemblyP1.Noisy5BLGuardRAM20.bndStage_runs_frame hgate hL2 (by omega) hn hL0 g rr
      (execBlock (bndSetup20W n L) st) hreg.hN hreg.hLr hreg.hOne hreg.hZero hreg.hC0
      hreg.hL59 hreg.hBase hreg.hRb hreg.hGb hreg.hAi hreg.hBi hreg.hTwo hreg.hS0
      hreg.hOut0 hreg.hRem0 hbin.hRbW hbin.hGbW hbin.hBndW hbin.hBndDisjR hbin.hDisjG
      hbin.hReads hbin.hGenome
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
  have hbase0 : memVal (execBlock (bndSetup20W n L) st) cellN = memVal st cellN := by
    unfold memVal; rw [hmem]
  have hbaseL : memVal (execBlock (bndSetup20W n L) st) (SBw n L + 16) =
      memVal st (SBw n L + 16) := by
    unfold memVal; rw [hmem]
  have hmem0 : memVal t1 cellN = n :=
    (memVal_frame hfr (lt_pow_width (by norm_num))
      (Or.inl (by have h := hbin.hLow; simp only [cellN]; omega))).trans
      (hbase0.trans hbin.hMem0)
  have hmemL : memVal t1 (SBw n L + 16) = L :=
    (memVal_frame hfr (SBw_add_lt_width hLa (by norm_num))
      (Or.inl (by have := hbin.hSB; omega))).trans (hbaseL.trans hbin.hMemL)
  have hR2' : Runs (block (ldList (guardLdW n L))) t1
      (execBlock (ldList (guardLdW n L)) t1) 9 := by
    have h := AssemblyP1.CleanRAMMachine.block_runs (ldList (guardLdW n L)) t1
    rw [show 2 * (ldList (guardLdW n L)).length + 1 = 9 by
      rw [ldList_length, guardLdW_length]] at h
    exact h
  obtain ⟨hN2, hL2', _hmem2⟩ := guardLdW_spec hLa t1 hmem0 hmemL
  have hwOK2 : regVal (execBlock (ldList (guardLdW n L)) t1) wOK = regVal t1 wOK := by
    show ((execBlock (ldList (guardLdW n L)) t1).get wOK).val = (t1.get wOK).val
    rw [run_frame hR2' (ldList_preserves (guardLdW n L) (r := wOK) (by decide)
      (by simp [guardLdW]; decide))]
  have hgin : GuardInW (execBlock (ldList (guardLdW n L)) t1) L n u B2 rb gb cb gBase qbase g rr :=
    GuardInW.of_frame hbin.toGuardInW hfr hbin.hLow hbin.hSB hbin.hBndW hbin.hBndDisjR
      hbin.hDisjG hbin.hRbW hbin.hGbW hbin.hGw hbin.hCbOut hbin.hAcc4Out hbin.hAcc8Out
      hbin.hAccW hbin.hQOut hin.hQw hbin.hGBaseOut hN2 hL2'
  obtain ⟨t2, K2, hR2, hK2, hout2⟩ :=
    tail_runsW hLa hn hL0 hL2 hu (execBlock (ldList (guardLdW n L)) t1) g rr hgin
      (bndConjOK hn hL0 u g rr) rfl (by rw [hwOK2]; exact hiff)
  refine ⟨t2, _, Runs.seq hR0 (Runs.seq hR1 (Runs.seq hR2' hR2)), ?_, ?_⟩
  · exact cost_arith K1 K2 (n * L)
      (by rwa [show 2944 * (n * L) = 2944 * n * L by ring]) hK2
  · rw [hout2]
    rfl

/-! ## 6. The `(S)` branch at `SBw n L` -/

open AssemblyP1.Noisy5BLGuardRAM22 (rSetA rSetV rSetB memVal_lt mov_regVal
  mem_eq_of_memVal_eq testL17 testL17_length testL17_runs testL17_val rLt SupIn.of_mem_eq)
open AssemblyP1.Noisy5BLGuardRAM18 (sConjCode sConj_runs sConj_runsW)
open AssemblyP1.Noisy5BLGuardRAM23 (vumFits_at_u34_of_gateSmall)
open AssemblyP1.Noisy5BLGuardRAM24 (GateFacts.of_gateSmall)
open AssemblyP1.Noisy5BLGuardQ7 (SconjSmall gateSmall)

/-- `GuardIn20W` is determined by the memory image plus the two register
values. -/
theorem GuardIn20W.of_mem_eq {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    {st t : State (width n L)} {g : DNARead L} {rr : Fin n → DNARead L}
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hmem : t.mem = st.mem) (hN : regVal t 0 = n) (hL : regVal t 1 = L) :
    GuardIn20W t L n u B2 rb gb cb gBase qbase bndBase g rr := by
  have h0 := GuardInW.of_mem_eq hbin.toGuardInW hmem hN hL
  refine { h0 with
    hMem0 := ?_, hMemRb := ?_, hMemGb := ?_, hMemL := ?_, hBndBase := ?_, hC0v := ?_,
    hL59v := ?_, hBTv := ?_, hBDenv := ?_, hGBv := ?_, hZero := ?_, hOnev := ?_,
    hBndDisjR := hbin.hBndDisjR, hDisjG := hbin.hDisjG, hBndW := hbin.hBndW,
    hRbW := hbin.hRbW, hGbW := hbin.hGbW, hLow := hbin.hLow, hSB := hbin.hSB,
    hCbOut := hbin.hCbOut, hAcc4Out := hbin.hAcc4Out, hAcc8Out := hbin.hAcc8Out,
    hAccW := hbin.hAccW, hQOut := hbin.hQOut, hGBaseOut := hbin.hGBaseOut }
  · rw [memVal_def, hmem]; exact hbin.hMem0
  · rw [memVal_def, hmem]; exact hbin.hMemRb
  · rw [memVal_def, hmem]; exact hbin.hMemGb
  · rw [memVal_def, hmem]; exact hbin.hMemL
  · rw [memVal_def, hmem]; exact hbin.hBndBase
  · rw [memVal_def, hmem]; exact hbin.hC0v
  · rw [memVal_def, hmem]; exact hbin.hL59v
  · rw [memVal_def, hmem]; exact hbin.hBTv
  · rw [memVal_def, hmem]; exact hbin.hBDenv
  · rw [memVal_def, hmem]; exact hbin.hGBv
  · rw [memVal_def, hmem]; exact hbin.hZero
  · rw [memVal_def, hmem]; exact hbin.hOnev

/-- The exponent bump at `SBw n L`. -/
def bumpUW (n L : ℕ) : List Instr :=
  [.imm rSetA 1, .load rSetV rSetA, .imm rSetB 34, .bin .add rSetV rSetV rSetB,
   .store rSetA rSetV, .mov 2 rSetV, .imm rSetB (SBw n L + 0), .load 17 rSetB]

theorem bumpUW_length (n L : ℕ) : (bumpUW n L).length = 8 := rfl

theorem execBlock_bumpUW_eq {L n : ℕ} (st : State (width n L)) :
    execBlock (bumpUW n L) st =
      (Instr.load 17 rSetB).exec ((Instr.imm rSetB (SBw n L + 0)).exec
        ((Instr.mov 2 rSetV).exec
          ((Instr.store rSetA rSetV).exec
            ((Instr.bin .add rSetV rSetV rSetB).exec
              ((Instr.imm rSetB 34).exec
                ((Instr.load rSetV rSetA).exec
                  ((Instr.imm rSetA 1).exec st))))))) := rfl

theorem bumpUW_runs {L n : ℕ} (st : State (width n L)) :
    Runs (block (bumpUW n L)) st (execBlock (bumpUW n L) st) 17 := by
  have h := AssemblyP1.CleanRAMMachine.block_runs (bumpUW n L) st
  rw [show 2 * (bumpUW n L).length + 1 = 17 by rw [bumpUW_length]] at h
  exact h

/-- The bump block at `SBw n L`. -/
theorem bumpUW_spec {L n u cb : ℕ} (hLa : LayoutW n L u) (st : State (width n L))
    (hU : memVal st 1 = u) (hUw : u + 34 < 2 ^ width n L)
    (hCb : memVal st (SBw n L + 0) = cb) (hCbW : cb < 2 ^ width n L) :
    memVal (execBlock (bumpUW n L) st) 1 = u + 34 ∧
    regVal (execBlock (bumpUW n L) st) 2 = u + 34 ∧
    regVal (execBlock (bumpUW n L) st) 17 = cb ∧
    regVal (execBlock (bumpUW n L) st) 1 = regVal st 1 ∧
    regVal (execBlock (bumpUW n L) st) 0 = regVal st 0 ∧
    (∀ β, β < 2 ^ width n L → β ≠ 1 →
      memVal (execBlock (bumpUW n L) st) β = memVal st β) := by
  have h1w : 1 < 2 ^ width n L := one_lt_pow_width n L
  have huW : u < 2 ^ width n L := hU ▸ memVal_lt st 1
  let st1 := (Instr.imm rSetA 1).exec st
  let st2 := (Instr.load rSetV rSetA).exec st1
  let st3 := (Instr.imm rSetB 34).exec st2
  let st4 := (Instr.bin .add rSetV rSetV rSetB).exec st3
  let st5 := (Instr.store rSetA rSetV).exec st4
  let st6 := (Instr.mov 2 rSetV).exec st5
  let st7 := (Instr.imm rSetB (SBw n L + 0)).exec st6
  let st8 := (Instr.load 17 rSetB).exec st7
  have hfull : execBlock (bumpUW n L) st = st8 := by
    rw [execBlock_bumpUW_eq]
  have hA1 : regVal st1 rSetA = 1 := AssemblyP1.Noisy5BLGuardRAM2.imm_val st rSetA 1 h1w
  have hm1 : memVal st1 1 = u := hU
  have hV2 : regVal st2 rSetV = u :=
    AssemblyP1.Noisy5BLGuardRAM15.load_memVal st1 rSetV rSetA 1 u hA1 hm1 huW
  have hA2 : regVal st2 rSetA = 1 :=
    (AssemblyP1.CleanRAMSparseAccum.at_put_other st1 rSetV rSetA _ (by decide)).trans hA1
  have hB3 : regVal st3 rSetB = 34 :=
    AssemblyP1.Noisy5BLGuardRAM2.imm_val st2 rSetB 34 (lt_pow_width (by norm_num))
  have hV3 : regVal st3 rSetV = u :=
    (AssemblyP1.CleanRAMSparseAccum.at_put_other st2 rSetB rSetV _ (by decide)).trans hV2
  have hA3 : regVal st3 rSetA = 1 :=
    (AssemblyP1.CleanRAMSparseAccum.at_put_other st2 rSetB rSetA _ (by decide)).trans hA2
  have hV4 : regVal st4 rSetV = u + 34 :=
    AssemblyP1.Noisy5BLGuardRAM2.bin_add_val st3 rSetV rSetV rSetB u 34 hV3 hB3 hUw
  have hA4 : regVal st4 rSetA = 1 :=
    (AssemblyP1.CleanRAMSparseAccum.at_put_other st3 rSetV rSetA _ (by decide)).trans hA3
  have hm5 : memVal st5 1 = u + 34 :=
    AssemblyP1.Noisy5BLGuardRAM15.memVal_store_same st4 rSetA rSetV 1 (u + 34) hA4 hV4
  have hV5 : regVal st5 rSetV = u + 34 := hV4
  have hV6 : regVal st6 2 = u + 34 := (mov_regVal st5 2 rSetV).trans hV5
  have hB7 : regVal st7 rSetB = SBw n L + 0 :=
    AssemblyP1.Noisy5BLGuardRAM2.imm_val st6 rSetB (SBw n L + 0)
      (SBw_add_lt_width hLa (by norm_num))
  have hm7 : memVal st7 (SBw n L + 0) = cb := by
    have h5 : memVal st5 (SBw n L + 0) = memVal st4 (SBw n L + 0) :=
      AssemblyP1.Noisy5BLGuardRAM15.memVal_store_other st4 rSetA rSetV 1 (u + 34)
        (SBw n L + 0) hA4 hV4 (by have := hLa.hSB17; omega)
        (SBw_add_lt_width hLa (by norm_num))
    have h4 : memVal st4 (SBw n L + 0) = memVal st (SBw n L + 0) := rfl
    calc memVal st7 (SBw n L + 0) = memVal st6 (SBw n L + 0) := rfl
      _ = memVal st5 (SBw n L + 0) := rfl
      _ = memVal st4 (SBw n L + 0) := h5
      _ = memVal st (SBw n L + 0) := h4
      _ = cb := hCb
  have h17 : regVal st8 17 = cb :=
    AssemblyP1.Noisy5BLGuardRAM15.load_memVal st7 17 rSetB (SBw n L + 0) cb hB7 hm7 hCbW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfull]; exact hm5.trans rfl
  · rw [hfull]; exact hV6
  · rw [hfull]; exact h17
  · rw [hfull]
    exact AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves (bumpUW n L) st 1
      (by simp [bumpUW, AssemblyP1.CleanRAMRegisterFrame.preservesInstr]; decide)
  · rw [hfull]
    exact AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves (bumpUW n L) st 0
      (by simp [bumpUW, AssemblyP1.CleanRAMRegisterFrame.preservesInstr]; decide)
  · intro β hβw hβ
    rw [hfull]
    have h5 : memVal st5 β = memVal st4 β :=
      AssemblyP1.Noisy5BLGuardRAM15.memVal_store_other st4 rSetA rSetV 1 (u + 34) β hA4 hV4
        hβ hβw
    calc memVal st8 β = memVal st7 β := rfl
      _ = memVal st6 β := rfl
      _ = memVal st5 β := rfl
      _ = memVal st4 β := h5
      _ = memVal st β := rfl

/-- The `(S)` branch at `SBw n L`: bump the exponent from `SBw`, then run the
q28 `(S)` chain. -/
def sBranchCodeW (n L : ℕ) : Code := (block (bumpUW n L)).seq sConjCode

/-- **The `(S)` chain at `u + 34` from `SBw n L`.** -/
theorem sBranch_runsW {L n u B2 rb gb cb : ℕ} (hLa : LayoutW n L u) (hn : 0 < n)
    (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu6 : 6 ≤ u) (h17 : L ≤ 17)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hin : AssemblyP1.Noisy5BLGuardRAM15.SupIn st L n u B2 rb gb g rr)
    (hNr : regVal st 0 = n)
    (hCb : memVal st (SBw n L + 0) = cb) (hCb4 : cb + 4 ≤ 2 ^ width n L)
    (hCb1 : 1 < cb)
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hAccW : n * L + 12 < 2 ^ width n L)
    (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs (sBranchCodeW n L) st t K ∧ K ≤ 200000 * (n * L + 1) ∧
      regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0) := by
  have hrun0 : Runs (block (bumpUW n L)) st (execBlock (bumpUW n L) st) 17 :=
    bumpUW_runs st
  have hCbW : cb < 2 ^ width n L := by omega
  obtain ⟨hm1, hV2, h17r, hL1, hN1, hframe⟩ :=
    bumpUW_spec hLa st hin.hU hUw hCb hCbW
  have hin34 : AssemblyP1.Noisy5BLGuardRAM15.SupIn (execBlock (bumpUW n L) st) L n
      (u + 34) B2 rb gb g rr := by
    refine ⟨?_, hin.h8r, hin.h8g, ?_, ?_, ?_, hm1, ?_, ?_, ?_⟩
    · rw [hL1]; exact hin.hL
    · intro i j
      have hiLj : i.val * L + j.val < n * L := by
        have h1 : i.val * L + j.val < i.val * L + L := by have := j.isLt; omega
        have h2 : i.val * L + L = (i.val + 1) * L := by ring
        have h3 : (i.val + 1) * L ≤ n * L :=
          Nat.mul_le_mul_right L (by have := i.isLt; omega)
        rw [h2] at h1
        exact lt_of_lt_of_le h1 h3
      rw [mem_eq_of_memVal_eq (hframe (rb + i.val * L + j.val)
        (by omega) (by have := hin.h8r; omega))]
      exact hin.hReads i j
    · intro j
      rw [mem_eq_of_memVal_eq (hframe (gb + j.val) (by have hj := j.isLt; omega)
        (by have := hin.h8g; omega))]
      exact hin.hGenome j
    · rw [hframe 0 (lt_pow_width (by norm_num)) (by norm_num)]
      exact hin.hN
    · rw [hframe 2 (lt_pow_width (by norm_num)) (by norm_num)]
      exact hin.hB2
    · rw [hframe 3 (lt_pow_width (by norm_num)) (by norm_num)]
      exact hin.hRb
    · rw [hframe 4 (lt_pow_width (by norm_num)) (by norm_num)]
      exact hin.hGb
  have hCnt0 : CntMem (execBlock (bumpUW n L) st) cb (fun a => readCount g a) := by
    intro a
    rw [mem_eq_of_memVal_eq (hframe (cb + a.val) (by have := hCb4; omega)
      (by have := hCb1; omega))]
    exact hCnt a
  have hAcc0 : AccMem (execBlock (bumpUW n L) st) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨hA1, hA2⟩ := hAcc
    constructor
    · intro a
      have hNL2 : 2 ≤ n * L := Nat.mul_le_mul hn hL2
      rw [mem_eq_of_memVal_eq (hframe (n * L + 4 + a.val)
        (by have := a.isLt; omega) (by have := a.isLt; omega))]
      exact hA1 a
    · intro a
      have hNL2 : 2 ≤ n * L := Nat.mul_le_mul hn hL2
      rw [mem_eq_of_memVal_eq (hframe (n * L + 8 + a.val)
        (by have := a.isLt; omega) (by have := a.isLt; omega))]
      exact hA2 a
  have hfits : AssemblyP1.Noisy5BLGuardRAM2.VumFits n L (u + 34) rr g :=
    vumFits_at_u34_of_gateSmall hgateS hL2 hu6 rr g
  obtain ⟨t, K, hrunS, hK, hout⟩ :=
    sConj_runsW hn hL0 hL2 (execBlock (bumpUW n L) st) g rr cb
      (GateFacts.of_gateSmall hgateS hL2 (by omega)) (by omega) h17 B2 rb gb
      hB2def hGenW hReadW hin34 (hN1.trans hNr) hV2 h17r hCb4 hCnt0 hAcc0 hfits
  refine ⟨t, 1 + 17 + K, Runs.seq hrun0 hrunS, ?_, hout⟩
  have hNL : n ≤ n * L := by
    have : 1 ≤ L := by omega
    exact Nat.le_mul_of_pos_right n this
  have hLm : L * (974 * n + 7222) ≤ 17 * (974 * n + 7222) :=
    Nat.mul_le_mul_right _ h17
  have hLm' : 17 * (974 * n + 7222) = 16558 * n + 122774 := by ring
  rw [hLm'] at hLm
  omega

/-- The `L`-conditional guard at `SBw n L`. -/
def lGuardCodeW (n L : ℕ) : Code :=
  (block testL17).seq (.branch rLt (sBranchCodeW n L) (bndGuardCodeW n L))

/-- **The `L`-conditional guard at `SBw n L`.** -/
theorem lGuard_runsW {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu6 : 6 ≤ u)
    (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : AssemblyP1.Noisy5BLGuardRAM15.SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs (lGuardCodeW n L) st t K ∧ K ≤ 400000 * (n * L + 1) ∧
      regVal t outOK = (if L ≤ 17 then
          (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)
        else (if allOK L n u hn hL0 g rr then 1 else 0)) := by
  have hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr := hbin.toGuardInW
  have hrun0 := testL17_runs st
  have hmem0 : (execBlock testL17 st).mem = st.mem :=
    AssemblyP1.Noisy5BLGuardRAM2.mem_execBlock_of_all testL17 st (by decide)
  have hN0 : regVal (execBlock testL17 st) 0 = n :=
    (AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves testL17 st 0 (by decide)).trans
      hbin.hN
  have hL0r : regVal (execBlock testL17 st) 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves testL17 st 1 (by decide)).trans
      hbin.hL
  have hbin0 : GuardIn20W (execBlock testL17 st) L n u B2 rb gb cb gBase qbase bndBase g rr :=
    GuardIn20W.of_mem_eq hbin hmem0 hN0 hL0r
  have hsup0 : AssemblyP1.Noisy5BLGuardRAM15.SupIn (execBlock testL17 st) L n u B2 rb gb g rr :=
    SupIn.of_mem_eq hsup hmem0
      (AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves testL17 st 1 (by decide))
  have hCb0 : memVal (execBlock testL17 st) (SBw n L + 0) = cb := by
    rw [memVal_def, hmem0]; exact hbin.hCb
  have hCnt0 : CntMem (execBlock testL17 st) cb (fun a => readCount g a) := by
    intro a
    rw [hmem0]
    exact hbin.hCnt a
  have hAcc0 : AccMem (execBlock testL17 st) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨hA1, hA2⟩ := hbin.hAcc
    constructor
    · intro a; rw [hmem0]; exact hA1 a
    · intro a; rw [hmem0]; exact hA2 a
  have hval := testL17_val st
  by_cases h17 : L ≤ 17
  · have hone : regVal (execBlock testL17 st) rLt = 1 := by
      rw [hval, ite_eq_left (by rw [hbin.hL]; omega)]
    obtain ⟨t, K, hrun1, hK1, hout1⟩ :=
      sBranch_runsW hLa hn hL0 hL2 hu6 h17 hgateS (execBlock testL17 st) g rr hB2def
        hbin.hGbW hbin.hRbW hsup0 hN0 hCb0 hbin.hCb4 hCb1 hCnt0 hAcc0 hbin.hAccW hUw
    have hone' : ((execBlock testL17 st).get rLt).val = 1 := hone
    refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.yes (by rw [hone']; norm_num) hrun1),
      ?_, ?_⟩
    · omega
    · rw [hout1, ite_eq_left h17]
  · have hlt : ¬ regVal st 1 < 18 := by rw [hbin.hL]; omega
    have hzero : regVal (execBlock testL17 st) rLt = 0 := by rw [hval, ite_eq_right hlt]
    have hzero' : ((execBlock testL17 st).get rLt).val = 0 := hzero
    obtain ⟨t, K, hrun1, hK1, hout1⟩ :=
      bndGuard_runsW hLa hn hL0 hL2 hu6 hgate (execBlock testL17 st) g rr hbin0
    refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.no hzero' hrun1), ?_, ?_⟩
    · omega
    · rw [hout1, ite_eq_right h17]

/-- The `(U')` setup at `SBw n L`. -/
def uSetupW (n L : ℕ) : List (Reg × ℕ) :=
  [(AssemblyP1.Noisy5BLGuardRAM.rOne, SBw n L + 7),
   (AssemblyP1.Noisy5BLGuardRAM.rSumBase, SBw n L + 3),
   (AssemblyP1.Noisy5BLGuardRAM.rSqBase, SBw n L + 4)]

theorem uSetupW_length (n L : ℕ) : (uSetupW n L).length = 3 := rfl

/-- The values loaded by `uSetupW`. -/
def uValsW (n L : ℕ) : Reg → ℕ
  | 10 => 1
  | 15 => n * L + 4
  | 16 => n * L + 8
  | _ => 0

theorem uValsW_one (n L : ℕ) : uValsW n L AssemblyP1.Noisy5BLGuardRAM.rOne = 1 := rfl
theorem uValsW_sum (n L : ℕ) : uValsW n L AssemblyP1.Noisy5BLGuardRAM.rSumBase = n * L + 4 := rfl
theorem uValsW_sq (n L : ℕ) : uValsW n L AssemblyP1.Noisy5BLGuardRAM.rSqBase = n * L + 8 := rfl

/-- The `(U')` setup reads its three `SBw` cells and changes no memory. -/
theorem uSetupW_spec {L n u B2 rb gb cb gBase qbase : ℕ} {g : DNARead L}
    {rr : Fin n → DNARead L} (hLa : LayoutW n L u) (st : State (width n L))
    (hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr) :
    regVal (execBlock (ldList (uSetupW n L)) st) AssemblyP1.Noisy5BLGuardRAM.rOne = 1 ∧
      regVal (execBlock (ldList (uSetupW n L)) st) AssemblyP1.Noisy5BLGuardRAM.rSumBase =
        n * L + 4 ∧
      regVal (execBlock (ldList (uSetupW n L)) st) AssemblyP1.Noisy5BLGuardRAM.rSqBase =
        n * L + 8 ∧
      (execBlock (ldList (uSetupW n L)) st).mem = st.mem := by
  have h := ldList_spec st (uSetupW n L) (uValsW n L)
    (by simp [uSetupW]; decide) (by simp [uSetupW]; decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [uSetupW, List.mem_cons, List.mem_nil_iff, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
      · exact SBw_add_lt_width hLa (by norm_num)
      · exact SBw_add_lt_width hLa (by norm_num)
      · exact SBw_add_lt_width hLa (by norm_num)
      · exact absurd h (by simp))
    (by
      intro r a hr
      simp only [uSetupW, List.mem_cons, List.mem_nil_iff, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
      · show memVal st (SBw n L + 7) = uValsW n L AssemblyP1.Noisy5BLGuardRAM.rOne
        rw [uValsW_one]
        exact hin.hOne
      · show memVal st (SBw n L + 3) = uValsW n L AssemblyP1.Noisy5BLGuardRAM.rSumBase
        rw [uValsW_sum]
        exact hin.hNL4
      · show memVal st (SBw n L + 4) = uValsW n L AssemblyP1.Noisy5BLGuardRAM.rSqBase
        rw [uValsW_sq]
        exact hin.hNL8
      · exact absurd h (by simp))
  refine ⟨?_, ?_, ?_, h.2⟩
  · have := h.1 AssemblyP1.Noisy5BLGuardRAM.rOne (SBw n L + 7) (by simp [uSetupW])
    rwa [uValsW_one] at this
  · have := h.1 AssemblyP1.Noisy5BLGuardRAM.rSumBase (SBw n L + 3) (by simp [uSetupW])
    rwa [uValsW_sum] at this
  · have := h.1 AssemblyP1.Noisy5BLGuardRAM.rSqBase (SBw n L + 4) (by simp [uSetupW])
    rwa [uValsW_sq] at this

/-- The large-`L` assembly at `SBw n L`. -/
def bigCodeW (n L : ℕ) : Code :=
  .seq (block (ldList (uSetupW n L)))
    (.seq AssemblyP1.Noisy5BLGuardRAM.uCode (.branch outOK (lGuardCodeW n L) failCode))

open AssemblyP1.Noisy5BLGuardRAM (uCode uCode_runs uWordFits_of_gate uStatFits_of_gate
  uOK_value rN rL rOne rSumBase rSqBase)

/-- **The large-`L` branch at `SBw n L`.** -/
theorem bigCode_runsW {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u)
    (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : AssemblyP1.Noisy5BLGuardRAM15.SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) (h18 : 18 ≤ L) :
    ∃ t K, Runs (bigCodeW n L) st t K ∧ K ≤ 800000 * (n * L + 1) ∧
      regVal t outOK = (if AssemblyP1.Noisy5BLGuardExact.psiOK hn hL0 hL2 u g rr then 1 else 0) := by
  have hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr := hbin.toGuardInW
  have hgateS : gateSmall L (u + 34) n = true :=
    AssemblyP1.Noisy5BLGuardRAM26.gateSmall_at_u34_of_gate hgate hL2
  have hrun0 : Runs (block (ldList (uSetupW n L))) st
      (execBlock (ldList (uSetupW n L)) st) 13 := by
    have h := AssemblyP1.CleanRAMMachine.block_runs (ldList (uSetupW n L)) st
    rw [show 2 * (ldList (uSetupW n L)).length + 1 = 13 by
      rw [ldList_length, uSetupW_length]] at h
    exact h
  obtain ⟨hOne, hSumB, hSqB, hmem0⟩ := uSetupW_spec hLa st hin
  have hN0 : regVal (execBlock (ldList (uSetupW n L)) st) rN = n :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun0
      (ldList_preserves (uSetupW n L) (r := rN) (by decide)
        (by simp [uSetupW]; decide))).trans hin.hN
  have hL0r : regVal (execBlock (ldList (uSetupW n L)) st) rL = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun0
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
    uCode_runs (execBlock (ldList (uSetupW n L)) st) rr (n * L + 4) (n * L + 8)
      hN0 hL0r hOne hSumB hSqB hAcc0
      (by have := wf.hlayout; omega) (by have := wf.hlayout; omega)
      wf.h4w wf.hw1 wf.hw2 sf.hsfit sf.hqfit sf.hsqmul sf.hS1 sf.hS2
      sf.hfit1 wf.h180 sf.hfit2 sf.hfit3 sf.hfit4 sf.hfit5 wf.h37 sf.hfit6 sf.hfit7
  have hOK : regVal t1 outOK = (if AssemblyP1.Noisy5BLGuardExact.uOK rr then 1 else 0) := by
    rw [hOK1]
    exact uOK_value (by omega) rr
  have hN1 : regVal t1 rN = n :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunU AssemblyP1.Noisy5BLGuardRAM26.uCode_preserves_zero_one.1).trans hN0
  have hL1 : regVal t1 rL = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunU AssemblyP1.Noisy5BLGuardRAM26.uCode_preserves_zero_one.2).trans hL0r
  have hmem : t1.mem = st.mem := hmem1.trans hmem0
  have hbin1 : GuardIn20W t1 L n u B2 rb gb cb gBase qbase bndBase g rr :=
    GuardIn20W.of_mem_eq hbin hmem hN1 hL1
  have hsup1 : AssemblyP1.Noisy5BLGuardRAM15.SupIn t1 L n u B2 rb gb g rr :=
    SupIn.of_mem_eq hsup hmem (hL1.trans hin.hL.symm)
  cases hu : AssemblyP1.Noisy5BLGuardExact.uOK rr with
  | false =>
    have hz : (t1.get outOK).val = 0 := hOK.trans (by simp [hu])
    have hrunB : Runs (.branch outOK (lGuardCodeW n L) failCode) t1
        (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hz (fail_runs t1)
    refine ⟨_, _, Runs.seq hrun0 (Runs.seq hrunU hrunB), by omega, ?_⟩
    rw [fail_val]
    have hpsi : ¬ AssemblyP1.Noisy5BLGuardExact.psiOK hn hL0 hL2 u g rr = true := by
      intro hp
      have := (AssemblyP1.Noisy5BLGuardRAM24.psiOK_big_iff hn hL0 hL2 u g rr h18).mp hp
      rw [hu] at this
      exact Bool.noConfusion this.2
    rw [ite_eq_right hpsi]
  | true =>
    have ho : (t1.get outOK).val = 1 := hOK.trans (by simp [hu])
    obtain ⟨t2, K, hrunL, hKL, hout⟩ :=
      lGuard_runsW hLa hn hL0 hL2 hu6 hgate hgateS t1 g rr hB2def hbin1 hsup1 hCb1 hUw
    have hrunB : Runs (.branch outOK (lGuardCodeW n L) failCode) t1 t2 (1 + K) :=
      Runs.yes (by rw [ho]; norm_num) hrunL
    refine ⟨t2, 1 + 13 + (1 + 111 + (1 + K)), Runs.seq hrun0 (Runs.seq hrunU hrunB),
      by omega, ?_⟩
    rw [hout, ite_eq_right (by omega)]
    have hiff : AssemblyP1.Noisy5BLGuardExact.psiOK hn hL0 hL2 u g rr = true ↔
        allOK L n u hn hL0 g rr = true := by
      rw [AssemblyP1.Noisy5BLGuardRAM24.psiOK_big_iff hn hL0 hL2 u g rr h18]
      simp [hu]
    exact (AssemblyP1.Noisy5BLGuardRAM11.if_eq_if hiff).symm

end AssemblyP1.Noisy5BLGuardRAM33
