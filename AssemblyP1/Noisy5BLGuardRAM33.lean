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
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM6 (memSafeCode_block)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal lt_pow_width one_lt_pow_width)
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
    (hRbW : rb + n * L + L < 2 ^ width n L) (hGbW : gb + L < 2 ^ width n L)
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

end AssemblyP1.Noisy5BLGuardRAM33
