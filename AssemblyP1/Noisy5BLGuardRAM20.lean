import AssemblyP1.Noisy5BLGuardRAM19

/-!
# Operational word-RAM refinement of the whole guard assembly, part 2
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM19.lean` chained the gate, `(Q)`, `(V)`, `(UM)`
and primitivity stages into `guardMid_runs`.  This module continues the
whole-guard short-circuit assembly:

* `bndStageBit_runs` restates the `(BND)` stage with an exact `0/1` output
  bit (the walk's output register is tested against `1` with a word
  equality, so the `iff` form of `bndStage_runs` suffices);
* `bndSetup20` loads every register input of the `(BND)` stage from the
  fixed scratch layout;
* `guardBnd_runs` appends `(BND)` to `guardMid_runs` and leaves the
  conjunction bit of the gate, `(Q)`, `(V)`, `(UM)`, primitivity and `(BND)`
  stages in `outOK`, with an explicit `O(nL)` cost.

The memory regions used by `(BND)` (the table `[base, base + 2 GB)`) are
disjoint from every other region read by the guard, so the writes of the
driver do not disturb the later stages.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM20

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (encode_inj encode_ne CntMem AccMem
  ReadsFlat regVal_of_preserves mem_put regVal_put)
open AssemblyP1.Noisy5BLGuardRAM6 (memSafeCode memSafeCode_block Runs.mem_eq)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def load_memVal
  memVal_store_same memVal_store_other lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM19 (ldFrom ldList ldFrom_length ldList_length
  ldFrom_spec ldList_preserves ldList_spec SB SB_add_lt_width
  cellN cellU cellB2 cellRb cellGb cellCb cellGBase cellQBase cellBBase cellFBase
  outOK rLdTmp rArith1 rArith2 rArith3 rArith4 GuardIn gateSetup qSetup vumSetup
  primSetup gateSetupCode qSetupCode vumSetupCode primSetupCode gateVals qVals
  vumVals primVals gateSetup_spec qSetup_spec vumSetup_spec primSetup_spec
  gateCode_preserves gateCode_memSafe qCode6_preserves qCode6_memSafe
  vumCode_preserves_one vumCode_memSafe gOK qOK vOK uOKU pOK failCode succCode
  fail_runs fail_val succ_runs succ_val bPrim afterPrim bUM bV afterVum bQ afterQ
  bGate guardMidCode afterPrim_runs afterVum_runs afterQ_runs guardMid_runs)

/-! ## 1. The `(BND)` stage registers under local names -/

open AssemblyP1.Noisy5BLGuardRAM8 (rN rL rOne rZero rC0 rL59 rRb rGb rOut rRem rBase rS rAi rBi rTwo
  rAcc rCnt)
open AssemblyP1.Noisy5BLGuardRAM7 (rC GB)
open AssemblyP1.Noisy5BLGuardRAM10 (wOK wU wT wDen wPtr wRem wOne wC bndStage
  bndStage_runs bndStage_cost_le)
open AssemblyP1.ResearchQuestions (DNARead)
open AssemblyP1.Noisy5BLGuardPsi (gate gate_eq_true_iff ceilLog2)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val bin_lt_val
  bin_eq_val regVal_execBlock_of_preserves mem_execBlock_of_all preserves_of_all)
open AssemblyP1.Noisy5BLGuardExact (qConjOK vConjOK umConjOK primOK bndConjOK)

/-! ## 2. Extended input bundle -/

/-- The prepared inputs of the `(BND)` extension: the q29 inputs, the
`(BND)` table base and derived setup values in the high scratch region, and
the layout facts that keep the table disjoint from the other regions. -/
structure GuardIn20 {w : ℕ} (st : State w) (L n u : ℕ)
    (B2 rb gb cb gBase qbase bndBase : ℕ)
    (g : DNARead L) (rr : Fin n → DNARead L) : Prop
    extends GuardIn st L n u B2 rb gb cb gBase qbase g rr where
  /-- The register `0` scratch cell also holds `n` in memory. -/
  hMem0 : memVal st cellN = n
  /-- The `rb` scratch cell holds the read base. -/
  hMemRb : memVal st cellRb = rb
  /-- The `gb` scratch cell holds the genome base. -/
  hMemGb : memVal st cellGb = gb
  /-- The high scratch cell `SB + 16` holds `L`. -/
  hMemL : memVal st (SB + 16) = L
  hBndBase : memVal st (SB + 8) = bndBase
  hC0v : memVal st (SB + 9) = 3481 * L
  hL59v : memVal st (SB + 10) = 59 * L
  hBTv : memVal st (SB + 11) = AssemblyP1.Noisy5BLGuardRAM7.bT L u
  hBDenv : memVal st (SB + 12) = AssemblyP1.Noisy5BLGuardRAM7.bDen n L
  hGBv : memVal st (SB + 13) = GB L
  hZero : memVal st (SB + 14) = 0
  hOnev : memVal st (SB + 15) = 1
  /-- The `(BND)` table lies below the read region. -/
  hBndDisjR : bndBase + 2 * GB L ≤ rb
  /-- The read region lies below the genome region. -/
  hDisjG : rb + n * L ≤ gb
  hBndW : bndBase + 2 * GB L < 2 ^ width n L
  hRbW : rb + n * L + L < 2 ^ width n L
  hGbW : gb + L ≤ 2 ^ width n L
  /-- The low scratch cells are below the table. -/
  hLow : 17 ≤ bndBase
  /-- The high scratch region is above the table. -/
  hSB : bndBase + 2 * GB L ≤ SB
  /-- The count table is outside the table. -/
  hCbOut : cb + 4 ≤ bndBase ∨ bndBase + 2 * GB L ≤ cb
  /-- The first letter accumulator interval is outside the table. -/
  hAcc4Out : n * L + 8 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 4
  /-- The second letter accumulator interval is outside the table. -/
  hAcc8Out : n * L + 12 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 8
  /-- The letter accumulator cells fit a word. -/
  hAccW : n * L + 12 < 2 ^ width n L
  /-- The `(Q)` table is outside the table. -/
  hQOut : qbase + 9 * AssemblyP1.Noisy5BLGuardPsi.GQ u ≤ bndBase ∨
    bndBase + 2 * GB L ≤ qbase
  /-- The genome-copy region used by primitivity is outside the table. -/
  hGBaseOut : gBase + 2 * L ≤ bndBase ∨ bndBase + 2 * GB L ≤ gBase

/-! ## 3. The `(BND)` setup block -/

/-- The register loads of the `(BND)` setup (all targets distinct from the
address scratch `rLdTmp = 30`; the value of `rBi = 30` is moved in). -/
def bndLd : List (Reg × ℕ) :=
  [(0, cellN), (1, SB + 16), (2, SB + 15), (3, SB + 14), (8, SB + 9),
   (9, SB + 10), (23, SB + 8), (24, cellRb), (25, cellGb), (29, SB + 11),
   (7, SB + 12), (31, cellU), (28, SB + 14), (26, SB + 8), (27, SB + 13)]

/-- The `(BND)` setup: the loads, then `rBi := rTmp`. -/
def bndSetup20 : List Instr := ldList bndLd ++ [.mov rBi 7]

theorem bndLd_length : bndLd.length = 15 := rfl
theorem bndSetup20_length : bndSetup20.length = 31 := rfl

/-- The values loaded by the `(BND)` setup. -/
def bndVals (n L u base rb gb : ℕ) : Reg → ℕ :=
  fun r => match ([((0 : Reg), n), (1, L), (2, 1), (3, 0), (8, 3481 * L),
    (9, 59 * L), (23, base), (24, rb), (25, gb),
    (29, AssemblyP1.Noisy5BLGuardRAM7.bT L u), (7, AssemblyP1.Noisy5BLGuardRAM7.bDen n L),
    (31, u), (28, 0), (26, base), (27, GB L)] : List (Reg × ℕ)).find? (fun p => p.1 = r) with
    | some p => p.2
    | none => 0

/-- The register inputs of the `(BND)` stage, bundled. -/
structure BndRegs {w : ℕ} (st : State w) (n L u base rb gb : ℕ) : Prop where
  hN : regVal st rN = n
  hLr : regVal st rL = L
  hOne : regVal st rOne = 1
  hZero : regVal st rZero = 0
  hC0 : regVal st rC0 = 3481 * L
  hL59 : regVal st rL59 = 59 * L
  hBase : regVal st rBase = base
  hRb : regVal st rRb = rb
  hGb : regVal st rGb = gb
  hAi : regVal st rAi = AssemblyP1.Noisy5BLGuardRAM7.bT L u
  hBi : regVal st rBi = AssemblyP1.Noisy5BLGuardRAM7.bDen n L
  hTwo : regVal st rTwo = u
  hS0 : regVal st rS = 0
  hOut0 : regVal st rOut = base
  hRem0 : regVal st rRem = GB L

/-- The setup block, split into the load part and the final move. -/
theorem bndSetup20_split {w : ℕ} (st : State w) :
    execBlock bndSetup20 st = (Instr.mov rBi 7).exec (execBlock (ldList bndLd) st) := by
  have h := AssemblyP1.Noisy5BLGuardRAM6.execBlock_append (ldList bndLd) [.mov rBi 7] st
  simp only [bndSetup20, execBlock, List.foldl_cons, List.foldl_nil] at h ⊢
  exact h

/-- A register different from `rBi` is not touched by the final move. -/
theorem bndSetup20_reg {w : ℕ} (st : State w) {q : Reg} (hq : q ≠ rBi) :
    regVal (execBlock bndSetup20 st) q = regVal (execBlock (ldList bndLd) st) q := by
  rw [bndSetup20_split]
  exact at_put_other _ rBi q _ hq

/-- **The `(BND)` setup.**  It loads every register input of the `(BND)`
stage from the fixed scratch layout and leaves the memory untouched. -/
theorem bndSetup20_spec {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) :
    BndRegs (execBlock bndSetup20 st) n L u bndBase rb gb ∧
      (execBlock bndSetup20 st).mem = st.mem := by
  have h := ldList_spec st bndLd (bndVals n L u bndBase rb gb) (by decide) (by decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [bndLd, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact lt_pow_width (by norm_num)
      · exact SB_add_lt_width n L 16 (by norm_num)
      · exact SB_add_lt_width n L 15 (by norm_num)
      · exact SB_add_lt_width n L 14 (by norm_num)
      · exact SB_add_lt_width n L 9 (by norm_num)
      · exact SB_add_lt_width n L 10 (by norm_num)
      · exact SB_add_lt_width n L 8 (by norm_num)
      · exact lt_pow_width (by norm_num)
      · exact lt_pow_width (by norm_num)
      · exact SB_add_lt_width n L 11 (by norm_num)
      · exact SB_add_lt_width n L 12 (by norm_num)
      · exact lt_pow_width (by norm_num)
      · exact SB_add_lt_width n L 14 (by norm_num)
      · exact SB_add_lt_width n L 8 (by norm_num)
      · exact SB_add_lt_width n L 13 (by norm_num))
    (by
      intro r a hr
      simp only [bndLd, List.mem_cons, List.not_mem_nil, or_false] at hr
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
  have hmem : (execBlock bndSetup20 st).mem = st.mem := by
    rw [bndSetup20_split]
    exact funext (fun a => mem_put _ rBi _ a) |>.trans h.2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hmem⟩
  · rw [bndSetup20_reg st (by decide)]; exact h.1 0 0 (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 1 (SB + 16) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 2 (SB + 15) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 3 (SB + 14) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 8 (SB + 9) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 9 (SB + 10) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 23 (SB + 8) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 24 3 (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 25 4 (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 29 (SB + 11) (by decide)
  · rw [bndSetup20_split]
    show regVal ((execBlock (ldList bndLd) st).put rBi ((execBlock (ldList bndLd) st).get 7)) rBi = _
    rw [at_put_same]
    exact h.1 7 (SB + 12) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 31 1 (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 28 (SB + 14) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 26 (SB + 8) (by decide)
  · rw [bndSetup20_reg st (by decide)]; exact h.1 27 (SB + 13) (by decide)

/-! ## 4. Determinism of `Runs` -/

/-- A code run from a fixed state has a unique final state. -/
theorem Runs.det {w : ℕ} {c : Code} {s t u : State w} {j k : ℕ}
    (h1 : Runs c s t j) (h2 : Runs c s u k) : t = u := by
  induction h1 generalizing u k with
  | skip s => cases h2; rfl
  | prim i s => cases h2; rfl
  | seq ha hb iha ihb =>
    cases h2 with
    | seq ha' hb' =>
      have hm : _ = _ := iha ha'
      subst hm
      exact ihb hb'
  | yes hne ha iha =>
    cases h2 with
    | yes _ ha' => exact iha ha'
    | no hz _ => exact absurd hz hne
  | no hz hb ihb =>
    cases h2 with
    | yes hne _ => exact absurd hz hne
    | no _ hb' => exact ihb hb'
  | done hz =>
    cases h2 with
    | done _ => rfl
    | more hne _ _ => exact absurd hz hne
  | more hne hbody hrest ihbody ihrest =>
    cases h2 with
    | done hz => exact absurd hz hne
    | more _ hbody' hrest' =>
      have hm : _ = _ := ihbody hbody'
      subst hm
      exact ihrest hrest'

/-! ## 5. The driver writes only its own region -/

open AssemblyP1.Noisy5BLGuardRAM10 (DrvInv drvLoop drvBody drvStep preLag_runs storeAdv_runs preLag
  storeAdv drvLoop_runs DrvFits drvFits_of_gate)

/-- **The driver frame, one coordinate.**  From the driver invariant at `i`
and the frame at `i`, the body runs in `42 n + 28 L + 65` steps, re-establishes
the invariant at `i+1`, and keeps the frame outside the table prefix
`[base, base + 2(i+1))`. -/
theorem drvStepFrame {w n L u base rb gb : ℕ} (s0 : State w) (st : State w) (g : DNARead L)
    (r : Fin n → DNARead L) (hL0 : 0 < L) (fits : DrvFits (w := w) n L u base rb gb hL0 g r)
    (i : ℕ) (hi : i < GB L) (inv : DrvInv st n L u base rb gb g r hL0 i)
    (fr : ∀ a : ℕ, a < 2 ^ w →
      (∀ j : Fin (GB L), j.val < i → a ≠ base + 2 * j.val ∧ a ≠ base + 2 * j.val + 1) →
      st.mem (encode w a) = s0.mem (encode w a)) :
    ∃ t, Runs drvBody st t (42 * n + 28 * L + 65) ∧
      DrvInv t n L u base rb gb g r hL0 (i + 1) ∧
      (∀ a : ℕ, a < 2 ^ w →
        (∀ j : Fin (GB L), j.val < i + 1 → a ≠ base + 2 * j.val ∧ a ≠ base + 2 * j.val + 1) →
        t.mem (encode w a) = s0.mem (encode w a)) := by
  obtain ⟨t1, hR1, inv1, hmem1, hAcc1, hCnt1⟩ := preLag_runs st g r hL0 fits i hi inv
  have hOut : regVal t1 rOut = base + 2 * i := inv1.hOut
  have hOut0 : base + 2 * i < 2 ^ w := by
    have := fits.hBaseW
    omega
  have hOut1 : base + 2 * i + 1 < 2 ^ w := by
    have := fits.hBaseW
    have h2 : 2 * i + 1 < 2 * GB L := by omega
    omega
  have hOut2 : base + 2 * i + 2 < 2 ^ w := by
    have := fits.hBaseW
    have h2 : 2 * i + 2 ≤ 2 * GB L := by omega
    omega
  have hAccW : regVal t1 rAcc < 2 ^ w := by
    rw [hAcc1]
    have hBig' : 6962 * n * L ≤ 14000 * n * L :=
      Nat.mul_le_mul_right L (Nat.mul_le_mul_right n (by norm_num))
    exact lt_of_le_of_lt (AssemblyP1.Noisy5BLGuardRAM10.bX_le hL0 r _ _ _)
      (lt_of_le_of_lt hBig' fits.hBig)
  have hCntW : regVal t1 rCnt < 2 ^ w := by
    rw [hCnt1]
    exact lt_of_le_of_lt (AssemblyP1.Noisy5BLGuardCost.lagCount_le hL0 g _ _ _) fits.hLw
  have hI1 : i + 1 < 2 ^ w := by
    have := fits.hBaseW
    omega
  obtain ⟨hR2, _hM0, _hM1, hOther, _hOutT, _hST, _hRemT, _hAgr⟩ :=
    storeAdv_runs t1 (base + 2 * i) (regVal t1 rAcc) (regVal t1 rCnt) i (GB L - i)
      hOut rfl rfl inv1.hS inv1.hRem inv1.hOne hOut1 hOut2 hAccW hCntW hI1
  obtain ⟨t, hRt, invt⟩ := drvStep st g r hL0 fits i hi inv
  have hKc : 1 + (42 * n + 28 * L + 51) + 13 = 42 * n + 28 * L + 65 := by ring
  have hRmine : Runs drvBody st (execBlock storeAdv t1) (42 * n + 28 * L + 65) :=
    hKc ▸ Runs.seq hR1 hR2
  have hdet : t = execBlock storeAdv t1 := Runs.det hRt hRmine
  rw [hdet] at invt
  refine ⟨execBlock storeAdv t1, hRmine, invt, ?_⟩
  intro a ha hnin
  have hne0 : encode w a ≠ encode w (base + 2 * i) :=
    encode_ne ha hOut0 (by
      intro h
      exact (hnin ⟨i, hi⟩ (Nat.lt_succ_self i)).1 h)
  have hne1 : encode w a ≠ encode w (base + 2 * i + 1) :=
    encode_ne ha hOut1 (by
      intro h
      exact (hnin ⟨i, hi⟩ (Nat.lt_succ_self i)).2 h)
  rw [hOther _ hne0 hne1, hmem1]
  exact fr a ha (fun j hj => hnin j (by omega))

/-- **The driver frame.**  From the invariant at `i`, the driver runs
`(42 n + 28 L + 66) (GB - i) + 1` steps, leaves the full table invariant,
and changes no cell outside `[base, base + 2 GB)`. -/
theorem drvLoop_frame {w n L u base rb gb : ℕ} (st : State w) (g : DNARead L)
    (r : Fin n → DNARead L) (hL0 : 0 < L) (fits : DrvFits (w := w) n L u base rb gb hL0 g r)
    (i : ℕ) (inv : DrvInv st n L u base rb gb g r hL0 i) :
    ∃ t K, Runs drvLoop st t K ∧
      K = (42 * n + 28 * L + 66) * (GB L - i) + 1 ∧
      DrvInv t n L u base rb gb g r hL0 (GB L) ∧
      (∀ a : ℕ, a < 2 ^ w →
        (∀ j : Fin (GB L), a ≠ base + 2 * j.val ∧ a ≠ base + 2 * j.val + 1) →
        t.mem (encode w a) = st.mem (encode w a)) := by
  have aux : ∀ k, k ≤ GB L → ∀ (s : State w) (ii : ℕ), ii + k = GB L →
      DrvInv s n L u base rb gb g r hL0 ii →
      (∀ a : ℕ, a < 2 ^ w →
        (∀ j : Fin (GB L), j.val < ii → a ≠ base + 2 * j.val ∧ a ≠ base + 2 * j.val + 1) →
        s.mem (encode w a) = st.mem (encode w a)) →
      ∃ t K, Runs drvLoop s t K ∧
        K = (42 * n + 28 * L + 66) * k + 1 ∧
        DrvInv t n L u base rb gb g r hL0 (GB L) ∧
        (∀ a : ℕ, a < 2 ^ w →
          (∀ j : Fin (GB L), a ≠ base + 2 * j.val ∧ a ≠ base + 2 * j.val + 1) →
          t.mem (encode w a) = st.mem (encode w a)) := by
    intro k
    induction k with
    | zero =>
      intro hk s ii hik invs fr
      have hii : ii = GB L := by omega
      subst hii
      have hz : regVal s rRem = 0 := by rw [invs.hRem]; omega
      refine ⟨s, 1, Runs.done hz, by ring, invs, ?_⟩
      intro a ha hnin
      exact fr a ha (fun j _ => hnin j)
    | succ k ih =>
      intro hk s ii hik invs fr
      have hk' : k ≤ GB L := by omega
      have hpos : 0 < GB L := by
        have := fits.hL2
        unfold GB
        omega
      have hi : ii < GB L := by omega
      have hne : regVal s rRem ≠ 0 := by
        rw [invs.hRem]
        omega
      obtain ⟨t, hR, invt, frt⟩ := drvStepFrame st s g r hL0 fits ii hi invs fr
      have he : ii + 1 = GB L - k := by omega
      have hinvt : DrvInv t n L u base rb gb g r hL0 (GB L - k) := by
        rwa [he] at invt
      rw [he] at frt
      obtain ⟨t', K', hR', hK', inv', fr'⟩ := ih hk' t (GB L - k) (by omega) hinvt frt
      refine ⟨t', 1 + (42 * n + 28 * L + 65) + K',
        Runs.more hne hR hR', ?_, inv', fr'⟩
      rw [hK']
      ring
  have hik : i ≤ GB L := inv.hi
  exact aux (GB L - i) (by omega) st i (by omega) inv (fun a _ _ => rfl)

/-! ## 6. The `(BND)` stage with its memory frame -/

open AssemblyP1.Noisy5BLGuardRAM7 (bndLoop bndCoord BLoopInv bndLoop_conj)
open AssemblyP1.Noisy5BLGuardRAM10 (bndSetup bndSetup_runs)

/-- The `(BND)` walk is store-free. -/
theorem memSafeCode_bndLoop : memSafeCode bndLoop := by
  unfold bndLoop bndCoord
  exact ⟨memSafeCode_block (is := AssemblyP1.Noisy5BLGuardRAM7.bndLoad) (by decide),
    ⟨memSafeCode_block (is := AssemblyP1.Noisy5BLGuardRAM7.bndAbs) (by decide),
     ⟨memSafeCode_block (is := AssemblyP1.Noisy5BLGuardRAM7.bndCmp) (by decide),
      memSafeCode_block (is := AssemblyP1.Noisy5BLGuardRAM7.bndMul) (by decide)⟩⟩⟩

/-- **The `(BND)` stage, framed.**  Same as `bndStage_runs`, plus: every cell
outside the table `[base, base + 2 GB)` is unchanged. -/
theorem bndStage_runs_frame {n L u base rb gb : ℕ} (hgate : gate L u n = true)
    (hL : 2 ≤ L) (hu : 3 ≤ u) (hn : 0 < n) (hL0 : 0 < L)
    (g : DNARead L) (r : Fin n → DNARead L) (st : State (width n L))
    (hN : regVal st rN = n) (hLr : regVal st rL = L) (hOne : regVal st rOne = 1)
    (hZero : regVal st rZero = 0) (hC0 : regVal st rC0 = 3481 * L)
    (hL59 : regVal st rL59 = 59 * L) (hBase : regVal st rBase = base)
    (hRb : regVal st rRb = rb) (hGb : regVal st rGb = gb)
    (hAi : regVal st rAi = AssemblyP1.Noisy5BLGuardRAM7.bT L u)
    (hBi : regVal st rBi = AssemblyP1.Noisy5BLGuardRAM7.bDen n L)
    (hTwo : regVal st rTwo = u) (hS0 : regVal st rS = 0)
    (hOut0 : regVal st rOut = base) (hRem0 : regVal st rRem = GB L)
    (hRbW : rb + n * L + L < 2 ^ width n L)
    (hGbW : gb + L ≤ 2 ^ width n L)
    (hBaseW : base + 2 * GB L < 2 ^ width n L)
    (hDisjR : base + 2 * GB L ≤ rb) (hDisjG : rb + n * L ≤ gb)
    (hReads : ReadsFlat st rb r) (hGenome : AssemblyP1.Noisy5BLGuardRAM9.GenomeFlat st gb g) :
    ∃ t K, Runs bndStage st t K ∧ K = (42 * n + 28 * L + 114) * GB L + 25 ∧
      (regVal t wOK = 1 ↔ AssemblyP1.Noisy5BLGuardExact.bndConjOK hn hL0 u g r = true) ∧
      (∀ a : ℕ, a < 2 ^ width n L →
        (∀ j : Fin (GB L), a ≠ base + 2 * j.val ∧ a ≠ base + 2 * j.val + 1) →
        t.mem (encode (width n L) a) = st.mem (encode (width n L) a)) := by
  have fits := drvFits_of_gate hgate hL hu g r hL0 hRbW hGbW hBaseW hDisjR hDisjG
  have inv0 : DrvInv st n L u base rb gb g r hL0 0 :=
    ⟨hN, hLr, hOne, hZero, hC0, hL59, hBase, hRb, hGb, hAi, hBi, hTwo, hS0,
     by rw [hOut0]; ring, by rw [hRem0]; omega, by omega, hReads, hGenome,
     fun j hj => by omega⟩
  obtain ⟨t1, K1, hR1, hK1, inv1, hfr1⟩ := drvLoop_frame st g r hL0 fits 0 inv0
  set t2 : State (width n L) := execBlock bndSetup t1 with ht2
  obtain ⟨hR2, hT2, hDen2, hU2, hC2, hPtr2, hRem2, hOK2, hOne2, hAgr2⟩ :=
    bndSetup_runs t1 n L u base inv1.hAi inv1.hBi inv1.hTwo inv1.hC0 inv1.hN inv1.hBase
      inv1.hLr inv1.hOne fits.hw16
      (by
        have h1 : GB L ≤ 2 * GB L := by omega
        have h2 : 2 * GB L ≤ base + 2 * GB L := Nat.le_add_left _ _
        have h3 : (L - 1) * 16 = GB L := by unfold GB; ring
        rw [h3]
        exact lt_of_le_of_lt (le_trans h1 h2) fits.hBaseW)
      (by
        have h : 3481 * L * n ≤ 14000 * n * L := by
          rw [show 3481 * L * n = 3481 * (n * L) by ring,
            show 14000 * n * L = 14000 * (n * L) by ring]
          exact Nat.mul_le_mul_right _ (by norm_num)
        exact lt_of_le_of_lt h fits.hBig)
      fits.hw1
  have htab2 : AssemblyP1.Noisy5BLGuardRAM7.BTabMem t2 base hL0 g r := by
    have hm2 : t2.mem = t1.mem :=
      Runs.mem_eq hR2 (memSafeCode_block (by decide))
    intro j
    rw [hm2]
    exact (inv1.btab rfl) j
  have invB : BLoopInv t2 n L u base g r hL0 0 1 :=
    ⟨inv1.hN, inv1.hLr, hU2, hC2, hT2, hDen2, hOne2, hPtr2, hRem2, hOK2,
     by
      rw [ite_eq_left (by intro j hj; omega)],
     htab2, by omega⟩
  obtain ⟨t3, K3, hR3, hK3, hiff, hRem3, hPtr3⟩ :=
    bndLoop_conj t2 g r hgate hL hu hn hL0 hBaseW 0 1 invB
  have hRun : Runs bndStage st t3 ((42 * n + 28 * L + 114) * GB L + 25) := by
    have h := Runs.seq hR1 (Runs.seq hR2 hR3)
    have hK : 1 + K1 + (1 + 21 + K3) = (42 * n + 28 * L + 114) * GB L + 25 := by
      rw [hK1, hK3, Nat.sub_zero]
      ring
    exact hK ▸ h
  refine ⟨t3, _, hRun, rfl, hiff, ?_⟩
  intro a ha hnin
  have hm3 : t3.mem = t2.mem := Runs.mem_eq hR3 memSafeCode_bndLoop
  have hm2 : t2.mem = t1.mem := Runs.mem_eq hR2 (memSafeCode_block (by decide))
  rw [hm3, hm2]
  exact hfr1 a ha hnin


/-! ## 7. Memory transfer across the table build -/

theorem frame_low {base B a : ℕ} (ha : a < base) (j : Fin B) :
    a ≠ base + 2 * j.val ∧ a ≠ base + 2 * j.val + 1 := by omega

theorem frame_high {base B a : ℕ} (ha : base + 2 * B ≤ a) (j : Fin B) :
    a ≠ base + 2 * j.val ∧ a ≠ base + 2 * j.val + 1 := by
  have := j.isLt
  omega

/-- A memory cell outside the table keeps its value. -/
theorem memVal_frame {w : ℕ} {st t : State w} {base B : ℕ}
    (hfr : ∀ a : ℕ, a < 2 ^ w →
      (∀ j : Fin B, a ≠ base + 2 * j.val ∧ a ≠ base + 2 * j.val + 1) →
      t.mem (encode w a) = st.mem (encode w a))
    {a : ℕ} (ha : a < 2 ^ w) (hout : a < base ∨ base + 2 * B ≤ a) :
    memVal t a = memVal st a := by
  unfold memVal
  rw [hfr a ha (by rcases hout with h | h; exact frame_low h; exact frame_high h)]

/-- A memory word outside the table keeps its value. -/
theorem mem_frame {w : ℕ} {st t : State w} {base B : ℕ}
    (hfr : ∀ a : ℕ, a < 2 ^ w →
      (∀ j : Fin B, a ≠ base + 2 * j.val ∧ a ≠ base + 2 * j.val + 1) →
      t.mem (encode w a) = st.mem (encode w a))
    {a : ℕ} (ha : a < 2 ^ w) (hout : a < base ∨ base + 2 * B ≤ a) :
    t.mem (encode w a) = st.mem (encode w a) :=
  hfr a ha (by rcases hout with h | h; exact frame_low h; exact frame_high h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
/-- `GuardIn` transfers across a table write that avoids all its regions. -/
theorem GuardIn.of_frame {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    {st t : State (width n L)} {g : DNARead L} {rr : Fin n → DNARead L}
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hfr : ∀ a : ℕ, a < 2 ^ width n L →
      (∀ j : Fin (GB L), a ≠ bndBase + 2 * j.val ∧ a ≠ bndBase + 2 * j.val + 1) →
      t.mem (encode (width n L) a) = st.mem (encode (width n L) a))
    (hLow : 17 ≤ bndBase) (hSB : bndBase + 2 * GB L ≤ SB)
    (hDisjR : bndBase + 2 * GB L ≤ rb) (hDisjG : rb + n * L ≤ gb)
    (hRbW : rb + n * L + L < 2 ^ width n L) (hGbW : gb + L ≤ 2 ^ width n L)
    (hGw : gBase + 2 * L < 2 ^ width n L)
    (hCbOut : cb + 4 ≤ bndBase ∨ bndBase + 2 * GB L ≤ cb)
    (hAcc4Out : n * L + 8 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 4)
    (hAcc8Out : n * L + 12 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 8)
    (hAccW : n * L + 12 < 2 ^ width n L)
    (hQOut : qbase + 9 * AssemblyP1.Noisy5BLGuardPsi.GQ u ≤ bndBase ∨
      bndBase + 2 * GB L ≤ qbase)
    (hQw : qbase + 9 * AssemblyP1.Noisy5BLGuardPsi.GQ u < 2 ^ width n L)
    (hGBaseOut : gBase + 2 * L ≤ bndBase ∨ bndBase + 2 * GB L ≤ gBase)
    (hN : regVal t 0 = n) (hL : regVal t 1 = L) :
    GuardIn t L n u B2 rb gb cb gBase qbase g rr := by
  have hcell : ∀ a : ℕ, a < 17 → a < 2 ^ width n L := fun a ha => lt_pow_width (by omega)
  have hSBcell : ∀ k : ℕ, k < 32 → SB + k < 2 ^ width n L := fun k hk => SB_add_lt_width n L k hk
  have hlow : ∀ a : ℕ, a < 17 → a < bndBase ∨ bndBase + 2 * GB L ≤ a :=
    fun a ha => Or.inl (by omega)
  have hhigh : ∀ a : ℕ, SB ≤ a → a < bndBase ∨ bndBase + 2 * GB L ≤ a :=
    fun a ha => Or.inr (le_trans hSB ha)
  refine ⟨hN, hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [memVal_frame hfr (hcell 1 (by norm_num)) (hlow 1 (by norm_num))]
    exact hin.hU
  · rw [memVal_frame hfr (hSBcell 0 (by norm_num)) (hhigh SB (by omega))]
    exact hin.hCb
  · rw [memVal_frame hfr (hSBcell 1 (by norm_num)) (hhigh (SB + 1) (by omega))]
    exact hin.hGBase
  · rw [memVal_frame hfr (hSBcell 2 (by norm_num)) (hhigh (SB + 2) (by omega))]
    exact hin.hQBase
  · rw [memVal_frame hfr (hSBcell 3 (by norm_num)) (hhigh (SB + 3) (by omega))]
    exact hin.hNL4
  · rw [memVal_frame hfr (hSBcell 4 (by norm_num)) (hhigh (SB + 4) (by omega))]
    exact hin.hNL8
  · rw [memVal_frame hfr (hSBcell 5 (by norm_num)) (hhigh (SB + 5) (by omega))]
    exact hin.hU2
  · rw [memVal_frame hfr (hSBcell 7 (by norm_num)) (hhigh (SB + 7) (by omega))]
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
        bndBase + 2 * GB L ≤ rb + a.val * L + b.val :=
      Or.inr (by have := a.isLt; have := b.isLt; omega)
    rw [mem_frame hfr hlt hout]
    exact hin.hReads a b
  · intro j
    have hout : gb + j.val < bndBase ∨ bndBase + 2 * GB L ≤ gb + j.val :=
      Or.inr (by have := j.isLt; omega)
    rw [mem_frame hfr (by have := j.isLt; omega) hout]
    exact hin.hGenome j
  · intro j
    have hout : gBase + j.val < bndBase ∨ bndBase + 2 * GB L ≤ gBase + j.val := by
      rcases hGBaseOut with h | h
      · exact Or.inl (by have := j.isLt; omega)
      · exact Or.inr (by have := j.isLt; omega)
    rw [mem_frame hfr (by have := j.isLt; omega) hout]
    exact hin.hGMem j
  · intro a
    have hout : cb + a.val < bndBase ∨ bndBase + 2 * GB L ≤ cb + a.val := by
      rcases hCbOut with h | h
      · exact Or.inl (by have := a.isLt; omega)
      · exact Or.inr (by have := a.isLt; omega)
    rw [mem_frame hfr (by have := a.isLt; have := hin.hCb4; omega) hout]
    exact hin.hCnt a
  · obtain ⟨h1, h2⟩ := hin.hAcc
    constructor
    · intro a
      have hout : n * L + 4 + a.val < bndBase ∨ bndBase + 2 * GB L ≤ n * L + 4 + a.val := by
        rcases hAcc4Out with h | h
        · exact Or.inl (by have := a.isLt; omega)
        · exact Or.inr (by have := a.isLt; omega)
      rw [mem_frame hfr (by have := a.isLt; omega) hout]
      exact h1 a
    · intro a
      have hout : n * L + 8 + a.val < bndBase ∨ bndBase + 2 * GB L ≤ n * L + 8 + a.val := by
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

/-- `GuardIn` is determined by the memory image plus the two register values. -/
theorem GuardIn.of_mem_eq {L n u B2 rb gb cb gBase qbase : ℕ}
    {st t : State (width n L)} {g : DNARead L} {rr : Fin n → DNARead L}
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hmem : t.mem = st.mem)
    (hN : regVal t 0 = n) (hL : regVal t 1 = L) :
    GuardIn t L n u B2 rb gb cb gBase qbase g rr := by
  refine ⟨hN, hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [memVal_def, hmem]; exact hin.hU
  · rw [memVal_def, hmem]; exact hin.hCb
  · rw [memVal_def, hmem]; exact hin.hGBase
  · rw [memVal_def, hmem]; exact hin.hQBase
  · rw [memVal_def, hmem]; exact hin.hNL4
  · rw [memVal_def, hmem]; exact hin.hNL8
  · rw [memVal_def, hmem]; exact hin.hU2
  · rw [memVal_def, hmem]; exact hin.hOne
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

/-! ## 8. The equality test and the guard reload -/

/-- Test the `(BND)` bit against `1`. -/
def bndEqTest : List Instr := [.imm 7 1, .bin .eq 7 wOK 7]

theorem bndEqTest_length : bndEqTest.length = 2 := rfl

theorem bndEqTest_runs {L n : ℕ} (st : State (width n L)) :
    Runs (block bndEqTest) st (execBlock bndEqTest st) 5 := by
  have h := block_runs bndEqTest st
  rwa [show 2 * bndEqTest.length + 1 = 5 by rw [bndEqTest_length]] at h

set_option maxRecDepth 8000 in
theorem bndEqTest_val {L n : ℕ} (st : State (width n L)) :
    regVal (execBlock bndEqTest st) 7 = (if regVal st wOK = 1 then 1 else 0) := by
  have e0 : execBlock (bndEqTest.take 1) st = (Instr.imm 7 1).exec st := by
    rw [execBlock_succ bndEqTest st 0 (by rw [bndEqTest_length]; omega)]
    rfl
  have e1 : execBlock bndEqTest st = (Instr.bin .eq 7 wOK 7).exec (execBlock (bndEqTest.take 1) st) := by
    have h := execBlock_succ bndEqTest st 1 (by rw [bndEqTest_length]; omega)
    rwa [show bndEqTest.take (1 + 1) = bndEqTest from
      List.take_of_length_le (by rw [bndEqTest_length])] at h
  rw [e1]
  refine bin_eq_val _ 7 wOK 7 (regVal st wOK) 1 ?_ ?_ (one_lt_pow_width n L)
  · rw [e0]
    rw [show (Instr.imm 7 1).exec st = st.put 7 (encode (width n L) 1) from rfl, regVal_put]
    rw [ite_eq_right (by decide)]
  · rw [e0]; exact imm_val _ _ _ (one_lt_pow_width n L)

/-- The guard reload: restore the registers `0` and `1` from the scratch
cells after the table build. -/
def guardLd : List (Reg × ℕ) := [(0, cellN), (1, SB + 16)]

theorem guardLd_length : guardLd.length = 2 := rfl

theorem guardLd_spec {L n : ℕ} (st : State (width n L))
    (h0 : memVal st cellN = n) (h1 : memVal st (SB + 16) = L) :
    regVal (execBlock (ldList guardLd) st) 0 = n ∧
      regVal (execBlock (ldList guardLd) st) 1 = L ∧
      (execBlock (ldList guardLd) st).mem = st.mem := by
  have h := ldList_spec st guardLd (fun r => if r = 0 then n else L) (by decide) (by decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [guardLd, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact lt_pow_width (by norm_num)
      · exact SB_add_lt_width n L 16 (by norm_num))
    (by
      intro r a hr
      simp only [guardLd, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h0]; rfl
      · rw [h1]; rfl)
  refine ⟨?_, ?_, h.2⟩
  · exact (h.1 0 cellN (by decide)).trans (by simp)
  · exact (h.1 1 (SB + 16) (by decide)).trans (by simp)

end AssemblyP1.Noisy5BLGuardRAM20
