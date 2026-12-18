import AssemblyP1.Noisy5BLGuardRAM23

/-!
# Operational word-RAM refinement of the whole guard assembly, part 6
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

The q33 packet: the `(S)` chain and the `L`-conditional guard without the
strong gate at the bumped exponent `u + 34`.

* `GateFacts.of_gateSmall`: the `(S)` chain's width and size bundle follows
  from the weak gate `gateSmall` at any exponent `34 <= u` (in particular at
  `u + 34`), using q32's `gateSmall_facts`;
* `sBranch_runsW`: the `(S)` branch at `u + 34` from `gateSmall` there
  instead of `gate L (u + 34) n`;
* `lGuard_runsW`: the `L`-conditional guard with `gateSmall` at `u + 34`
  instead of the strong gate there (the strong gate at `u` is still needed
  by the `(BND)`/`(Q)`/`(V)`/`(UM)` branch, and is a conjunct of `psiOK`).

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM24

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (encode_inj encode_ne ReadsFlat CntMem AccMem
  regVal_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_lt_val
  regVal_execBlock_of_preserves mem_execBlock_of_all preserves_of_all VumFits
  vumFits_of_gate mulP mulPle lePw_of_pow)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ mov_val)
open AssemblyP1.Noisy5BLGuardRAM7 (GB)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn memVal memVal_def memVal_store_same
  memVal_store_other load_memVal lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM18 (sConjCode sConj_runs sConj_runsW)
open AssemblyP1.Noisy5BLGuardRAM19 (SB SB_add_lt_width ldList ldList_length cellN outOK
  GuardIn)
open AssemblyP1.Noisy5BLGuardRAM20 (GuardIn20 GuardIn.of_mem_eq)
open AssemblyP1.Noisy5BLGuardRAM21 (bndGuardCode bndGuard_runs allOK midOK)
open AssemblyP1.Noisy5BLGuardRAM22 (sBranchCode bumpU bumpU_runs bumpU_spec
  mem_eq_of_memVal_eq lGuardCode testL17 testL17_runs testL17_val rLt SupIn.of_mem_eq
  GuardIn20.of_mem_eq)
open AssemblyP1.Noisy5BLGuardRAM23 (gateSmall_facts gateSmall_facts_at_u34
  vumFits_at_u34_of_gateSmall)
open AssemblyP1.Noisy5BLGuardCost (GateFacts Pw pw_pow_lt_width add_le_pw_succ two_mul_pw_le
  const_le_pw le_pw_of_le two_le_pw)
open AssemblyP1.Noisy5BLGuardQ7 (SconjSmall gateSmall gateSmall_eq_true_iff)
open AssemblyP1.Noisy5BLGuardPsi (gate gate_eq_true_iff ceilLog2 GQ)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum psiOK smallConjOK smallConjOK_iff
  primOK uOK vConjOK)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.ResearchQuestions (DNARead)

/-! ## 1. The `(S)` bundle from the weak gate -/

/-- `GateFacts` from `gateSmall` at an exponent at least `34`: the width
facts are q32's `gateSmall_facts`, and the three arithmetic consequences
`u <= n`, `L <= n`, `L (u + ceil(log2 L) + 3) <= n` follow from the weak
gate's product bound. -/
theorem GateFacts.of_gateSmall {n L u : ℕ} (hgate : gateSmall L u n = true)
    (hL : 2 ≤ L) (hu : 34 ≤ u) : GateFacts n L u := by
  have h7 := gateSmall_facts hgate hL hu
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h235⟩ := h7
  have hg : 10 ^ 6 * L * (u + ceilLog2 L + 1) ≤ n := (gateSmall_eq_true_iff L u n).mp hgate
  have huN : u ≤ n := by
    calc u ≤ u + ceilLog2 L + 1 := by omega
      _ = 1 * (u + ceilLog2 L + 1) := by ring
      _ ≤ L * (u + ceilLog2 L + 1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 10 ^ 6 * (L * (u + ceilLog2 L + 1)) :=
          Nat.le_mul_of_pos_left _ (by norm_num : 0 < 10 ^ 6)
      _ = 10 ^ 6 * L * (u + ceilLog2 L + 1) := by ring
      _ ≤ n := hg
  have hLN : L ≤ n := by
    calc L = L * 1 := by ring
      _ ≤ L * (u + ceilLog2 L + 1) := Nat.mul_le_mul_left L (by omega)
      _ ≤ 10 ^ 6 * (L * (u + ceilLog2 L + 1)) :=
          Nat.le_mul_of_pos_left _ (by norm_num : 0 < 10 ^ 6)
      _ = 10 ^ 6 * L * (u + ceilLog2 L + 1) := by ring
      _ ≤ n := hg
  have hLc : L * (u + ceilLog2 L + 3) ≤ n := by
    calc L * (u + ceilLog2 L + 3)
        ≤ L * (10 ^ 6 * (u + ceilLog2 L + 1)) := by
          apply Nat.mul_le_mul_left
          have : u + ceilLog2 L + 3 ≤ 10 ^ 6 * (u + ceilLog2 L + 1) := by
            have := Nat.le_mul_of_pos_left (u + ceilLog2 L + 1) (by norm_num : 0 < 10 ^ 6)
            omega
          exact this
      _ = 10 ^ 6 * L * (u + ceilLog2 L + 1) := by ring
      _ ≤ n := hg
  exact ⟨hW, hn0, hnP, hLP, hnLP, huP, h235, huN, hLN, hLc⟩

/-! ## 2. The `(S)` branch without the strong gate at `u + 34` -/

theorem sBranch_runsW {L n u B2 rb gb cb : ℕ} (hn : 0 < n) (hL0 : 0 < L)
    (hL2 : 2 ≤ L) (hu6 : 6 ≤ u) (h17 : L ≤ 17)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hin : SupIn st L n u B2 rb gb g rr)
    (hNr : regVal st 0 = n)
    (hCb : memVal st (SB + 0) = cb) (hCb4 : cb + 4 ≤ 2 ^ width n L) (hCb1 : 1 < cb)
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hAccW : n * L + 12 < 2 ^ width n L)
    (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs sBranchCode st t K ∧ K ≤ 200000 * (n * L + 1) ∧
      regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0) := by
  have hrun0 : Runs (block bumpU) st (execBlock bumpU st) 17 := bumpU_runs st
  have hCbW : cb < 2 ^ width n L := by omega
  obtain ⟨hm1, hV2, h17r, hL1, hN1, hframe⟩ :=
    bumpU_spec st hin.hU hUw hCb hCbW
  have hin34 : SupIn (execBlock bumpU st) L n (u + 34) B2 rb gb g rr := by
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
  have hCnt0 : CntMem (execBlock bumpU st) cb (fun a => readCount g a) := by
    intro a
    rw [mem_eq_of_memVal_eq (hframe (cb + a.val) (by have := hCb4; omega)
      (by have := hCb1; omega))]
    exact hCnt a
  have hAcc0 : AccMem (execBlock bumpU st) (n * L + 4) (n * L + 8)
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
  have hfits : VumFits n L (u + 34) rr g := vumFits_at_u34_of_gateSmall hgateS hL2 hu6 rr g
  obtain ⟨t, K, hrunS, hK, hout⟩ :=
    sConj_runsW hn hL0 hL2 (execBlock bumpU st) g rr cb (GateFacts.of_gateSmall hgateS hL2 (by omega)) (by omega) h17 B2 rb gb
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

theorem lGuard_runsW {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu6 : 6 ≤ u)
    (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs lGuardCode st t K ∧ K ≤ 400000 * (n * L + 1) ∧
      regVal t outOK = (if L ≤ 17 then
          (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)
        else (if allOK L n u hn hL0 g rr then 1 else 0)) := by
  have hrun0 := testL17_runs st
  have hmem0 : (execBlock testL17 st).mem = st.mem :=
    mem_execBlock_of_all testL17 st (by decide)
  have hN0 : regVal (execBlock testL17 st) 0 = n :=
    (regVal_execBlock_of_preserves testL17 st 0 (by decide)).trans hbin.hN
  have hL0r : regVal (execBlock testL17 st) 1 = L :=
    (regVal_execBlock_of_preserves testL17 st 1 (by decide)).trans hbin.hL
  have hbin0 : GuardIn20 (execBlock testL17 st) L n u B2 rb gb cb gBase qbase bndBase g rr :=
    GuardIn20.of_mem_eq hbin hmem0 hN0 hL0r
  have hsup0 : SupIn (execBlock testL17 st) L n u B2 rb gb g rr :=
    SupIn.of_mem_eq hsup hmem0
      (regVal_execBlock_of_preserves testL17 st 1 (by decide))
  have hCb0 : memVal (execBlock testL17 st) (SB + 0) = cb := by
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
      sBranch_runsW hn hL0 hL2 hu6 h17 hgateS (execBlock testL17 st) g rr hB2def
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
      bndGuard_runs hn hL0 hL2 hu6 hgate (execBlock testL17 st) g rr
        (GuardIn.of_mem_eq hin hmem0 hN0 hL0r) hbin0
    refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.no hzero' hrun1), ?_, ?_⟩
    · omega
    · rw [hout1, ite_eq_right h17]

/-! ## 3. The `psiOK` interface of the branch output -/

/-- On the small branch `psiOK` is exactly the conjunction the guard has to
compute there: the three common bits, the `(U')` bit and the `(S)` bit at
`u + 34` (which `lGuard_runsW` leaves in `outOK`). -/
theorem psiOK_small_iff {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ)
    (g : DNARead L) (r : Fin n → DNARead L) (h17 : L ≤ 17) :
    psiOK hn hL hL2 u g r = true ↔
      gate L u n = true ∧ primOK g = true ∧ vConjOK hn (u + 2) g r = true ∧
        uOK r = true ∧ SconjSmall hL hL2 (u + 34) n g r := by
  have hc := smallConjOK_iff hn hL hL2 (u + 34) g r
  unfold psiOK
  rw [ite_eq_left h17, ite_eq_right (by omega)]
  simp only [Bool.and_eq_true]
  tauto

/-- On the large branch `psiOK` is exactly `allOK` (gate, `(Q)`, `(V)`,
`(UM)`, primitivity and `(BND)`) together with `(U')`; `lGuard_runsW` leaves
`allOK` in `outOK`. -/
theorem psiOK_big_iff {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ)
    (g : DNARead L) (r : Fin n → DNARead L) (h18 : 18 ≤ L) :
    psiOK hn hL hL2 u g r = true ↔ allOK L n u hn hL g r = true ∧ uOK r = true := by
  unfold psiOK allOK midOK
  rw [ite_eq_right (by omega), ite_eq_left h18]
  simp only [Bool.and_eq_true]
  tauto

/-! ## 4. The layout with the scratch region below the `(BND)` table -/

/-- The address-only layout fields of `GuardIn20`, with the scratch region
moved below the `(BND)` table: `SB + 32 <= bndBase` instead of
`bndBase + 2 * GB L <= SB`.  This is the direction that can be met for every
admissible `n, L`; the fields are exactly those of `GuardIn20` (and
`GuardIn`) that constrain addresses. -/
structure ScratchBelowLayout (n L u bndBase rb gb cb qbase gBase : ℕ) : Prop where
  hLow : 17 ≤ bndBase
  hSB : SB + 32 ≤ bndBase
  hBndDisjR : bndBase + 2 * GB L ≤ rb
  hDisjG : rb + n * L ≤ gb
  hBndW : bndBase + 2 * GB L < 2 ^ width n L
  hRbW : rb + n * L + L < 2 ^ width n L
  hGbW : gb + L ≤ 2 ^ width n L
  hCbOut : cb + 4 ≤ bndBase ∨ bndBase + 2 * GB L ≤ cb
  hAcc4Out : n * L + 8 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 4
  hAcc8Out : n * L + 12 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 8
  hAccW : n * L + 12 < 2 ^ width n L
  hQOut : qbase + 9 * GQ u ≤ bndBase ∨ bndBase + 2 * GB L ≤ qbase
  hQw : qbase + 9 * GQ u < 2 ^ width n L
  hGBaseOut : gBase + 2 * L ≤ bndBase ∨ bndBase + 2 * GB L ≤ gBase
  hGw : gBase + 2 * L < 2 ^ width n L

/-- The explicit scratch-below layout: the table sits just above `SB` and
above every low region, the read and genome regions above it. -/
def scratchBelowBase (n L u : ℕ) : ℕ :=
  SB + 32 + (n * L + 16) + (2 * L + 32) + (22 + 9 * GQ u)

set_option maxHeartbeats 800000 in
/-- **The layout is not vacuous in the corrected direction.**  For every
admissible `n, L` (the `GateFacts` bundle) there are `bndBase`, `rb`, `gb`,
`cb`, `qbase`, `gBase` satisfying every address field of `GuardIn20` with the
scratch region below the table.  This is the arithmetic core of packet item
(3); it does not construct a state nor port the `Runs` theorems. -/
theorem exists_scratchBelowLayout {n L u : ℕ} (hF : GateFacts n L u) :
    ∃ bndBase rb gb cb qbase gBase : ℕ,
      ScratchBelowLayout n L u bndBase rb gb cb qbase gBase := by
  have hW := hF.hW
  have hP2 : 2 ≤ Pw n L := lePw_of_pow hW
  have hPpos : 0 < Pw n L := by omega
  have hP35 : (2 : ℕ) ^ 35 ≤ Pw n L := hF.h235
  have hP301 : 301 ≤ Pw n L := (by norm_num : 301 ≤ 2 ^ 35).trans hP35
  -- the four summand bounds
  have hSB3 : SB + 32 ≤ Pw n L ^ 3 := by
    have h1 : SB + 32 ≤ (2 : ℕ) ^ 105 := by unfold SB; norm_num
    have h2 : (2 : ℕ) ^ 105 ≤ Pw n L ^ 3 := by
      have h := Nat.pow_le_pow_left hP35 3
      rwa [show ((2 : ℕ) ^ 35) ^ 3 = 2 ^ 105 by rw [← pow_mul]] at h
    exact h1.trans h2
  have hnL2 : n * L + 16 ≤ Pw n L ^ 2 := by
    have h16 : 16 ≤ Pw n L := (by norm_num : 16 ≤ 2 ^ 35).trans hP35
    calc n * L + 16 ≤ Pw n L + Pw n L := by
          have := hF.hnLP; omega
      _ = Pw n L * 2 := by ring
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_left _ hP2
      _ = Pw n L ^ 2 := by ring
  have h2L2 : 2 * L + 32 ≤ Pw n L ^ 2 := by
    have h3 : 3 ≤ Pw n L := by omega
    calc 2 * L + 32 ≤ Pw n L + Pw n L + Pw n L := by
          have := hF.hLP
          have h32 : 32 ≤ Pw n L := le_trans (by norm_num : 32 ≤ 301) hP301
          omega
      _ = 3 * Pw n L := by ring
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul (by omega) le_rfl
      _ = Pw n L ^ 2 := by ring
  have hGQ2 : 22 + 9 * GQ u ≤ Pw n L ^ 2 := by
    have huP := hF.huP
    have hGQ : GQ u ≤ 6 * Pw n L + 25 := by
      unfold GQ
      nlinarith
    calc 22 + 9 * GQ u ≤ 22 + 9 * (6 * Pw n L + 25) := by
          exact Nat.add_le_add_left (Nat.mul_le_mul_left 9 hGQ) 22
      _ = 54 * Pw n L + 247 := by ring
      _ ≤ 55 * Pw n L := by
          have h247 : 247 ≤ Pw n L := le_trans (by norm_num : 247 ≤ 301) hP301
          omega
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul (by omega) le_rfl
      _ = Pw n L ^ 2 := by ring
  have hGB2 : 2 * GB L ≤ Pw n L ^ 2 := by
    have h32 : 32 ≤ Pw n L := le_trans (by norm_num : 32 ≤ 301) hP301
    have h32L : 32 * L ≤ Pw n L ^ 2 := by
      calc 32 * L ≤ Pw n L * Pw n L := Nat.mul_le_mul h32 hF.hLP
        _ = Pw n L ^ 2 := by ring
    have heq : 2 * GB L = 32 * (L - 1) := by unfold GB; ring
    rw [heq]
    exact (Nat.mul_le_mul_left 32 (by omega : L - 1 ≤ L)).trans h32L
  -- the table fits below the word: bndBase + 2 GB <= Pw^4
  have hbase4 : scratchBelowBase n L u + 2 * GB L ≤ Pw n L ^ 4 := by
    unfold scratchBelowBase
    have h5 : Pw n L ^ 3 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2 ≤
        Pw n L ^ 4 := by
      have h1 : Pw n L ^ 2 ≤ Pw n L ^ 3 :=
        Nat.pow_le_pow_right hPpos (by norm_num : 2 ≤ 3)
      calc Pw n L ^ 3 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2
          ≤ Pw n L ^ 3 + Pw n L ^ 3 + Pw n L ^ 3 + Pw n L ^ 3 + Pw n L ^ 3 := by omega
        _ = 5 * Pw n L ^ 3 := by ring
        _ ≤ Pw n L * Pw n L ^ 3 := Nat.mul_le_mul_right _ (by omega : 5 ≤ Pw n L)
        _ = Pw n L ^ 4 := by ring
    have hsum : SB + 32 + (n * L + 16) + (2 * L + 32) + (22 + 9 * GQ u) + 2 * GB L ≤
        Pw n L ^ 3 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2 := by
      have := hSB3
      have := hnL2
      have := h2L2
      have := hGQ2
      have := hGB2
      omega
    exact hsum.trans h5
  refine ⟨scratchBelowBase n L u, scratchBelowBase n L u + 2 * GB L,
    scratchBelowBase n L u + 2 * GB L + n * L, 17, 21, 25, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hLow
    unfold scratchBelowBase
    omega
  · -- hSB
    unfold scratchBelowBase
    omega
  · -- hBndDisjR
    omega
  · -- hDisjG
    omega
  · -- hBndW
    exact lt_of_le_of_lt hbase4 (pw_pow_lt_width (n := n) (L := L) (a := 4) (by norm_num) (by omega))
  · -- hRbW
    have h6 : Pw n L ^ 4 + n * L + L ≤ Pw n L ^ 5 := by
      have h1 : n * L + L ≤ Pw n L + Pw n L := by have := hF.hnLP; have := hF.hLP; omega
      have h2 : Pw n L ^ 4 + Pw n L ^ 4 ≤ Pw n L ^ 5 := by
        calc Pw n L ^ 4 + Pw n L ^ 4 = Pw n L ^ 4 * 2 := by ring
          _ ≤ Pw n L ^ 4 * Pw n L := Nat.mul_le_mul_left _ hP2
          _ = Pw n L ^ 5 := by ring
      have h3 : Pw n L + Pw n L ≤ Pw n L ^ 4 := by
        have h5 : Pw n L ^ 4 = Pw n L ^ 2 * Pw n L ^ 2 := by ring
        nlinarith [hP2, hPpos]
      omega
    have := hbase4
    exact lt_of_le_of_lt (show (scratchBelowBase n L u + 2 * GB L) + n * L + L ≤ Pw n L ^ 5 by omega)
      (pw_pow_lt_width (n := n) (L := L) (a := 5) (by norm_num) (by omega))
  · -- hGbW
    have h6 : Pw n L ^ 4 + n * L + L ≤ Pw n L ^ 5 := by
      have h1 : n * L + L ≤ Pw n L + Pw n L := by have := hF.hnLP; have := hF.hLP; omega
      have h2 : Pw n L ^ 4 + Pw n L ^ 4 ≤ Pw n L ^ 5 := by
        calc Pw n L ^ 4 + Pw n L ^ 4 = Pw n L ^ 4 * 2 := by ring
          _ ≤ Pw n L ^ 4 * Pw n L := Nat.mul_le_mul_left _ hP2
          _ = Pw n L ^ 5 := by ring
      have h3 : Pw n L + Pw n L ≤ Pw n L ^ 4 := by
        have h5 : Pw n L ^ 4 = Pw n L ^ 2 * Pw n L ^ 2 := by ring
        nlinarith [hP2, hPpos]
      omega
    have := hbase4
    exact le_of_lt (lt_of_le_of_lt
      (show (scratchBelowBase n L u + 2 * GB L) + n * L + L ≤ Pw n L ^ 5 by omega)
      (pw_pow_lt_width (n := n) (L := L) (a := 5) (by norm_num) (by omega)))
  · -- hCbOut
    exact Or.inl (by unfold scratchBelowBase; omega)
  · -- hAcc4Out
    exact Or.inl (by unfold scratchBelowBase; omega)
  · -- hAcc8Out
    exact Or.inl (by unfold scratchBelowBase; omega)
  · -- hAccW
    have : n * L + 12 ≤ Pw n L ^ 2 := by
      calc n * L + 12 ≤ Pw n L + Pw n L := by have := hF.hnLP; omega
        _ = Pw n L * 2 := by ring
        _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_left _ hP2
        _ = Pw n L ^ 2 := by ring
    exact lt_of_le_of_lt this (pw_pow_lt_width (n := n) (L := L) (a := 2) (by norm_num) (by omega))
  · -- hQOut
    exact Or.inl (by unfold scratchBelowBase; omega)
  · -- hQw
    have : 21 + 9 * GQ u ≤ Pw n L ^ 2 := by
      have := hGQ2
      omega
    exact lt_of_le_of_lt this (pw_pow_lt_width (n := n) (L := L) (a := 2) (by norm_num) (by omega))
  · -- hGBaseOut
    exact Or.inl (by unfold scratchBelowBase; omega)
  · -- hGw
    have : 25 + 2 * L ≤ Pw n L ^ 2 := by
      have := h2L2
      omega
    exact lt_of_le_of_lt this (pw_pow_lt_width (n := n) (L := L) (a := 2) (by norm_num) (by omega))

end AssemblyP1.Noisy5BLGuardRAM24
