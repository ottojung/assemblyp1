import AssemblyP1.Noisy5BLGuardRAM21

/-!
# Operational word-RAM refinement of the whole guard assembly, part 4
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

The `L`-conditional whole-guard fragment of the q31 packet:

* `bumpU` raises the exponent scratch cell `1`, and the register `2`, from `u`
  to `u + 34`, and reloads the count-table base into register `17`;
* `sBranch_runs` runs the q28 `(S)` chain at the exponent `u + 34` (the
  exponent at which `psiOK` evaluates the small-`L` test), with the strong
  gate at `u + 34` as an explicit hypothesis;
* `lGuardCode` branches on `L < 18` and runs either the `(S)` chain or the
  q30 `(BND)`/`(Q)`/`(V)`/`(UM)`/primitivity chain;
* `lGuard_runs` is one `Runs` with an explicit `O(nL)` polynomial bound and
  the `L`-conditional output bit.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM22

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (encode_inj encode_ne ReadsFlat CntMem AccMem
  regVal_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_lt_val
  regVal_execBlock_of_preserves mem_execBlock_of_all preserves_of_all VumFits
  vumFits_of_gate)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ mov_val)
open AssemblyP1.Noisy5BLGuardRAM7 (GB)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn memVal memVal_def memVal_store_same
  memVal_store_other load_memVal lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM18 (sConjCode sConj_runs)
open AssemblyP1.Noisy5BLGuardRAM19 (SB SB_add_lt_width ldList ldList_length cellN outOK
  GuardIn)
open AssemblyP1.Noisy5BLGuardRAM20 (GuardIn20 GuardIn.of_mem_eq)
open AssemblyP1.Noisy5BLGuardRAM21 (bndGuardCode bndGuard_runs allOK)
open AssemblyP1.Noisy5BLGuardQ7 (SconjSmall)
open AssemblyP1.Noisy5BLGuardPsi (gate gate_eq_true_iff ceilLog2)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.ResearchQuestions (DNARead)

/-! ## 1. The exponent bump -/

/-- Address scratch of the bump block. -/
abbrev rSetA : Reg := 28
/-- Value scratch of the bump block. -/
abbrev rSetV : Reg := 29
/-- Constant scratch of the bump block. -/
abbrev rSetB : Reg := 31

/-- Raise the exponent cell `1` and the register `2` from `u` to `u + 34`,
then reload the count-table base into register `17`. -/
def bumpU : List Instr :=
  [.imm rSetA 1, .load rSetV rSetA, .imm rSetB 34, .bin .add rSetV rSetV rSetB,
   .store rSetA rSetV, .mov 2 rSetV, .imm rSetB (SB + 0), .load 17 rSetB]

theorem bumpU_length : bumpU.length = 8 := rfl

/-- The eight instructions, unfolded. -/
theorem execBlock_bumpU_eq {L n : ℕ} (st : State (width n L)) :
    execBlock bumpU st =
      (Instr.load 17 rSetB).exec ((Instr.imm rSetB (SB + 0)).exec
        ((Instr.mov 2 rSetV).exec
          ((Instr.store rSetA rSetV).exec
            ((Instr.bin .add rSetV rSetV rSetB).exec
              ((Instr.imm rSetB 34).exec
                ((Instr.load rSetV rSetA).exec
                  ((Instr.imm rSetA 1).exec st))))))) := rfl

theorem bumpU_runs {L n : ℕ} (st : State (width n L)) :
    Runs (block bumpU) st (execBlock bumpU st) 17 := by
  have h := block_runs bumpU st
  rw [show 2 * bumpU.length + 1 = 17 by rw [bumpU_length]] at h
  exact h

/-- Natural values of memory words are words. -/
theorem memVal_lt {w : ℕ} (s : State w) (a : ℕ) : memVal s a < 2 ^ w :=
  (s.mem (encode w a)).isLt

/-- A `mov` reads its source register. -/
theorem mov_regVal {w : ℕ} (s : State w) (d a : Reg) :
    regVal ((Instr.mov d a).exec s) d = regVal s a := mov_val s d a

/-- The bump block: it writes the exponent `u + 34` into cell `1`, puts the
same value into register `2`, puts the count-table base into register `17`,
and changes no other memory cell that fits a word. -/
theorem bumpU_spec {L n u cb : ℕ} (st : State (width n L))
    (hU : memVal st 1 = u) (hUw : u + 34 < 2 ^ width n L)
    (hCb : memVal st (SB + 0) = cb) (hCbW : cb < 2 ^ width n L) :
    memVal (execBlock bumpU st) 1 = u + 34 ∧
    regVal (execBlock bumpU st) 2 = u + 34 ∧
    regVal (execBlock bumpU st) 17 = cb ∧
    regVal (execBlock bumpU st) 1 = regVal st 1 ∧
    regVal (execBlock bumpU st) 0 = regVal st 0 ∧
    (∀ β, β < 2 ^ width n L → β ≠ 1 →
      memVal (execBlock bumpU st) β = memVal st β) := by
  have h1w : 1 < 2 ^ width n L := one_lt_pow_width n L
  have huW : u < 2 ^ width n L := hU ▸ memVal_lt st 1
  let st1 := (Instr.imm rSetA 1).exec st
  let st2 := (Instr.load rSetV rSetA).exec st1
  let st3 := (Instr.imm rSetB 34).exec st2
  let st4 := (Instr.bin .add rSetV rSetV rSetB).exec st3
  let st5 := (Instr.store rSetA rSetV).exec st4
  let st6 := (Instr.mov 2 rSetV).exec st5
  let st7 := (Instr.imm rSetB (SB + 0)).exec st6
  let st8 := (Instr.load 17 rSetB).exec st7
  have hfull : execBlock bumpU st = st8 := by
    rw [execBlock_bumpU_eq]
  have hA1 : regVal st1 rSetA = 1 := imm_val st rSetA 1 h1w
  have hm1 : memVal st1 1 = u := hU
  have hV2 : regVal st2 rSetV = u := load_memVal st1 rSetV rSetA 1 u hA1 hm1 huW
  have hA2 : regVal st2 rSetA = 1 :=
    (at_put_other st1 rSetV rSetA _ (by decide)).trans hA1
  have hB3 : regVal st3 rSetB = 34 := imm_val st2 rSetB 34 (lt_pow_width (by norm_num))
  have hV3 : regVal st3 rSetV = u :=
    (at_put_other st2 rSetB rSetV _ (by decide)).trans hV2
  have hA3 : regVal st3 rSetA = 1 :=
    (at_put_other st2 rSetB rSetA _ (by decide)).trans hA2
  have hV4 : regVal st4 rSetV = u + 34 := bin_add_val st3 rSetV rSetV rSetB u 34 hV3 hB3 hUw
  have hA4 : regVal st4 rSetA = 1 :=
    (at_put_other st3 rSetV rSetA _ (by decide)).trans hA3
  have hm5 : memVal st5 1 = u + 34 := memVal_store_same st4 rSetA rSetV 1 (u + 34) hA4 hV4
  have hV5 : regVal st5 rSetV = u + 34 := hV4
  have hV6 : regVal st6 2 = u + 34 := (mov_regVal st5 2 rSetV).trans hV5
  have hB7 : regVal st7 rSetB = SB + 0 :=
    imm_val st6 rSetB (SB + 0) (SB_add_lt_width n L 0 (by norm_num))
  have hm7 : memVal st7 (SB + 0) = cb := by
    have h5 : memVal st5 (SB + 0) = memVal st4 (SB + 0) := by
      exact memVal_store_other st4 rSetA rSetV 1 (u + 34) (SB + 0) hA4 hV4
        (by norm_num [SB])
        (SB_add_lt_width n L 0 (by norm_num))
    have h4 : memVal st4 (SB + 0) = memVal st (SB + 0) := rfl
    calc memVal st7 (SB + 0) = memVal st6 (SB + 0) := rfl
      _ = memVal st5 (SB + 0) := rfl
      _ = memVal st4 (SB + 0) := h5
      _ = memVal st (SB + 0) := h4
      _ = cb := hCb
  have h17 : regVal st8 17 = cb := load_memVal st7 17 rSetB (SB + 0) cb hB7 hm7 hCbW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfull]; exact hm5.trans rfl
  · rw [hfull]; exact hV6
  · rw [hfull]; exact h17
  · rw [hfull]
    exact regVal_execBlock_of_preserves bumpU st 1 (by decide)
  · rw [hfull]
    exact regVal_execBlock_of_preserves bumpU st 0 (by decide)
  · intro β hβw hβ
    rw [hfull]
    have h5 : memVal st5 β = memVal st4 β :=
      memVal_store_other st4 rSetA rSetV 1 (u + 34) β hA4 hV4 hβ hβw
    calc memVal st8 β = memVal st7 β := rfl
      _ = memVal st6 β := rfl
      _ = memVal st5 β := rfl
      _ = memVal st4 β := h5
      _ = memVal st β := rfl

/-- Two words with the same natural value are equal. -/
theorem mem_eq_of_memVal_eq {w : ℕ} {s t : State w} {a : ℕ}
    (h : memVal s a = memVal t a) : s.mem (encode w a) = t.mem (encode w a) :=
  Fin.ext (by simpa [memVal] using h)

/-! ## 2. The `(S)` chain at exponent `u + 34` -/

/-- The `(S)` branch: bump the exponent, then run the q28 `(S)` chain. -/
def sBranchCode : Code := (block bumpU).seq sConjCode

theorem sBranchCode_eq : sBranchCode = (block bumpU).seq sConjCode := rfl

/-- **The `(S)` chain at `u + 34`.**  From the prepared inputs, one run of
`sBranchCode` costs at most `200000 * (nL + 1)` steps and leaves the small-`L`
conjunction at exponent `u + 34` in `outOK`.  The strong gate at `u + 34` is
an explicit hypothesis (the exact `psiOK` only tests the weaker `gateSmall`). -/
theorem sBranch_runs {L n u B2 rb gb cb : ℕ} (hn : 0 < n) (hL0 : 0 < L)
    (hL2 : 2 ≤ L) (hu6 : 6 ≤ u) (h17 : L ≤ 17)
    (hgate34 : gate L (u + 34) n = true)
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
  have hfits : VumFits n L (u + 34) rr g := vumFits_of_gate hgate34 hL2 (by omega) rr g
  obtain ⟨t, K, hrunS, hK, hout⟩ :=
    sConj_runs hn hL0 hL2 (execBlock bumpU st) g rr cb hgate34 (by omega) h17 B2 rb gb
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

/-! ## 3. The `L`-conditional guard -/

/-- The register that carries the `L < 18` test bit. -/
abbrev rLt : Reg := 7

/-- The `L < 18` test: register `7` becomes `1` exactly when `L < 18`. -/
def testL17 : List Instr := [.imm rLt 18, .bin .lt rLt 1 rLt]

theorem testL17_length : testL17.length = 2 := rfl

/-- The `L`-conditional guard: `(S)` for `L <= 17`, the big chain otherwise. -/
def lGuardCode : Code := (block testL17).seq (.branch rLt sBranchCode bndGuardCode)

theorem testL17_runs {L n : ℕ} (st : State (width n L)) :
    Runs (block testL17) st (execBlock testL17 st) 5 := by
  have h := block_runs testL17 st
  rw [show 2 * testL17.length + 1 = 5 by rw [testL17_length]] at h
  exact h

/-- The test writes only register `7`. -/
theorem testL17_val {L n : ℕ} (st : State (width n L)) :
    regVal (execBlock testL17 st) rLt =
      (if regVal st 1 < 18 then 1 else 0) := by
  have h1w : 1 < 2 ^ width n L := one_lt_pow_width n L
  have h18 : 18 < 2 ^ width n L := lt_pow_width (by norm_num)
  have h1 : execBlock (testL17.take 1) st = (Instr.imm rLt 18).exec st := rfl
  have h2 : execBlock testL17 st =
      (Instr.bin .lt rLt 1 rLt).exec (execBlock (testL17.take 1) st) := by
    have h := execBlock_succ testL17 st 1 (by rw [testL17_length]; norm_num)
    rw [show 1 + 1 = 2 from rfl, List.take_of_length_le (by rw [testL17_length])] at h
    exact h
  rw [h2, h1]
  have himm : regVal ((Instr.imm rLt 18).exec st) rLt = 18 := imm_val st rLt 18 h18
  have hlt := bin_lt_val ((Instr.imm rLt 18).exec st) rLt 1 rLt
    (regVal st 1) 18 (at_put_other st rLt 1 _ (by decide)) himm h1w
  exact hlt

/-- `GuardIn20` transfers across a code that preserves memory and registers
`0` and `1`. -/
theorem GuardIn20.of_mem_eq {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    {st t : State (width n L)} {g : DNARead L} {rr : Fin n → DNARead L}
    (hin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hmem : t.mem = st.mem) (hN : regVal t 0 = n) (hL : regVal t 1 = L) :
    GuardIn20 t L n u B2 rb gb cb gBase qbase bndBase g rr := by
  have hbase : GuardIn t L n u B2 rb gb cb gBase qbase g rr :=
    GuardIn.of_mem_eq hin.toGuardIn hmem hN hL
  refine ⟨hbase, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [memVal_def, hmem]; exact hin.hMem0
  · rw [memVal_def, hmem]; exact hin.hMemRb
  · rw [memVal_def, hmem]; exact hin.hMemGb
  · rw [memVal_def, hmem]; exact hin.hMemL
  · rw [memVal_def, hmem]; exact hin.hBndBase
  · rw [memVal_def, hmem]; exact hin.hC0v
  · rw [memVal_def, hmem]; exact hin.hL59v
  · rw [memVal_def, hmem]; exact hin.hBTv
  · rw [memVal_def, hmem]; exact hin.hBDenv
  · rw [memVal_def, hmem]; exact hin.hGBv
  · rw [memVal_def, hmem]; exact hin.hZero
  · rw [memVal_def, hmem]; exact hin.hOnev
  · exact hin.hBndDisjR
  · exact hin.hDisjG
  · exact hin.hBndW
  · exact hin.hRbW
  · exact hin.hGbW
  · exact hin.hLow
  · exact hin.hSB
  · exact hin.hCbOut
  · exact hin.hAcc4Out
  · exact hin.hAcc8Out
  · exact hin.hAccW
  · exact hin.hQOut
  · exact hin.hGBaseOut

/-- `SupIn` transfers across a code that preserves memory and register `1`. -/
theorem SupIn.of_mem_eq {L n u B2 rb gb : ℕ} {st t : State (width n L)}
    {g : DNARead L} {rr : Fin n → DNARead L}
    (hin : SupIn st L n u B2 rb gb g rr) (hmem : t.mem = st.mem)
    (hL : regVal t 1 = regVal st 1) :
    SupIn t L n u B2 rb gb g rr := by
  refine ⟨hL.trans hin.hL, hin.h8r, hin.h8g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [hmem]; exact hin.hReads i j
  · intro j; rw [hmem]; exact hin.hGenome j
  · rw [memVal_def, hmem]; exact hin.hN
  · rw [memVal_def, hmem]; exact hin.hU
  · rw [memVal_def, hmem]; exact hin.hB2
  · rw [memVal_def, hmem]; exact hin.hRb
  · rw [memVal_def, hmem]; exact hin.hGb

/-- **The `L`-conditional guard.**  From the prepared inputs, one run of
`lGuardCode` costs at most `400000 * (nL + 1)` steps.  On `L <= 17` it leaves
the small-`L` conjunction at exponent `u + 34` in `outOK` (the strong gate at
`u + 34` is assumed); on `18 <= L` it leaves `allOK` in `outOK`. -/
theorem lGuard_runs {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu6 : 6 ≤ u)
    (hgate : gate L u n = true) (hgate34 : gate L (u + 34) n = true)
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
      sBranch_runs hn hL0 hL2 hu6 h17 hgate34 (execBlock testL17 st) g rr hB2def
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
/-! ## 4. The `(BND)`-table/scratch obstruction -/

/-- The table-below-scratch constraints of `GuardIn20` are satisfiable exactly
when the table fits below `SB`. -/
theorem exists_bndBase {L : ℕ} (h : 2 * GB L + 17 ≤ SB) :
    ∃ bndBase : ℕ, 17 ≤ bndBase ∧ bndBase + 2 * GB L ≤ SB :=
  ⟨17, le_rfl, by omega⟩

/-- Conversely, if the table does not fit below `SB`, no `GuardIn20` bundle is
inhabited: the layout fields `17 <= bndBase` and `bndBase + 2 GB L <= SB`
already contradict it.  (With `GB L = 16 (L - 1)` and `SB = 2 ^ 100` this
excludes `L` above about `2 ^ 95`.) -/
theorem GuardIn20.not_of_SB_lt {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (h : SB < 2 * GB L + 17) :
    ¬ GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr := by
  intro hbin
  have h1 := hbin.hLow
  have h2 := hbin.hSB
  omega

end AssemblyP1.Noisy5BLGuardRAM22
