import AssemblyP1.Noisy5BLGuardRAM14

/-!
# Operational word-RAM refinement of the `(S)` linear test `smallLinOK`, part
4: the support enumeration and the reload-plus-q24 composition
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM12.lean` refined the comparison `linCmp_runs`,
the constant `B_w` and the threshold words of the linear test
`|fhat_w - F_w| <= tau_w` for every support word `w in supp_{L-1}(g)`, and
`AssemblyP1/Noisy5BLGuardRAM14.lean` composed the multiplicity, the
`fhatInt` accumulation and the absolute numerator `d = |L fhatInt - c n B2|`
into one `Runs` derivation.

This module starts the per-word loop over the support of the candidate and
the accumulated `smallLinOK` bit:

* `smallLinOK_iff_all_starts`: the conjunction over `suppSmall` is the
  conjunction over the `L` window starts `i : Fin L` (each support word is
  the window at a start, `mem_suppSmall`), so the support can be enumerated
  by sweeping the starts;
* the scratch-memory helpers (`memVal`, `load_memVal`, `memVal_store_same`,
  `memVal_store_other`) and the width bounds used to run the stages at the
  score width `width n L`;
* `supReload_spec`: the reload block restores the per-iteration constants
  `1, 2, 58, n, rb, gb, B2` from registers and from the scratch area;
* `SupIn`, `SupInv`: the static input facts and the loop invariant (start
  counter, accumulated bit and its meaning as "all starts below `i` pass");
* `supQ24_runs`: **the reload followed by the q24 stage** composed into one
  `Runs` derivation, with explicit cost and output facts: the multiplicity
  `countSmall` of the window at the current start in `sC`, the absolute
  numerator `linD` in `sD`, and the preserved constants, scratch bit,
  read/genome regions and memory.

The remaining stages (`B_w`, the threshold numerator, the denominator, the
q22 comparison and the accumulator update), the loop invariant theorem and
the `(S)` assembly are still open; E43 remains OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM15

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (encode_inj encode_ne)
open AssemblyP1.Noisy5BLGuardQ7 (Kmer suppSmall countSmall Bsmall mem_suppSmall)
open AssemblyP1.Noisy5BLGuardExact (smallOK smallLinOK)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanScoreWidth
open AssemblyP1.OrientedRigidity (nodeWindow)

/-! ## 1. The support is the set of window starts -/

/-- **The support conjunction is the conjunction over the starts.**  Every
word of `suppSmall` is the cyclic window at some start and conversely, so
testing all `L` starts tests exactly the support. -/
theorem smallLinOK_iff_all_starts {L n : ℕ} (hn : 0 < n) (hL : 0 < L)
    (hL2 : 2 ≤ L) (u : ℕ) (g : DNARead L) (r : Fin n → DNARead L) :
    smallLinOK hn hL hL2 u g r = true ↔
      ∀ i : Fin L, smallOK hn hL hL2 u g (nodeWindow hL g i) r = true := by
  unfold smallLinOK
  rw [decide_eq_true_eq]
  constructor
  · intro h i
    exact h _ (mem_suppSmall.mpr ⟨i, rfl⟩)
  · intro h w hw
    obtain ⟨i, rfl⟩ := mem_suppSmall.mp hw
    exact h i

/-! ## 2. Scratch memory values -/

/-- The value of the word at address `a`, read as a natural. -/
def memVal {w : ℕ} (st : State w) (a : ℕ) : ℕ := (st.mem (encode w a)).val

theorem memVal_def {w : ℕ} (st : State w) (a : ℕ) :
    memVal st a = (st.mem (encode w a)).val := rfl

/-- A load reads the natural value at the address. -/
theorem load_memVal {w : ℕ} (s : State w) (d a : Reg) (α x : ℕ)
    (ha : regVal s a = α) (hm : memVal s α = x) (hx : x < 2 ^ w) :
    regVal ((Instr.load d a).exec s) d = x := by
  have hm' : s.mem (encode w α) = encode w x := by
    apply Fin.ext
    show (s.mem (encode w α)).val = (encode w x).val
    rw [show (s.mem (encode w α)).val = x from hm, encode_exact w x hx]
  exact AssemblyP1.Noisy5BLGuardRAM2.load_val s d a α x ha hm' hx

/-- A store writes the natural value at the address. -/
theorem memVal_store_same {w : ℕ} (s : State w) (a r : Reg) (α x : ℕ)
    (ha : regVal s a = α) (hr : regVal s r = x) :
    memVal ((Instr.store a r).exec s) α = x := by
  have hα : α < 2 ^ w := ha ▸ (s.get a).isLt
  have hget : s.get a = encode w α := get_of_regVal s a α ha hα
  unfold memVal
  rw [← hget]
  show ((s.write (s.get a) (s.get r)).mem (s.get a)).val = x
  rw [CleanRAMMachine.mem_write_same]
  exact hr

/-- A store leaves every other address unchanged. -/
theorem memVal_store_other {w : ℕ} (s : State w) (a r : Reg) (α x β : ℕ)
    (ha : regVal s a = α) (_hr : regVal s r = x) (hαβ : β ≠ α) (hβ : β < 2 ^ w) :
    memVal ((Instr.store a r).exec s) β = memVal s β := by
  have hα : α < 2 ^ w := ha ▸ (s.get a).isLt
  have hget : s.get a = encode w α := get_of_regVal s a α ha hα
  have hne : encode w β ≠ s.get a := by
    rw [hget]
    exact encode_ne hβ hα hαβ
  unfold memVal
  show ((s.write (s.get a) (s.get r)).mem (encode w β)).val = _
  rw [CleanRAMMachine.mem_write_other s (s.get a) (encode w β) (s.get r) hne]


set_option autoImplicit false
set_option maxHeartbeats 1000000


open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (encode_inj encode_ne ReadsFlat)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  bin_lt_val bin_eq_val regVal_execBlock_of_preserves mem_execBlock_of_all preserves_of_all)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ regVal_carry clogLoop clogLoop_runs ClogInv
  clogLoop_preserves mov_val bin_div_val)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM6 (memSafeCode memSafeCode_block)
open AssemblyP1.Noisy5BLGuardRAM13 (FhFits WinIn fhFits_of_gate)
open AssemblyP1.Noisy5BLGuardRAM12 (linD linT linDen linPass smallOK_eq_linPass linPass_bit)
open AssemblyP1.Noisy5BLGuardQ7 (Kmer suppSmall countSmall Bsmall mem_suppSmall)
open AssemblyP1.Noisy5BLGuardExact (smallOK smallLinOK)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanScoreWidth
open AssemblyP1.OrientedRigidity (nodeWindow)

/-! ## 3. Registers and the support-loop program -/

/-- Read length (q13's `rL`). -/
abbrev sL : Reg := AssemblyP1.Noisy5BLGuardRAM13.rL
/-- Constant one (q13's `rOne`). -/
abbrev sOne : Reg := AssemblyP1.Noisy5BLGuardRAM13.rOne
/-- Constant two (q13's `rTwo`). -/
abbrev sTwo : Reg := AssemblyP1.Noisy5BLGuardRAM13.rTwo
/-- Number of reads (q13's `rN`). -/
abbrev sN : Reg := AssemblyP1.Noisy5BLGuardRAM13.rN
/-- The window start `p` (q13's `rP`). -/
abbrev sP : Reg := AssemblyP1.Noisy5BLGuardRAM13.rP
/-- Genome region base (q13's `rGb`). -/
abbrev sGb : Reg := AssemblyP1.Noisy5BLGuardRAM13.rGb
/-- Read region base (q13's `rRb`). -/
abbrev sRb : Reg := AssemblyP1.Noisy5BLGuardRAM13.rRb
/-- Constant 58 (q13's `rC58`). -/
abbrev sC58 : Reg := AssemblyP1.Noisy5BLGuardRAM13.rC58
/-- The positive accumulator (q13's `rAccP`). -/
abbrev sAccP : Reg := AssemblyP1.Noisy5BLGuardRAM13.rAccP
/-- The negative accumulator (q13's `rAccN`). -/
abbrev sAccN : Reg := AssemblyP1.Noisy5BLGuardRAM13.rAccN
/-- The multiplicity `rC` (q14's `rC`). -/
abbrev sC : Reg := AssemblyP1.Noisy5BLGuardRAM14.rC
/-- The absolute numerator (q14's `rdD`). -/
abbrev sD : Reg := AssemblyP1.Noisy5BLGuardRAM14.rdD
/-- The prepared `2 * 56^(L-1)` (q14's `rB2`). -/
abbrev sB2 : Reg := AssemblyP1.Noisy5BLGuardRAM14.rB2
/-- The multiplicity input of the `B_w` stage (q12's `bCnt`). -/
abbrev sBCnt : Reg := AssemblyP1.Noisy5BLGuardRAM12.bCnt
/-- The ceil-halving count `B_w` (q12's `bC`). -/
abbrev sClog : Reg := AssemblyP1.Noisy5BLGuardRAM12.bC
/-- The threshold numerator `t` (q12's `tT`, q17's `rT`). -/
abbrev sT : Reg := AssemblyP1.Noisy5BLGuardRAM12.tT
/-- The denominator `L n B2` (q12's `tDen`). -/
abbrev sDen : Reg := AssemblyP1.Noisy5BLGuardRAM12.tDen
/-- The exponent register of the threshold numerator (q12's `tU`). -/
abbrev sU : Reg := AssemblyP1.Noisy5BLGuardRAM12.tU
/-- The `d` input of the comparison (q17's `rD`). -/
abbrev sCmpD : Reg := AssemblyP1.Noisy5BLGuardRAM7.rD
/-- The output bit of the comparison (q17's `rBit`). -/
abbrev sBit : Reg := AssemblyP1.Noisy5BLGuardRAM7.rBit
/-- A scratch register that every stage of the body treats as scratch. -/
abbrev rA18 : Reg := 18
/-- A scratch register for the accumulator bit. -/
abbrev rA8 : Reg := 8
/-- The loop-condition register. -/
abbrev rCond : Reg := 17

attribute [local simp] sL sOne sTwo sN sP sGb sRb sC58 sAccP sAccN sC sD sB2 sBCnt sClog sT
  sDen sU sCmpD sBit rA18 rA8 rCond

/-! ## 3.1 The support loop body -/

/-- Reload the per-iteration constants from scratch memory. -/
def supReload : List Instr :=
  [.imm sOne 1,
   .imm sTwo 2,
   .imm sC58 58,
   .imm rA18 0,
   .load sN rA18,
   .imm rA18 3,
   .load sRb rA18,
   .imm rA18 4,
   .load sGb rA18,
   .imm rA18 2,
   .load sB2 rA18]

theorem supReload_length : supReload.length = 11 := rfl

/-! ## 3.2 The static input context -/

/-- The static input facts of the support loop: the flat read and genome
regions, the scratch memory constants (kept at the six fixed addresses
`0..5`, disjoint from both regions), and the register constants. -/
structure SupIn {w : ℕ} (st : State w) (L n u B2 rb gb : ℕ) (g : DNARead L)
    (rr : Fin n → DNARead L) : Prop where
  hL : regVal st sL = L
  h8r : 8 ≤ rb
  h8g : 8 ≤ gb
  hReads : ReadsFlat st rb rr
  hGenome : GenomeFlat st gb g
  hN : memVal st 0 = n
  hU : memVal st 1 = u
  hB2 : memVal st 2 = B2
  hRb : memVal st 3 = rb
  hGb : memVal st 4 = gb


/-! ## 3.3 Bounds -/

/-- The word width is at least 128 bits. -/
theorem width_ge_128 (n L : ℕ) : 128 ≤ width n L := by
  have h8 : 8 ≤ W n L := by unfold W AssemblyP1.CleanTableCost.wordBits; omega
  unfold width
  omega

/-- Any number below `2^128` fits a word. -/
theorem lt_pow_width {n L c : ℕ} (hc : c < 2 ^ 128) : c < 2 ^ width n L :=
  lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (width_ge_128 n L))

theorem one_lt_pow_width (n L : ℕ) : 1 < 2 ^ width n L :=
  lt_pow_width (by norm_num)

theorem fiftyEight_lt_pow_width (n L : ℕ) : 58 < 2 ^ width n L :=
  lt_pow_width (by norm_num)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- `2 * 56^(L-1)` fits a word.  Isolated because the unification with
`Pw` is expensive. -/
theorem b2_lt_width {n L : ℕ} (hW : 35 ≤ W n L) (h17 : L ≤ 17) :
    2 * 56 ^ (L - 1) < 2 ^ width n L := by
  have h56 : 2 * 56 ^ (L - 1) ≤ Pw n L ^ 3 := (pow59_le_pw hW h17).2.1
  exact lt_of_le_of_lt h56
    (pw_pow_lt_width (n := n) (L := L) (a := 3) (by norm_num) (by omega))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- Anything at most `Pw n L` fits a word. -/
theorem le_pw_lt_width {n L c : ℕ} (hW : 35 ≤ W n L) (hc : c ≤ Pw n L) :
    c < 2 ^ width n L := by
  have h : c ≤ Pw n L ^ 1 := by rwa [pow_one]
  exact lt_of_le_of_lt h
    (pw_pow_lt_width (n := n) (L := L) (a := 1) (by norm_num) (by omega))

/-! ## 3.4 The reload block -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- The reload block restores the per-iteration constants from scratch
memory. -/
theorem supReload_spec {L n : ℕ} (st : State (width n L)) (B2 rb gb : ℕ)
    (hN : memVal st 0 = n) (hB2 : memVal st 2 = B2)
    (hRb : memVal st 3 = rb) (hGb : memVal st 4 = gb)
    (hnw : n < 2 ^ width n L) (hB2w : B2 < 2 ^ width n L)
    (hrbw : rb < 2 ^ width n L) (hgbw : gb < 2 ^ width n L) :
    regVal (execBlock supReload st) sOne = 1 ∧
      regVal (execBlock supReload st) sTwo = 2 ∧
      regVal (execBlock supReload st) sC58 = 58 ∧
      regVal (execBlock supReload st) sN = n ∧
      regVal (execBlock supReload st) sRb = rb ∧
      regVal (execBlock supReload st) sGb = gb ∧
      regVal (execBlock supReload st) sB2 = B2 := by
  have h1w : 1 < 2 ^ width n L := one_lt_pow_width n L
  have h2w : 2 < 2 ^ width n L := lt_pow_width (by norm_num)
  have h58w : 58 < 2 ^ width n L := fiftyEight_lt_pow_width n L
  have v0 : regVal (execBlock (supReload.take 1) st) sOne = 1 := by
    rw [show execBlock (supReload.take 1) st =
      (Instr.imm sOne 1).exec (execBlock (supReload.take 0) st) from
        execBlock_succ supReload st 0 (by decide)]
    exact imm_val _ _ _ h1w
  have v1 : regVal (execBlock (supReload.take 2) st) sTwo = 2 := by
    rw [show execBlock (supReload.take 2) st =
      (Instr.imm sTwo 2).exec (execBlock (supReload.take 1) st) from
        execBlock_succ supReload st 1 (by decide)]
    exact imm_val _ _ _ h2w
  have v2 : regVal (execBlock (supReload.take 3) st) sC58 = 58 := by
    rw [show execBlock (supReload.take 3) st =
      (Instr.imm sC58 58).exec (execBlock (supReload.take 2) st) from
        execBlock_succ supReload st 2 (by decide)]
    exact imm_val _ _ _ h58w
  have v3 : regVal (execBlock (supReload.take 4) st) rA18 = 0 := by
    rw [show execBlock (supReload.take 4) st =
      (Instr.imm rA18 0).exec (execBlock (supReload.take 3) st) from
        execBlock_succ supReload st 3 (by decide)]
    exact imm_val _ _ _ (by positivity)
  have m4 : memVal (execBlock (supReload.take 4) st) 0 = n := by
    unfold memVal
    rw [AssemblyP1.Noisy5BLGuardRAM2.mem_execBlock_of_all (supReload.take 4) st (by decide)]
    exact hN
  have v4 : regVal (execBlock (supReload.take 5) st) sN = n :=
    load_memVal (execBlock (supReload.take 4) st) sN rA18 0 n v3 m4 hnw
  have v5 : regVal (execBlock (supReload.take 6) st) rA18 = 3 := by
    rw [show execBlock (supReload.take 6) st =
      (Instr.imm rA18 3).exec (execBlock (supReload.take 5) st) from
        execBlock_succ supReload st 5 (by decide)]
    exact imm_val _ _ _ (lt_pow_width (by norm_num))
  have m6 : memVal (execBlock (supReload.take 6) st) 3 = rb := by
    unfold memVal
    rw [AssemblyP1.Noisy5BLGuardRAM2.mem_execBlock_of_all (supReload.take 6) st (by decide)]
    exact hRb
  have v6 : regVal (execBlock (supReload.take 7) st) sRb = rb :=
    load_memVal (execBlock (supReload.take 6) st) sRb rA18 3 rb v5 m6 hrbw
  have v7 : regVal (execBlock (supReload.take 8) st) rA18 = 4 := by
    rw [show execBlock (supReload.take 8) st =
      (Instr.imm rA18 4).exec (execBlock (supReload.take 7) st) from
        execBlock_succ supReload st 7 (by decide)]
    exact imm_val _ _ _ (lt_pow_width (by norm_num))
  have m8 : memVal (execBlock (supReload.take 8) st) 4 = gb := by
    unfold memVal
    rw [AssemblyP1.Noisy5BLGuardRAM2.mem_execBlock_of_all (supReload.take 8) st (by decide)]
    exact hGb
  have v8 : regVal (execBlock (supReload.take 9) st) sGb = gb :=
    load_memVal (execBlock (supReload.take 8) st) sGb rA18 4 gb v7 m8 hgbw
  have v9 : regVal (execBlock (supReload.take 10) st) rA18 = 2 := by
    rw [show execBlock (supReload.take 10) st =
      (Instr.imm rA18 2).exec (execBlock (supReload.take 9) st) from
        execBlock_succ supReload st 9 (by decide)]
    exact imm_val _ _ _ (lt_pow_width (by norm_num))
  have m10 : memVal (execBlock (supReload.take 10) st) 2 = B2 := by
    unfold memVal
    rw [AssemblyP1.Noisy5BLGuardRAM2.mem_execBlock_of_all (supReload.take 10) st (by decide)]
    exact hB2
  have v10 : regVal (execBlock (supReload.take 11) st) sB2 = B2 :=
    load_memVal (execBlock (supReload.take 10) st) sB2 rA18 2 B2 v9 m10 hB2w
  have ht : supReload.take 11 = supReload :=
    List.take_of_length_le (by rw [supReload_length])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ht]
    exact regVal_carry (is := supReload) (s := st) (r := sOne) (j := 1) (k := 11)
      (by decide) v0 (by decide)
  · rw [← ht]
    exact regVal_carry (is := supReload) (s := st) (r := sTwo) (j := 2) (k := 11)
      (by decide) v1 (by decide)
  · rw [← ht]
    exact regVal_carry (is := supReload) (s := st) (r := sC58) (j := 3) (k := 11)
      (by decide) v2 (by decide)
  · rw [← ht]
    exact regVal_carry (is := supReload) (s := st) (r := sN) (j := 5) (k := 11)
      (by decide) v4 (by decide)
  · rw [← ht]
    exact regVal_carry (is := supReload) (s := st) (r := sRb) (j := 7) (k := 11)
      (by decide) v6 (by decide)
  · rw [← ht]
    exact regVal_carry (is := supReload) (s := st) (r := sGb) (j := 9) (k := 11)
      (by decide) v8 (by decide)
  · rw [← ht]
    exact regVal_carry (is := supReload) (s := st) (r := sB2) (j := 11) (k := 11)
      (by decide) v10 (by decide)


/-! ## 3.5 The loop invariant -/

/-- The loop invariant: the static context, the start counter, and the
accumulated bit with its meaning. -/
structure SupInv {L n : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) {w : ℕ}
    (st : State w) (u B2 rb gb : ℕ) (g : DNARead L) (rr : Fin n → DNARead L)
    (i ok : ℕ) : Prop where
  hin : SupIn st L n u B2 rb gb g rr
  hi : i ≤ L
  hP : regVal st sP = i
  hOK : memVal st 5 = ok
  hokle : ok ≤ 1
  hOKsem : ok = 1 ↔ ∀ j : Fin L, j.val < i →
    smallOK hn hL0 hL2 u g (nodeWindow hL0 g j) rr = true

/-! ## 3.6 A compiled starter: reload followed by the q24 stage -/

/-- The reload block as a `Code`. -/
def supReloadCode : Code := block supReload

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- **Reload and the q24 stage.**  `supReload` restores the constants, and
then `cntCode`, `fhatCode` and `dCode` run exactly as in
`fhatCntDStage_runs`, leaving the multiplicity in `sC` and the absolute
numerator in `sD`. -/
theorem supQ24_runsW {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hF : GateFacts n L u) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    {i ok : ℕ} (inv : SupInv hn hL0 hL st u B2 rb gb g rr i ok) (hi : i < L) :
    ∃ t, Runs (supReloadCode.seq (AssemblyP1.Noisy5BLGuardRAM14.cntCode.seq
          (AssemblyP1.Noisy5BLGuardRAM13.fhatCode.seq
            (block AssemblyP1.Noisy5BLGuardRAM14.dCode)))) st t
        (24 * L * L + 4 * L + n * (56 * L + 22) + 63) ∧
      regVal t sC = countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩) ∧
      regVal t sD = linD hn hL0 hL g (nodeWindow hL0 g ⟨i, hi⟩) rr ∧
      regVal t sP = i ∧ regVal t sL = L ∧ regVal t sN = n ∧
      regVal t sRb = rb ∧ regVal t sGb = gb ∧ regVal t sOne = 1 ∧
      regVal t sTwo = 2 ∧ regVal t sB2 = B2 ∧ memVal t 5 = ok ∧
      ReadsFlat t rb rr ∧ GenomeFlat t gb g ∧ t.mem = st.mem := by
  have hW35 : 35 ≤ W n L := hF.hW
  have hGen := hF.toTuple
  have hnw : n < 2 ^ width n L := le_pw_lt_width hW35 hGen.2.2.1
  have huw : u < 2 ^ width n L := le_pw_lt_width hW35 hGen.2.2.2.2.2.1
  have hB2w : B2 < 2 ^ width n L := hB2def ▸ b2_lt_width hW35 h17
  have hrww : rb < 2 ^ width n L := by
    have := inv.hin.h8r; have := inv.hin.hReads
    have h1 : rb + n * L + L < 2 ^ width n L := hReadW
    omega
  have hgww : gb < 2 ^ width n L := by
    have h1 : gb + L ≤ 2 ^ width n L := hGenW
    omega
  -- stage 0: reload
  have hrun0 : Runs supReloadCode st (execBlock supReload st) 23 := by
    have h := block_runs supReload st
    rw [show 2 * supReload.length + 1 = 23 by rw [supReload_length]] at h
    exact h
  obtain ⟨hOne0, hTwo0, hC58_0, hN0, hRb0, hGb0, hB2_0⟩ :=
    supReload_spec st B2 rb gb inv.hin.hN inv.hin.hB2 inv.hin.hRb inv.hin.hGb
      hnw hB2w hrww hgww
  have hLr0 : regVal (execBlock supReload st) sL = L :=
    regVal_execBlock_of_preserves supReload st sL (preserves_of_all (by decide)) ▸ inv.hin.hL
  have hP0 : regVal (execBlock supReload st) sP = i :=
    regVal_execBlock_of_preserves supReload st sP (preserves_of_all (by decide)) ▸ inv.hP
  have hmem0 : (execBlock supReload st).mem = st.mem :=
    AssemblyP1.Noisy5BLGuardRAM2.mem_execBlock_of_all supReload st (by decide)
  have hOK0 : memVal (execBlock supReload st) 5 = ok := by
    unfold memVal; rw [hmem0]; exact inv.hOK
  have hReads0 : ReadsFlat (execBlock supReload st) rb rr := by
    unfold ReadsFlat at *; intro a b; rw [hmem0]; exact inv.hin.hReads a b
  have hGenome0 : GenomeFlat (execBlock supReload st) gb g := by
    unfold GenomeFlat at *; intro a; rw [hmem0]; exact inv.hin.hGenome a
  -- stage 1: q24
  obtain ⟨t1, K1, hrun1, hK1, hC1, hD1⟩ :=
    AssemblyP1.Noisy5BLGuardRAM14.fhatCntDStage_runsW (execBlock supReload st)
      hL g rr (nodeWindow hL0 g ⟨i, hi⟩) rb gb i hn hF hu h17 hi rfl hGenW hReadW
      ⟨hLr0, hOne0, hTwo0, hC58_0, hGb0, hReads0, hGenome0⟩ hP0 hN0 hRb0 B2 hB2_0 hB2def
  rw [hK1] at hrun1
  -- composition
  have hrun : Runs (supReloadCode.seq (AssemblyP1.Noisy5BLGuardRAM14.cntCode.seq
        (AssemblyP1.Noisy5BLGuardRAM13.fhatCode.seq
          (block AssemblyP1.Noisy5BLGuardRAM14.dCode)))) st t1
      (1 + 23 + ((24 * L * L + 4 * L + 9) + (n * (56 * L + 22) + 11) + 17 + 2)) :=
    Runs.seq hrun0 hrun1
  have hmem1 : t1.mem = (execBlock supReload st).mem := by
    have h1 : memSafeCode (block AssemblyP1.Noisy5BLGuardRAM14.cntInit) := memSafeCode_block (by decide)
    have h2 : memSafeCode (block AssemblyP1.Noisy5BLGuardRAM14.cntSetup) := memSafeCode_block (by decide)
    have h3 : memSafeCode (block AssemblyP1.Noisy5BLGuardRAM14.cntBody) := memSafeCode_block (by decide)
    have h4 : memSafeCode (block AssemblyP1.Noisy5BLGuardRAM14.cntTail) := memSafeCode_block (by decide)
    have h6 : memSafeCode AssemblyP1.Noisy5BLGuardRAM14.cntOuterBody := by
      unfold AssemblyP1.Noisy5BLGuardRAM14.cntOuterBody AssemblyP1.Noisy5BLGuardRAM14.cntLoop
      exact ⟨h2, h3, h4⟩
    have h7 : memSafeCode AssemblyP1.Noisy5BLGuardRAM14.cntCode := by
      unfold AssemblyP1.Noisy5BLGuardRAM14.cntCode
      exact ⟨h1, h6⟩
    have h8 : memSafeCode (block AssemblyP1.Noisy5BLGuardRAM13.initBlock) := memSafeCode_block (by decide)
    have h9 : memSafeCode (block (AssemblyP1.Noisy5BLGuardRAM13.winSetup 0)) := memSafeCode_block (by decide)
    have h9' : memSafeCode (block (AssemblyP1.Noisy5BLGuardRAM13.winSetup 1)) := memSafeCode_block (by decide)
    have h10 : memSafeCode (block AssemblyP1.Noisy5BLGuardRAM13.winBody) := memSafeCode_block (by decide)
    have h11 : memSafeCode (block AssemblyP1.Noisy5BLGuardRAM13.winSplit) := memSafeCode_block (by decide)
    have h13 : memSafeCode AssemblyP1.Noisy5BLGuardRAM13.winStage0 := by
      unfold AssemblyP1.Noisy5BLGuardRAM13.winStage0 AssemblyP1.Noisy5BLGuardRAM13.winLoop
      exact ⟨h9, h10, h11⟩
    have h13' : memSafeCode AssemblyP1.Noisy5BLGuardRAM13.winStage1 := by
      unfold AssemblyP1.Noisy5BLGuardRAM13.winStage1 AssemblyP1.Noisy5BLGuardRAM13.winLoop
      exact ⟨h9', h10, h11⟩
    have h14 : memSafeCode (block AssemblyP1.Noisy5BLGuardRAM13.readTail) := memSafeCode_block (by decide)
    have h15 : memSafeCode AssemblyP1.Noisy5BLGuardRAM13.readBody := by
      unfold AssemblyP1.Noisy5BLGuardRAM13.readBody
      exact ⟨h13, h13', h14⟩
    have h16 : memSafeCode AssemblyP1.Noisy5BLGuardRAM13.fhatCode := by
      unfold AssemblyP1.Noisy5BLGuardRAM13.fhatCode
      exact ⟨h8, h15⟩
    have h17 : memSafeCode (block AssemblyP1.Noisy5BLGuardRAM14.dCode) := memSafeCode_block (by decide)
    exact AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun1 ⟨h7, h16, h17⟩
  refine ⟨t1, ?_, hC1, hD1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 1 + 23 + ((24 * L * L + 4 * L + 9) + (n * (56 * L + 22) + 11) + 17 + 2) =
        24 * L * L + 4 * L + n * (56 * L + 22) + 63 by ring] at hrun
    exact hrun
  · -- sP
    have hp : AssemblyP1.CleanRAMRegisterFrame.preserves sP
        (AssemblyP1.Noisy5BLGuardRAM14.cntCode.seq
          (AssemblyP1.Noisy5BLGuardRAM13.fhatCode.seq
            (block AssemblyP1.Noisy5BLGuardRAM14.dCode))) := by
      refine ⟨?_, ?_, ?_⟩
      · exact AssemblyP1.Noisy5BLGuardRAM14.cntCode_preserves (r := sP) (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM14.fhatCode_preserves (r := sP) (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)
    have h := AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1 hp
    exact h.trans hP0
  · -- sL
    have h := AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1 (by
      refine ⟨?_, ?_, ?_⟩
      · exact AssemblyP1.Noisy5BLGuardRAM14.cntCode_preserves (r := sL) (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM14.fhatCode_preserves (r := sL) (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide))
    exact h.trans hLr0
  · have h := AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1 (by
      refine ⟨?_, ?_, ?_⟩
      · exact AssemblyP1.Noisy5BLGuardRAM14.cntCode_preserves (r := sN) (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM14.fhatCode_preserves (r := sN) (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide))
    exact h.trans hN0
  · have h := AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1 (by
      refine ⟨?_, ?_, ?_⟩
      · exact AssemblyP1.Noisy5BLGuardRAM14.cntCode_preserves (r := sRb) (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM14.fhatCode_preserves (r := sRb) (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide))
    exact h.trans hRb0
  · have h := AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1 (by
      refine ⟨?_, ?_, ?_⟩
      · exact AssemblyP1.Noisy5BLGuardRAM14.cntCode_preserves (r := sGb) (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM14.fhatCode_preserves (r := sGb) (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide))
    exact h.trans hGb0
  · have h := AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1 (by
      refine ⟨?_, ?_, ?_⟩
      · exact AssemblyP1.Noisy5BLGuardRAM14.cntCode_preserves (r := sOne) (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM14.fhatCode_preserves (r := sOne) (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide))
    exact h.trans hOne0
  · have h := AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1 (by
      refine ⟨?_, ?_, ?_⟩
      · exact AssemblyP1.Noisy5BLGuardRAM14.cntCode_preserves (r := sTwo) (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM14.fhatCode_preserves (r := sTwo) (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide))
    exact h.trans hTwo0
  · have h := AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1 (by
      refine ⟨?_, ?_, ?_⟩
      · exact AssemblyP1.Noisy5BLGuardRAM14.cntCode_preserves (r := sB2) (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM14.fhatCode_preserves (r := sB2) (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide))
    exact h.trans hB2_0
  · unfold memVal; rw [hmem1]; exact hOK0

  · unfold ReadsFlat at *; intro a b; rw [hmem1]; exact hReads0 a b
  · unfold GenomeFlat at *; intro a; rw [hmem1]; exact hGenome0 a
  · rw [hmem1]; exact hmem0

/-! ## Strong-gate wrapper (statement preserved) -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem supQ24_runs {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    {i ok : ℕ} (inv : SupInv hn hL0 hL st u B2 rb gb g rr i ok) (hi : i < L) :
    ∃ t, Runs (supReloadCode.seq (AssemblyP1.Noisy5BLGuardRAM14.cntCode.seq
          (AssemblyP1.Noisy5BLGuardRAM13.fhatCode.seq
            (block AssemblyP1.Noisy5BLGuardRAM14.dCode)))) st t
        (24 * L * L + 4 * L + n * (56 * L + 22) + 63) ∧
      regVal t sC = countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩) ∧
      regVal t sD = linD hn hL0 hL g (nodeWindow hL0 g ⟨i, hi⟩) rr ∧
      regVal t sP = i ∧ regVal t sL = L ∧ regVal t sN = n ∧
      regVal t sRb = rb ∧ regVal t sGb = gb ∧ regVal t sOne = 1 ∧
      regVal t sTwo = 2 ∧ regVal t sB2 = B2 ∧ memVal t 5 = ok ∧
      ReadsFlat t rb rr ∧ GenomeFlat t gb g ∧ t.mem = st.mem :=
  supQ24_runsW hn hL0 hL st g rr (GateFacts.of_gate hgate hL hu) hu h17 B2 rb gb hB2def
    hGenW hReadW inv hi

end AssemblyP1.Noisy5BLGuardRAM15
