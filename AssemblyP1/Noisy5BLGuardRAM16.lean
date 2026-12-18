import AssemblyP1.Noisy5BLGuardRAM15

/-!
# Operational word-RAM refinement of the `(S)` linear test `smallLinOK`, part
5: the rest of the per-word prefix and the accumulator update
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM15.lean` reduced the support conjunction to the
`L` window starts, proved the scratch-memory and width helpers, and composed
the reload block with the q24 counting / `fhatInt` / numerator stage
(`supQ24_runs`), leaving the multiplicity `countSmall` and the absolute
numerator `linD` of the window at the current start.

This module continues the per-word prefix at one window start:

* `bStage_runs`: from the multiplicity, the `B_w` ceil-halving stage;
* `tauStage_runs`: the threshold numerator `tauLinSq.num`;
* `denStage_runs`: the denominator `L n (2 * 56^(L-1))`;
* `cmpStage_runs`: the q22 comparison `linCmp_runs`, after moving `d` and
  `L n` into its input registers;
* `accStage_runs`: the accumulator multiply into the scratch cell `5`;
* `incStage_runs`: the start counter increment;
* `supSuffix_runs`: their composition;
* `supPrefix_runs`: `supQ24_runs` followed by the suffix, leaving the loop
  invariant `SupInv` at `i + 1`.

Every intermediate word is proved below `2 ^ width n L`.  The per-start
loop, the `(S)` assembly and the whole-guard assembly are still open; E43
remains OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM16

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (encode_inj encode_ne ReadsFlat)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  bin_lt_val bin_eq_val regVal_execBlock_of_preserves mem_execBlock_of_all preserves_of_all)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ regVal_carry clogLoop clogLoop_runs ClogInv
  clogBody mov_val bin_div_val)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM6 (memSafeCode memSafeCode_block)
open AssemblyP1.Noisy5BLGuardRAM12 (linD linT linDen linPass smallOK_eq_linPass linPass_bit)
open AssemblyP1.Noisy5BLGuardQ7 (Kmer suppSmall countSmall Bsmall mem_suppSmall
  countSmall_pos_of_mem)
open AssemblyP1.Noisy5BLGuardExact (smallOK smallLinOK)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanScoreWidth
open AssemblyP1.OrientedRigidity (nodeWindow)
open AssemblyP1.Noisy5BLGuardRAM15

/-! ## 1. Registers of the remaining stages -/

/-- The `1` operand of the threshold numerator (`10^5 (c+1) (u+B)`). -/
abbrev sBOne : Reg := AssemblyP1.Noisy5BLGuardRAM4.rOne
/-- The prepared `2 * 56^(L-1)` input of the denominator block. -/
abbrev sDenB2 : Reg := AssemblyP1.Noisy5BLGuardRAM12.tB2

attribute [local simp] sBOne sDenB2

/-! ## 2. Width bounds for the remaining stages -/

/-- `2^35 <= Pw` under the gate. -/
theorem pow35_le_pwW {n L u : ℕ} (hF : GateFacts n L u) :
    (2 : ℕ) ^ 35 ≤ Pw n L := hF.h235

/-- `3 L + 1` fits a word. -/
theorem three_mul_add_one_lt_widthW {n L u : ℕ} (hF : GateFacts n L u) (hL : 2 ≤ L) :
    3 * L + 1 < 2 ^ width n L := by
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h35P⟩ := hF.toTuple
  have h4 : 4 ≤ Pw n L := le_trans (by norm_num) h35P
  have hle : 3 * L + 1 ≤ Pw n L ^ 2 := by
    calc 3 * L + 1 ≤ 4 * L := by omega
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul h4 hLP
      _ = Pw n L ^ 2 := by ring
  exact lt_of_le_of_lt hle
    (pw_pow_lt_width (n := n) (L := L) (a := 2) (by norm_num) (by omega))

/-- `L * n` fits a word. -/
theorem mul_L_n_lt_widthW {n L u : ℕ} (hF : GateFacts n L u) :
    L * n < 2 ^ width n L := by
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h35P⟩ := hF.toTuple
  have hle : L * n ≤ Pw n L ^ 2 := by
    have h := mul_le_pw (a := 1) (b := 1) (by rwa [pow_one] : L ≤ Pw n L ^ 1)
      (by rwa [pow_one] : n ≤ Pw n L ^ 1)
    rwa [show 1 + 1 = 2 by norm_num] at h
  exact lt_of_le_of_lt hle
    (pw_pow_lt_width (n := n) (L := L) (a := 2) (by norm_num) (by omega))

/-- `L n B2` fits a word, where `B2 = 2 * 56^(L-1)`. -/
theorem mul_L_n_B2_lt_widthW {n L u : ℕ} (hF : GateFacts n L u)
    (h17 : L ≤ 17) {B2 : ℕ}
    (hB2 : B2 = 2 * 56 ^ (L - 1)) : L * n * B2 < 2 ^ width n L := by
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h35P⟩ := hF.toTuple
  have hB2le : B2 ≤ Pw n L ^ 3 := hB2 ▸ (pow59_le_pw hW h17).2.1
  have hLn : L * n ≤ Pw n L ^ 2 := by
    have h := mul_le_pw (a := 1) (b := 1) (by rwa [pow_one] : L ≤ Pw n L ^ 1)
      (by rwa [pow_one] : n ≤ Pw n L ^ 1)
    rwa [show 1 + 1 = 2 by norm_num] at h
  have hle : L * n * B2 ≤ Pw n L ^ 5 := by
    calc L * n * B2 ≤ Pw n L ^ 2 * Pw n L ^ 3 := Nat.mul_le_mul hLn hB2le
      _ = Pw n L ^ 5 := by rw [← pow_add]
  exact lt_of_le_of_lt hle
    (pw_pow_lt_width (n := n) (L := L) (a := 5) (by norm_num) (by omega))

/-- `p + 1` fits a word for a window start `p < L`. -/
theorem succ_lt_widthW {n L u p : ℕ} (hF : GateFacts n L u)
    (hp : p < L) : p + 1 < 2 ^ width n L := by
  obtain ⟨hW, hn0, hnP, hLP, hnLP, huP, h35P⟩ := hF.toTuple
  exact le_pw_lt_width hW (by omega)

/-! ## 3. The remaining stage programs -/

/-- Set the numerator's `1` and `u`. -/
def tauPrep : List Instr := [.imm sBOne 1, .imm rA18 1, .load sU rA18]

/-- Reload `B2` into the denominator register. -/
def denPrep : List Instr := [.imm rA18 2, .load sDenB2 rA18]

/-- Multiply the comparison bit into the accumulator cell `5`. -/
def accBlock : List Instr :=
  [.imm rA18 5, .load rA8 rA18, .bin .mul rA8 rA8 sBit, .store rA18 rA8]

/-- Increment the window start. -/
def incBlock : List Instr := [.imm rA18 1, .bin .add sP sP rA18]

theorem tauPrep_length : tauPrep.length = 3 := rfl
theorem denPrep_length : denPrep.length = 2 := rfl
theorem accBlock_length : accBlock.length = 4 := rfl
theorem incBlock_length : incBlock.length = 2 := rfl

/-! ## 4. The small blocks -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- The numerator preparation block sets `1` and loads `u`. -/
theorem tauPrep_spec {w : ℕ} (s : State w) {u : ℕ} (hm : memVal s 1 = u)
    (hu : u < 2 ^ w) (h1w : 1 < 2 ^ w) :
    regVal (execBlock tauPrep s) sBOne = 1 ∧
      regVal (execBlock tauPrep s) rA18 = 1 ∧
      regVal (execBlock tauPrep s) sU = u := by
  have v0 : regVal (execBlock (tauPrep.take 1) s) sBOne = 1 := by
    rw [show execBlock (tauPrep.take 1) s =
      (Instr.imm sBOne 1).exec (execBlock (tauPrep.take 0) s) from
        execBlock_succ tauPrep s 0 (by decide)]
    exact imm_val _ _ _ h1w
  have v1 : regVal (execBlock (tauPrep.take 2) s) rA18 = 1 := by
    rw [show execBlock (tauPrep.take 2) s =
      (Instr.imm rA18 1).exec (execBlock (tauPrep.take 1) s) from
        execBlock_succ tauPrep s 1 (by decide)]
    exact imm_val _ _ _ h1w
  have m2 : memVal (execBlock (tauPrep.take 2) s) 1 = u := by
    unfold memVal
    rw [AssemblyP1.Noisy5BLGuardRAM2.mem_execBlock_of_all (tauPrep.take 2) s (by decide)]
    exact hm
  have v2 : regVal (execBlock (tauPrep.take 3) s) sU = u :=
    load_memVal (execBlock (tauPrep.take 2) s) sU rA18 1 u v1 m2 hu
  have ht : tauPrep.take 3 = tauPrep := List.take_of_length_le (by rw [tauPrep_length])
  refine ⟨?_, ?_, ?_⟩
  · rw [← ht]
    exact regVal_carry tauPrep s (j := 1) (k := 3) (by decide) v0 (by decide)
  · rw [← ht]
    exact regVal_carry tauPrep s (j := 2) (k := 3) (by decide) v1 (by decide)
  · rw [← ht]
    exact v2

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- The denominator preparation block loads `B2`. -/
theorem denPrep_spec {w : ℕ} (s : State w) {B2 : ℕ} (hm : memVal s 2 = B2)
    (hB2 : B2 < 2 ^ w) (h2w : 2 < 2 ^ w) :
    regVal (execBlock denPrep s) rA18 = 2 ∧ regVal (execBlock denPrep s) sDenB2 = B2 := by
  have v0 : regVal (execBlock (denPrep.take 1) s) rA18 = 2 := by
    rw [show execBlock (denPrep.take 1) s =
      (Instr.imm rA18 2).exec (execBlock (denPrep.take 0) s) from
        execBlock_succ denPrep s 0 (by decide)]
    exact imm_val _ _ _ h2w
  have m1 : memVal (execBlock (denPrep.take 1) s) 2 = B2 := by
    unfold memVal
    rw [AssemblyP1.Noisy5BLGuardRAM2.mem_execBlock_of_all (denPrep.take 1) s (by decide)]
    exact hm
  have v1 : regVal (execBlock (denPrep.take 2) s) sDenB2 = B2 :=
    load_memVal (execBlock (denPrep.take 1) s) sDenB2 rA18 2 B2 v0 m1 hB2
  have ht : denPrep.take 2 = denPrep := List.take_of_length_le (by rw [denPrep_length])
  refine ⟨?_, ?_⟩
  · rw [← ht]
    exact regVal_carry denPrep s (j := 1) (k := 2) (by decide) v0 (by decide)
  · rw [← ht]
    exact v1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- The accumulator block replaces cell `5` by `ok * bit`. -/
theorem accBlock_spec {w : ℕ} (s : State w) {ok bit : ℕ} (hok : memVal s 5 = ok)
    (hbit : regVal s sBit = bit) (hok1 : ok ≤ 1) (hbit1 : bit ≤ 1)
    (h1w : 1 < 2 ^ w) (h5w : 5 < 2 ^ w) :
    memVal (execBlock accBlock s) 5 = ok * bit ∧
      (∀ a : ℕ, a < 2 ^ w → a ≠ 5 → memVal (execBlock accBlock s) a = memVal s a) := by
  have hokw : ok < 2 ^ w := by omega
  have hbitw : bit < 2 ^ w := by omega
  have hmul : ok * bit < 2 ^ w := by
    have hle : ok * bit ≤ 1 := by
      calc ok * bit ≤ 1 * 1 := Nat.mul_le_mul hok1 hbit1
        _ = 1 := rfl
    exact lt_of_le_of_lt hle h1w
  have v0 : regVal (execBlock (accBlock.take 1) s) rA18 = 5 := by
    rw [show execBlock (accBlock.take 1) s =
      (Instr.imm rA18 5).exec (execBlock (accBlock.take 0) s) from
        execBlock_succ accBlock s 0 (by decide)]
    exact imm_val _ _ _ h5w
  have m1 : memVal (execBlock (accBlock.take 1) s) 5 = ok := by
    unfold memVal
    rw [AssemblyP1.Noisy5BLGuardRAM2.mem_execBlock_of_all (accBlock.take 1) s (by decide)]
    exact hok
  have v1 : regVal (execBlock (accBlock.take 2) s) rA8 = ok :=
    load_memVal (execBlock (accBlock.take 1) s) rA8 rA18 5 ok v0 m1 hokw
  have v2 : regVal (execBlock (accBlock.take 3) s) rA8 = ok * bit :=
    bin_mul_val _ rA8 rA8 sBit ok bit
      (regVal_carry accBlock s (j := 2) (k := 2) (by decide) v1 (by decide))
      (regVal_carry accBlock s (j := 0) (k := 2) (by decide) hbit (by decide)) hmul
  have v3 : memVal (execBlock (accBlock.take 4) s) 5 = ok * bit := by
    rw [show execBlock (accBlock.take 4) s =
      (Instr.store rA18 rA8).exec (execBlock (accBlock.take 3) s) from
        execBlock_succ accBlock s 3 (by decide)]
    exact memVal_store_same _ rA18 rA8 5 (ok * bit)
      (regVal_carry accBlock s (j := 1) (k := 3) (by decide) v0 (by decide))
      (regVal_carry accBlock s (j := 3) (k := 3) (by decide) v2 (by decide))
  have ht : accBlock.take 4 = accBlock := List.take_of_length_le (by rw [accBlock_length])
  have h3mem : (execBlock (accBlock.take 3) s).mem = s.mem :=
    AssemblyP1.Noisy5BLGuardRAM2.mem_execBlock_of_all (accBlock.take 3) s (by decide)
  have hsplit : execBlock accBlock s =
      (Instr.store rA18 rA8).exec (execBlock (accBlock.take 3) s) := by
    rw [← ht]
    exact execBlock_succ accBlock s 3 (by decide)
  have v0' : regVal (execBlock (accBlock.take 3) s) rA18 = 5 :=
    regVal_carry accBlock s (j := 1) (k := 3) (by decide) v0 (by decide)
  have v2' : regVal (execBlock (accBlock.take 3) s) rA8 = ok * bit :=
    regVal_carry accBlock s (j := 3) (k := 3) (by decide) v2 (by decide)
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    exact memVal_store_same _ rA18 rA8 5 (ok * bit) v0' v2'
  · intro a ha hne
    rw [hsplit]
    rw [memVal_store_other _ rA18 rA8 5 (ok * bit) a v0' v2' hne ha]
    unfold memVal
    rw [h3mem]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- The increment block adds one to the window start. -/
theorem incBlock_spec {w : ℕ} (s : State w) {i : ℕ} (hP : regVal s sP = i)
    (hiw : i + 1 < 2 ^ w) (h1w : 1 < 2 ^ w) :
    regVal (execBlock incBlock s) sP = i + 1 := by
  have v0 : regVal (execBlock (incBlock.take 1) s) rA18 = 1 := by
    rw [show execBlock (incBlock.take 1) s =
      (Instr.imm rA18 1).exec (execBlock (incBlock.take 0) s) from
        execBlock_succ incBlock s 0 (by decide)]
    exact imm_val _ _ _ h1w
  have v1 : regVal (execBlock (incBlock.take 2) s) sP = i + 1 :=
    bin_add_val _ sP sP rA18 i 1
      (regVal_carry incBlock s (j := 0) (k := 0) (by decide) hP (by decide))
      (regVal_carry incBlock s (j := 1) (k := 1) (by decide) v0 (by decide)) hiw
  have ht : incBlock.take 2 = incBlock := List.take_of_length_le (by rw [incBlock_length])
  rw [← ht]
  exact v1

/-! ## 5. Helpers -/

/-- A `mov` leaves every other register unchanged. -/
theorem mov_regVal_other {w : ℕ} (s : State w) (d a r : Reg) (h : r ≠ d) :
    regVal ((Instr.mov d a).exec s) r = regVal s r :=
  congrArg Fin.val (instr_frame r (.mov d a) s h)

/-- A store leaves every register unchanged. -/
theorem store_regVal {w : ℕ} (s : State w) (a r q : Reg) :
    regVal ((Instr.store a r).exec s) q = regVal s q :=
  congrArg Fin.val (instr_frame q (.store a r) s trivial)

/-- A primitive instruction preserving a register. -/
theorem preserves_prim {r : Reg} {i : Instr}
    (h : AssemblyP1.CleanRAMRegisterFrame.preservesInstr r i) :
    AssemblyP1.CleanRAMRegisterFrame.preserves r (.prim i) := h

/-- A primitive instruction that does not store is memory-safe. -/
theorem memSafeCode_prim {i : Instr}
    (h : AssemblyP1.Noisy5BLGuardRAM2.memSafe i = true) :
    memSafeCode (.prim i) := h

/-- Equal memory gives equal memory values. -/
theorem memVal_congr {w : ℕ} {s t : State w} {a : ℕ} (h : t.mem = s.mem) :
    memVal t a = memVal s a := by
  unfold memVal
  rw [h]

/-- The register destinations of `bsmallCode` (excluding `23`, which it only
reads). -/
theorem preserves_bsmallCode {r : Reg}
    (h : r ∉ [4, 6, 13, 14, 15, 16]) :
    AssemblyP1.CleanRAMRegisterFrame.preserves r AssemblyP1.Noisy5BLGuardRAM12.bsmallCode := by
  have h' : r ≠ 4 ∧ r ≠ 6 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 := by
    simpa using h
  unfold AssemblyP1.Noisy5BLGuardRAM12.bsmallCode AssemblyP1.Noisy5BLGuardRAM4.clogLoop
  refine ⟨AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests ?_,
    AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests ?_⟩
  · rw [List.all_eq_true]
    intro ii hii
    simp only [AssemblyP1.Noisy5BLGuardRAM12.bsmallPrep, List.mem_cons,
      List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [decide_eq_true_eq]; intro hr; exact h (by rw [hr]; decide))
  · rw [List.all_eq_true]
    intro ii hii
    simp only [clogBody, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl <;>
      (rw [decide_eq_true_eq]; intro hr; exact h (by rw [hr]; decide))

/-! ## 6. The remaining stages -/

/-- The `B_w` stage: move the multiplicity into the halving input and run
the ceil-halving loop. -/
def bStage : Code :=
  Code.seq (Code.prim (Instr.mov sBCnt sC)) AssemblyP1.Noisy5BLGuardRAM12.bsmallCode

/-- The threshold-numerator stage. -/
def tauStage : Code := (block tauPrep).seq (block AssemblyP1.Noisy5BLGuardRAM12.tauNumPrep)

/-- The denominator stage. -/
def denStage : Code := (block denPrep).seq (block AssemblyP1.Noisy5BLGuardRAM12.linDenPrep)

/-- The comparison stage, after moving `d` and `L n` into place. -/
def cmpStage : Code :=
  Code.seq (Code.prim (Instr.bin .mul sN sL sN))
    (Code.seq (Code.prim (Instr.mov sCmpD sD)) (block AssemblyP1.Noisy5BLGuardRAM7.bndCmp))

/-- The accumulator stage. -/
def accStage : Code := block accBlock

/-- The increment stage. -/
def incStage : Code := block incBlock

/-- The whole suffix after the q24 stage. -/
def supSuffix : Code :=
  bStage.seq (tauStage.seq (denStage.seq (cmpStage.seq (accStage.seq incStage))))

/-- The `B_w` stage runs in `10 * clog 2 x + 21` steps, leaves `B_w` in the
halving count and preserves every other register outside the halving
registers. -/
theorem bStage_runs {L n : ℕ} (st : State (width n L)) {c : ℕ}
    (hC : regVal st sC = c) (hL : regVal st sL = L)
    (hc0 : 0 < c) (hcL : c ≤ L)
    (h3L : 3 * L + 1 < 2 ^ width n L) (h1w : 1 < 2 ^ width n L) :
    ∃ t K, Runs bStage st t K ∧
      K = 10 * Nat.clog 2 ((2 * L + c - 1) / c) + 21 ∧
      regVal t sClog = Nat.clog 2 ((2 * L + c - 1) / c) ∧
      (∀ (r : Reg), r ∉ [4, 6, 13, 14, 15, 16] →
        regVal t r = regVal ((Instr.mov sBCnt sC).exec st) r) ∧
      t.mem = st.mem := by
  obtain ⟨t, K, hrun, hclog, hK⟩ :=
    AssemblyP1.Noisy5BLGuardRAM12.bsmallCode_runs ((Instr.mov sBCnt sC).exec st)
      hc0 hcL (by exact (mov_val st sBCnt sC).trans hC) hL h3L h1w
  have hrun1 : Runs bStage st t (1 + 1 + K) := Runs.seq (Runs.prim _ _) hrun
  refine ⟨t, 1 + 1 + K, hrun1, by rw [hK]; ring, hclog, ?_, ?_⟩
  · intro r hr
    exact AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun (preserves_bsmallCode hr)
  · exact AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun1 (by
      unfold bStage AssemblyP1.Noisy5BLGuardRAM12.bsmallCode AssemblyP1.Noisy5BLGuardRAM4.clogLoop
      unfold memSafeCode
      exact ⟨memSafeCode_prim (by decide), memSafeCode_block (by decide),
        memSafeCode_block (by decide)⟩)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- **The rest of the per-word prefix.**  From the q24 outputs (multiplicity,
absolute numerator) of the window at start `i`, the suffix computes `B_w`,
the threshold numerator, the denominator, the comparison bit and the
accumulator product, in `10 * clog 2 x + 89` steps. -/
theorem supSuffix_runsW {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hF : GateFacts n L u) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (_hGenW : gb + L ≤ 2 ^ width n L) (_hReadW : rb + n * L + L < 2 ^ width n L)
    {i ok : ℕ} (hi : i < L)
    (hin : SupIn st L n u B2 rb gb g rr)
    (hPreg : regVal st sP = i)
    (hCreg : regVal st sC = countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩))
    (hDreg : regVal st sD = linD hn hL0 hL g (nodeWindow hL0 g ⟨i, hi⟩) rr)
    (_hB2reg : regVal st sB2 = B2)
    (_hRbreg : regVal st sRb = rb) (_hGbreg : regVal st sGb = gb)
    (hNreg : regVal st sN = n)
    (hOKreg : memVal st 5 = ok) (hokle : ok ≤ 1) :
    ∃ t, Runs supSuffix st t
        (10 * Nat.clog 2 ((2 * L + countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩) - 1) /
          countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)) + 89) ∧
      regVal t sP = i + 1 ∧
      memVal t 5 = ok * (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0) ∧
      regVal t sBit = (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0) ∧
      regVal t sT = linT hn hL0 u g (nodeWindow hL0 g ⟨i, hi⟩) ∧
      regVal t sDen = linDen hn hL0 hL g (nodeWindow hL0 g ⟨i, hi⟩) rr ∧
      (∀ a : ℕ, a < 2 ^ width n L → a ≠ 5 → memVal t a = memVal st a) := by
  have hW35 : 35 ≤ W n L := hF.hW
  have h1w : 1 < 2 ^ width n L := one_lt_pow_width n L
  have h5w : 5 < 2 ^ width n L := lt_pow_width (by norm_num)
  have h2w : 2 < 2 ^ width n L := lt_pow_width (by norm_num)
  have h3L : 3 * L + 1 < 2 ^ width n L := three_mul_add_one_lt_widthW hF hL
  have hLn : L * n < 2 ^ width n L := mul_L_n_lt_widthW hF
  have hLnB2 : L * n * B2 < 2 ^ width n L := mul_L_n_B2_lt_widthW hF h17 hB2def
  have hB2w : B2 < 2 ^ width n L := hB2def ▸ b2_lt_width hW35 h17
  have huw : u < 2 ^ width n L := le_pw_lt_width hW35 hF.huP
  have hiw : i + 1 < 2 ^ width n L := succ_lt_widthW hF hi
  set w : Kmer L := nodeWindow hL0 g ⟨i, hi⟩ with hwdef
  have hc0 : 0 < countSmall hL0 g w :=
    countSmall_pos_of_mem (mem_suppSmall.mpr ⟨⟨i, hi⟩, hwdef.symm⟩)
  have hcL : countSmall hL0 g w ≤ L := countSmall_le hL0 g w
  -- stage A: B_w
  obtain ⟨tA, KA, hrunA, hKA, hclog, hA_pres, hmemA⟩ :=
    bStage_runs st hCreg hin.hL hc0 hcL h3L h1w
  have h23A : regVal tA sBCnt = countSmall hL0 g w :=
    (hA_pres sBCnt (by decide)).trans (mov_val st sBCnt sC |>.trans hCreg)
  have h1A : regVal tA sL = L :=
    (hA_pres sL (by decide)).trans ((mov_regVal_other st sBCnt sC sL (by decide)).trans hin.hL)
  have h0A : regVal tA sN = n :=
    (hA_pres sN (by decide)).trans ((mov_regVal_other st sBCnt sC sN (by decide)).trans hNreg)
  have h19A : regVal tA sP = i :=
    (hA_pres sP (by decide)).trans ((mov_regVal_other st sBCnt sC sP (by decide)).trans hPreg)
  have h30A : regVal tA sD = linD hn hL0 hL g w rr :=
    (hA_pres sD (by decide)).trans ((mov_regVal_other st sBCnt sC sD (by decide)).trans hDreg)
  -- stage B: threshold numerator
  have hprepB : Runs (block tauPrep) tA (execBlock tauPrep tA) 7 := by
    have h := block_runs tauPrep tA
    rw [show 2 * tauPrep.length + 1 = 7 by rw [tauPrep_length]] at h
    exact h
  obtain ⟨hBOne1, hA18_1, hU1⟩ :=
    tauPrep_spec tA ((memVal_congr hmemA).trans hin.hU) huw h1w
  obtain ⟨tB, hrunTau, hTB⟩ :=
    AssemblyP1.Noisy5BLGuardRAM12.tauNumStage_runsW (execBlock tauPrep tA)
      hF hL hu hn h17 g w
      ((regVal_execBlock_of_preserves tauPrep tA sBCnt (preserves_of_all (by decide))).trans h23A)
      hBOne1 hU1
      ((regVal_execBlock_of_preserves tauPrep tA sClog (preserves_of_all (by decide))).trans hclog)
  have hrunB1 : Runs tauStage tA tB 19 := by
    have h := Runs.seq hprepB hrunTau
    exact h
  have hmemB : tB.mem = st.mem :=
    (AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrunB1 (by
      unfold tauStage
      exact ⟨memSafeCode_block (by decide), memSafeCode_block (by decide)⟩)).trans hmemA
  have hTB' : regVal tB sT = linT hn hL0 u g w := by
    have h := congrArg Int.natAbs hTB
    simpa [linT] using h
  have hL1 : regVal (execBlock tauPrep tA) sL = L :=
    (regVal_execBlock_of_preserves tauPrep tA sL (preserves_of_all (by decide))).trans h1A
  have hLB : regVal tB sL = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunTau (r := sL)
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide))).trans hL1
  have hN1 : regVal (execBlock tauPrep tA) sN = n :=
    (regVal_execBlock_of_preserves tauPrep tA sN (preserves_of_all (by decide))).trans h0A
  have hNB : regVal tB sN = n :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunTau (r := sN)
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide))).trans hN1
  -- stage C: denominator
  have hprepC : Runs (block denPrep) tB (execBlock denPrep tB) 5 := by
    have h := block_runs denPrep tB
    rw [show 2 * denPrep.length + 1 = 5 by rw [denPrep_length]] at h
    exact h
  obtain ⟨hA18_2, hB2_2⟩ :=
    denPrep_spec tB ((memVal_congr hmemB).trans hin.hB2) hB2w h2w
  have hLC : regVal (execBlock denPrep tB) sL = L :=
    (regVal_execBlock_of_preserves denPrep tB sL (preserves_of_all (by decide))).trans hLB
  have hNC : regVal (execBlock denPrep tB) sN = n :=
    (regVal_execBlock_of_preserves denPrep tB sN (preserves_of_all (by decide))).trans hNB
  have hDenC : regVal (execBlock AssemblyP1.Noisy5BLGuardRAM12.linDenPrep
      (execBlock denPrep tB)) sDen = L * n * B2 :=
    AssemblyP1.Noisy5BLGuardRAM12.linDenPrep_spec (s := execBlock denPrep tB)
      (L := L) (n := n) (B2 := B2) hLC hNC hB2_2 hLn hLnB2
  have hrunDen : Runs (block AssemblyP1.Noisy5BLGuardRAM12.linDenPrep)
      (execBlock denPrep tB)
      (execBlock AssemblyP1.Noisy5BLGuardRAM12.linDenPrep (execBlock denPrep tB)) 5 := by
    have h := block_runs AssemblyP1.Noisy5BLGuardRAM12.linDenPrep (execBlock denPrep tB)
    rw [show 2 * AssemblyP1.Noisy5BLGuardRAM12.linDenPrep.length + 1 = 5 by
      rw [AssemblyP1.Noisy5BLGuardRAM12.linDenPrep_length]] at h
    exact h
  let tC : State (width n L) :=
    execBlock AssemblyP1.Noisy5BLGuardRAM12.linDenPrep (execBlock denPrep tB)
  have hrunC1 : Runs denStage tB tC 11 := by
    have h := Runs.seq hprepC hrunDen
    exact h
  have hmemC : tC.mem = st.mem :=
    (AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrunC1 (by
      unfold denStage
      exact ⟨memSafeCode_block (by decide), memSafeCode_block (by decide)⟩)).trans hmemB
  have hDenC' : regVal tC sDen = linDen hn hL0 hL g w rr := by
    dsimp only [tC]
    rw [hDenC]
    show L * n * B2 = L * n * (2 * 56 ^ (L - 1))
    rw [hB2def]
  have hT_C : regVal tC sT = linT hn hL0 u g w :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunC1 (r := sT) (by
      unfold denStage
      exact ⟨AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide),
        AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)⟩)).trans hTB'
  have h30C : regVal tC sD = linD hn hL0 hL g w rr :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunC1 (r := sD) (by
      unfold denStage
      exact ⟨AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide),
        AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)⟩)).trans
      ((AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunB1 (r := sD) (by
        unfold tauStage
        exact ⟨AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide),
          AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)⟩)).trans h30A)
  have h19C : regVal tC sP = i :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunC1 (r := sP) (by
      unfold denStage
      exact ⟨AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide),
        AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)⟩)).trans
      ((AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunB1 (r := sP) (by
        unfold tauStage
        exact ⟨AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide),
          AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)⟩)).trans h19A)
  -- stage D: comparison
  have hmul : Runs (.prim (.bin .mul sN sL sN)) tC ((Instr.bin .mul sN sL sN).exec tC) 1 :=
    Runs.prim _ _
  have hL_C : regVal tC sL = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunC1 (r := sL) (by
      unfold denStage
      exact ⟨AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide),
        AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)⟩)).trans
      ((AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunB1 (r := sL) (by
        unfold tauStage
        exact ⟨AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide),
          AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)⟩)).trans h1A)
  have hN_C : regVal tC sN = n :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunC1 (r := sN) (by
      unfold denStage
      exact ⟨AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide),
        AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)⟩)).trans hNB
  have hLn3 : regVal ((Instr.bin .mul sN sL sN).exec tC) sN = L * n :=
    bin_mul_val _ sN sL sN L n hL_C hN_C hLn
  have hmov2 : Runs (.prim (.mov sCmpD sD)) ((Instr.bin .mul sN sL sN).exec tC)
      ((Instr.mov sCmpD sD).exec ((Instr.bin .mul sN sL sN).exec tC)) 1 := Runs.prim _ _
  have hD4 : regVal ((Instr.mov sCmpD sD).exec ((Instr.bin .mul sN sL sN).exec tC)) sCmpD =
      linD hn hL0 hL g w rr :=
    (mov_val _ sCmpD sD).trans
      ((AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hmul (r := sD) (preserves_prim (by decide))).trans h30C)
  have hN4 : regVal ((Instr.mov sCmpD sD).exec ((Instr.bin .mul sN sL sN).exec tC)) sN = L * n :=
    (mov_regVal_other _ sCmpD sD sN (by decide)).trans hLn3
  have hT4 : regVal ((Instr.mov sCmpD sD).exec ((Instr.bin .mul sN sL sN).exec tC)) sT =
      linT hn hL0 u g w :=
    (mov_regVal_other _ sCmpD sD sT (by decide)).trans
      ((AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hmul (r := sT) (preserves_prim (by decide))).trans hT_C)
  have hDen4 : regVal ((Instr.mov sCmpD sD).exec ((Instr.bin .mul sN sL sN).exec tC)) sDen =
      linDen hn hL0 hL g w rr :=
    (mov_regVal_other _ sCmpD sD sDen (by decide)).trans
      ((AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hmul (r := sDen) (preserves_prim (by decide))).trans hDenC')
  obtain ⟨tE, hrunCmp, hbitE⟩ :=
    AssemblyP1.Noisy5BLGuardRAM12.linCmp_runsW
      ((Instr.mov sCmpD sD).exec ((Instr.bin .mul sN sL sN).exec tC))
      hF hL hu hn h17 g w rr hD4 hN4 hT4 hDen4
  have hrunD1 : Runs cmpStage tC tE 19 := by
    have h := Runs.seq hmul (Runs.seq hmov2 hrunCmp)
    exact h
  have hmemE : tE.mem = st.mem :=
    (AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrunD1 (by
      unfold cmpStage
      exact ⟨memSafeCode_prim (by decide), memSafeCode_prim (by decide),
        memSafeCode_block (by decide)⟩)).trans hmemC
  have h5E : memVal tE 5 = ok := (memVal_congr hmemE).trans hOKreg
  -- stage E: accumulator
  have hbit1 : (if smallOK hn hL0 hL u g w rr = true then 1 else 0) ≤ 1 := by
    split <;> omega
  have hacc : Runs accStage tE (execBlock accBlock tE) 9 := by
    have h := block_runs accBlock tE
    rw [show 2 * accBlock.length + 1 = 9 by rw [accBlock_length]] at h
    exact h
  obtain ⟨hacc5, hacc_other⟩ := accBlock_spec tE h5E hbitE hokle hbit1 h1w h5w
  -- stage F: increment
  have hinc : Runs incStage (execBlock accBlock tE) (execBlock incBlock (execBlock accBlock tE)) 5 := by
    have h := block_runs incBlock (execBlock accBlock tE)
    rw [show 2 * incBlock.length + 1 = 5 by rw [incBlock_length]] at h
    exact h
  have hP_F : regVal (execBlock accBlock tE) sP = i :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunD1 (r := sP) (by
      unfold cmpStage
      exact ⟨preserves_prim (by decide), preserves_prim (by decide),
        AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)⟩)).trans
      h19C
  have hincP : regVal (execBlock incBlock (execBlock accBlock tE)) sP = i + 1 :=
    incBlock_spec _ hP_F hiw h1w
  have hincmem : (execBlock incBlock (execBlock accBlock tE)).mem = (execBlock accBlock tE).mem :=
    AssemblyP1.Noisy5BLGuardRAM2.mem_execBlock_of_all incBlock _ (by decide)
  refine ⟨execBlock incBlock (execBlock accBlock tE), ?_, hincP, ?_, hbitE, ?_, ?_, ?_⟩
  · have h := Runs.seq hrunA (Runs.seq hrunB1 (Runs.seq hrunC1 (Runs.seq hrunD1 (Runs.seq hacc hinc))))
    rw [hKA] at h
    rw [show 1 + (10 * Nat.clog 2 ((2 * L + countSmall hL0 g w - 1) / countSmall hL0 g w) + 21) +
        (1 + 19 + (1 + 11 + (1 + 19 + (1 + 9 + 5)))) =
        10 * Nat.clog 2 ((2 * L + countSmall hL0 g w - 1) / countSmall hL0 g w) + 89 from by ring] at h
    rw [hwdef] at h
    exact h
  · rw [show memVal (execBlock incBlock (execBlock accBlock tE)) 5 =
        memVal (execBlock accBlock tE) 5 from memVal_congr hincmem]
    exact hacc5
  · exact (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hinc (r := sT)
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide))).trans
      ((AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hacc (r := sT)
        (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide))).trans
        ((AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunCmp (r := sT)
          (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide))).trans hT4))
  · exact (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hinc (r := sDen)
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide))).trans
      ((AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hacc (r := sDen)
        (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide))).trans
        ((AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunCmp (r := sDen)
          (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide))).trans hDen4))
  · intro a ha hne
    rw [show memVal (execBlock incBlock (execBlock accBlock tE)) a = memVal (execBlock accBlock tE) a
      from memVal_congr hincmem]
    exact (hacc_other a ha hne).trans (memVal_congr hmemE)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- **The prefix of one window start, composed.**  `supQ24_runs` (reload and
the q24 counting / `fhatInt` / numerator stage) followed by the rest of the
per-word prefix (`supSuffix_runs`), as one `Runs` with explicit cost. -/
theorem supPrefix_runsW {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hF : GateFacts n L u) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    {i ok : ℕ} (inv : SupInv hn hL0 hL st u B2 rb gb g rr i ok) (hi : i < L) :
    ∃ t, Runs ((supReloadCode.seq (AssemblyP1.Noisy5BLGuardRAM14.cntCode.seq
          (AssemblyP1.Noisy5BLGuardRAM13.fhatCode.seq
            (block AssemblyP1.Noisy5BLGuardRAM14.dCode)))).seq supSuffix) st t
        (24 * L * L + 4 * L + n * (56 * L + 22) +
          10 * Nat.clog 2 ((2 * L + countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩) - 1) /
            countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)) + 153) ∧
      regVal t sP = i + 1 ∧
      memVal t 5 = ok * (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0) ∧
      regVal t sBit = (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0) ∧
      regVal t sT = linT hn hL0 u g (nodeWindow hL0 g ⟨i, hi⟩) ∧
      regVal t sDen = linDen hn hL0 hL g (nodeWindow hL0 g ⟨i, hi⟩) rr ∧
      (∀ a : ℕ, a < 2 ^ width n L → a ≠ 5 → memVal t a = memVal st a) := by
  have hq := supQ24_runsW hn hL0 hL st g rr hF hu h17 B2 rb gb hB2def hGenW hReadW inv hi
  obtain ⟨t1, hrun1, hrest⟩ := hq
  obtain ⟨hC1, hrest⟩ := hrest
  obtain ⟨hD1, hrest⟩ := hrest
  obtain ⟨hP1, hrest⟩ := hrest
  obtain ⟨hL1, hrest⟩ := hrest
  obtain ⟨hN1, hrest⟩ := hrest
  obtain ⟨hRb1, hrest⟩ := hrest
  obtain ⟨hGb1, hrest⟩ := hrest
  obtain ⟨hOne1, hrest⟩ := hrest
  obtain ⟨hTwo1, hrest⟩ := hrest
  obtain ⟨hB2_1, hrest⟩ := hrest
  obtain ⟨hOK1, hrest⟩ := hrest
  have hmem1 : t1.mem = st.mem := hrest.2.2
  have hsupin : SupIn t1 L n u B2 rb gb g rr :=
    ⟨hL1, inv.hin.h8r, inv.hin.h8g,
     by unfold ReadsFlat at *; intro a b; rw [hmem1]; exact inv.hin.hReads a b,
     by unfold GenomeFlat at *; intro a; rw [hmem1]; exact inv.hin.hGenome a,
     by unfold memVal; rw [hmem1]; exact inv.hin.hN,
     by unfold memVal; rw [hmem1]; exact inv.hin.hU,
     by unfold memVal; rw [hmem1]; exact inv.hin.hB2,
     by unfold memVal; rw [hmem1]; exact inv.hin.hRb,
     by unfold memVal; rw [hmem1]; exact inv.hin.hGb⟩
  obtain ⟨t2, hrun2, hP2, hOK2, hBit2, hT2, hDen2, hmem2⟩ :=
    supSuffix_runsW hn hL0 hL t1 g rr hF hu h17 B2 rb gb hB2def hGenW hReadW hi
      hsupin hP1 hC1 hD1 hB2_1 hRb1 hGb1 hN1 hOK1 inv.hokle
  refine ⟨t2, ?_, hP2, hOK2, hBit2, hT2, hDen2, ?_⟩
  · have h := Runs.seq hrun1 hrun2
    rw [show 1 + (24 * L * L + 4 * L + n * (56 * L + 22) + 63) +
        (10 * Nat.clog 2 ((2 * L + countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩) - 1) /
          countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)) + 89) =
        24 * L * L + 4 * L + n * (56 * L + 22) +
          10 * Nat.clog 2 ((2 * L + countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩) - 1) /
            countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)) + 153 from by ring] at h
    exact h
  · intro a ha hne
    exact (hmem2 a ha hne).trans (memVal_congr hmem1)


/-! ## Strong-gate wrappers (statements preserved) -/

theorem pow35_le_pw {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u) :
    (2 : ℕ) ^ 35 ≤ Pw n L :=
  pow35_le_pwW (GateFacts.of_gate hgate hL hu)

theorem three_mul_add_one_lt_width {n L u : ℕ} (hgate : gate L u n = true)
    (hL : 2 ≤ L) (hu : 3 ≤ u) : 3 * L + 1 < 2 ^ width n L :=
  three_mul_add_one_lt_widthW (GateFacts.of_gate hgate hL hu) hL

theorem mul_L_n_lt_width {n L u : ℕ} (hgate : gate L u n = true)
    (hL : 2 ≤ L) (hu : 3 ≤ u) : L * n < 2 ^ width n L :=
  mul_L_n_lt_widthW (GateFacts.of_gate hgate hL hu)

theorem mul_L_n_B2_lt_width {n L u : ℕ} (hgate : gate L u n = true)
    (hL : 2 ≤ L) (hu : 3 ≤ u) (h17 : L ≤ 17) {B2 : ℕ}
    (hB2 : B2 = 2 * 56 ^ (L - 1)) : L * n * B2 < 2 ^ width n L :=
  mul_L_n_B2_lt_widthW (GateFacts.of_gate hgate hL hu) h17 hB2

theorem succ_lt_width {n L u p : ℕ} (hgate : gate L u n = true)
    (hL : 2 ≤ L) (hu : 3 ≤ u) (hp : p < L) : p + 1 < 2 ^ width n L :=
  succ_lt_widthW (GateFacts.of_gate hgate hL hu) hp

theorem supSuffix_runs {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (_hGenW : gb + L ≤ 2 ^ width n L) (_hReadW : rb + n * L + L < 2 ^ width n L)
    {i ok : ℕ} (hi : i < L)
    (hin : SupIn st L n u B2 rb gb g rr)
    (hPreg : regVal st sP = i)
    (hCreg : regVal st sC = countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩))
    (hDreg : regVal st sD = linD hn hL0 hL g (nodeWindow hL0 g ⟨i, hi⟩) rr)
    (_hB2reg : regVal st sB2 = B2)
    (_hRbreg : regVal st sRb = rb) (_hGbreg : regVal st sGb = gb)
    (hNreg : regVal st sN = n)
    (hOKreg : memVal st 5 = ok) (hokle : ok ≤ 1) :
    ∃ t, Runs supSuffix st t
        (10 * Nat.clog 2 ((2 * L + countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩) - 1) /
          countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)) + 89) ∧
      regVal t sP = i + 1 ∧
      memVal t 5 = ok * (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0) ∧
      regVal t sBit = (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0) ∧
      regVal t sT = linT hn hL0 u g (nodeWindow hL0 g ⟨i, hi⟩) ∧
      regVal t sDen = linDen hn hL0 hL g (nodeWindow hL0 g ⟨i, hi⟩) rr ∧
      (∀ a : ℕ, a < 2 ^ width n L → a ≠ 5 → memVal t a = memVal st a) :=
  supSuffix_runsW hn hL0 hL st g rr (GateFacts.of_gate hgate hL hu) hu h17 B2 rb gb hB2def _hGenW _hReadW hi hin hPreg hCreg hDreg _hB2reg _hRbreg _hGbreg hNreg hOKreg hokle

theorem supPrefix_runs {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    {i ok : ℕ} (inv : SupInv hn hL0 hL st u B2 rb gb g rr i ok) (hi : i < L) :
    ∃ t, Runs ((supReloadCode.seq (AssemblyP1.Noisy5BLGuardRAM14.cntCode.seq
          (AssemblyP1.Noisy5BLGuardRAM13.fhatCode.seq
            (block AssemblyP1.Noisy5BLGuardRAM14.dCode)))).seq supSuffix) st t
        (24 * L * L + 4 * L + n * (56 * L + 22) +
          10 * Nat.clog 2 ((2 * L + countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩) - 1) /
            countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)) + 153) ∧
      regVal t sP = i + 1 ∧
      memVal t 5 = ok * (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0) ∧
      regVal t sBit = (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0) ∧
      regVal t sT = linT hn hL0 u g (nodeWindow hL0 g ⟨i, hi⟩) ∧
      regVal t sDen = linDen hn hL0 hL g (nodeWindow hL0 g ⟨i, hi⟩) rr ∧
      (∀ a : ℕ, a < 2 ^ width n L → a ≠ 5 → memVal t a = memVal st a) :=
  supPrefix_runsW hn hL0 hL st g rr (GateFacts.of_gate hgate hL hu) hu h17 B2 rb gb hB2def hGenW hReadW inv hi

end AssemblyP1.Noisy5BLGuardRAM16
