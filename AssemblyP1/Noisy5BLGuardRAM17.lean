import AssemblyP1.Noisy5BLGuardRAM16

/-!
# Operational word-RAM refinement of the `(S)` linear test `smallLinOK`, part
6: the loop over the window starts
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM16.lean` composed the reload block, the q24
counting stage and the rest of the per-word prefix into one `Runs`
(`supPrefix_runs`) that advances the window start from `i` to `i + 1`, leaves
the `smallOK` bit of the window at `i` in `sBit`, multiplies it into the
scratch accumulator cell `5`, and restores every other memory cell.

This module closes the per-start loop:

* `supCond`: the loop test `sP < sL` into `rCond`;
* `supBody`: the prefix followed by the test;
* `supLoop`: `while sP < sL do supBody`;
* `supPrefixCode_preserves_sL`: the prefix never writes the read length, so
  the test reads the same `L` at every iteration;
* `supPrefix_cost_le`: the prefix costs at most `974 n + 7217` for `L <= 17`
  (`clog_six` bounds the halving count by `6`);
* `supBody_step_runs`: one iteration advances `SupInv` from `i` to `i + 1`,
  multiplying the accumulator by the `smallOK` bit;
* `supLoop_runs`: by induction on `L - i`, the loop ends at `i = L` in at most
  `(L - i) (974 n + 7222) + 1` steps;
* `supLinOK_runs`: the entry test plus the loop, from `SupIn`, `sP = 0` and
  accumulator `1`, ends with the accumulator bit equal to `smallLinOK`, in at
  most `L (974 n + 7222) + 5` steps (so `O(nL)` at `L <= 17`).

The `(S)` short-circuit assembly and the whole-guard assembly are still open;
E43 remains OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM17

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (encode_inj encode_ne ReadsFlat regVal_of_preserves)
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
open AssemblyP1.Noisy5BLGuardRAM16

/-! ## 1. The support loop -/

/-- The loop test: `rCond = (sP < sL)`. -/
def supCond : List Instr := [.bin .lt rCond sP sL]

/-- The per-start prefix of the `(S)` linear test. -/
def supPrefixCode : Code :=
  (supReloadCode.seq (AssemblyP1.Noisy5BLGuardRAM14.cntCode.seq
    (AssemblyP1.Noisy5BLGuardRAM13.fhatCode.seq
      (block AssemblyP1.Noisy5BLGuardRAM14.dCode)))).seq supSuffix

/-- One iteration: the prefix, then the loop test. -/
def supBody : Code := supPrefixCode.seq (block supCond)

/-- The loop over the window starts. -/
def supLoop : Code := .loop rCond supBody

/-- The loop with its entry test. -/
def supLinCode : Code := (block supCond).seq supLoop

theorem supCond_length : supCond.length = 1 := rfl

/-! ## 2. The loop test -/

/-- The test computes `sP < sL` into `rCond`. -/
theorem supCond_spec {w : ℕ} (s : State w) {p q : ℕ}
    (hP : regVal s sP = p) (hL : regVal s sL = q) (h1w : 1 < 2 ^ w) :
    regVal (execBlock supCond s) rCond = (if p < q then 1 else 0) := by
  have h : execBlock supCond s = (Instr.bin .lt rCond sP sL).exec s := rfl
  rw [h]
  exact bin_lt_val _ rCond sP sL p q hP hL h1w

/-- The test writes no register other than `rCond`, so it preserves `sP`. -/
theorem supCond_preserves_sP {w : ℕ} (s : State w) :
    regVal (execBlock supCond s) sP = regVal s sP :=
  regVal_execBlock_of_preserves supCond s sP (preserves_of_all (by decide))

/-- The test preserves `sL`. -/
theorem supCond_preserves_sL {w : ℕ} (s : State w) :
    regVal (execBlock supCond s) sL = regVal s sL :=
  regVal_execBlock_of_preserves supCond s sL (preserves_of_all (by decide))

/-! ## 3. The prefix preserves the read length -/

/-- The per-start prefix never writes `sL`. -/
theorem supPrefixCode_preserves_sL : preserves sL supPrefixCode := by
  unfold supPrefixCode supSuffix bStage tauStage denStage cmpStage accStage incStage
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)
  · exact AssemblyP1.Noisy5BLGuardRAM14.cntCode_preserves (r := sL) (by decide)
  · exact AssemblyP1.Noisy5BLGuardRAM14.fhatCode_preserves (r := sL) (by decide)
  · exact AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)
  · exact ⟨(by decide : preservesInstr sL (Instr.mov sBCnt sC)),
      preserves_bsmallCode (by decide)⟩
  · exact ⟨AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide),
      AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)⟩
  · exact ⟨AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide),
      AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)⟩
  · exact ⟨(by decide : preservesInstr sL (Instr.bin .mul sN sL sN)),
      ⟨(by decide : preservesInstr sL (Instr.mov sCmpD sD)),
        AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)⟩⟩
  · exact AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)
  · exact AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)

/-! ## 4. Cost bounds -/

/-- The ceil-halving count of a window is at most `6` at `L <= 17`. -/
theorem clog_six {L c : ℕ} (hL1 : 1 ≤ L) (hc : 0 < c) (hL : L ≤ 17) :
    Nat.clog 2 ((2 * L + c - 1) / c) ≤ 6 := by
  have hx : (2 * L + c - 1) / c ≤ 2 ^ 6 := by
    have h1 : (2 * L + c - 1) / c ≤ 2 * L := by
      have h : (2 * L + c - 1) / c ≤ (2 * L - 1) / c + 1 := by
        rw [show 2 * L + c - 1 = (2 * L - 1) + c by omega]
        rw [Nat.add_div_right _ hc]
      have h2 : (2 * L - 1) / c ≤ 2 * L - 1 := Nat.div_le_self _ _
      omega
    have h64 : (2 : ℕ) ^ 6 = 64 := by norm_num
    omega
  exact Nat.clog_le_of_le_pow hx

/-- The per-start prefix costs at most `974 n + 7217` words of work at
`L <= 17`. -/
theorem supPrefix_cost_le {L n c : ℕ} (hL1 : 1 ≤ L) (hL : L ≤ 17) (hc : 0 < c) :
    24 * L * L + 4 * L + n * (56 * L + 22) +
        10 * Nat.clog 2 ((2 * L + c - 1) / c) + 153 ≤ 974 * n + 7217 := by
  have hC : Nat.clog 2 ((2 * L + c - 1) / c) ≤ 6 := clog_six hL1 hc hL
  have hLL : L * L ≤ 17 * 17 := Nat.mul_le_mul hL hL
  have h24 : 24 * L * L ≤ 6936 := by
    calc 24 * L * L = 24 * (L * L) := by ring
      _ ≤ 24 * (17 * 17) := Nat.mul_le_mul_left 24 hLL
      _ = 6936 := by norm_num
  have h4L : 4 * L ≤ 68 := by omega
  have hn' : n * (56 * L + 22) ≤ 974 * n := by
    have h := Nat.mul_le_mul_left n (show 56 * L + 22 ≤ 974 by omega)
    rwa [mul_comm n 974] at h
  omega

/-! ## 5. Bit lemmas -/

/-- A product of two `0/1` values is `1` exactly when both are `1`. -/
theorem mul_eq_one {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos a with ha0 | ha1
    · rw [ha0, Nat.zero_mul] at h
      omega
    rcases Nat.eq_zero_or_pos b with hb0 | hb1
    · rw [hb0, Nat.mul_zero] at h
      omega
    exact ⟨by omega, by omega⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- A `0/1` indicator is `1` exactly when its proposition holds. -/
theorem ite_one_eq_one {P : Prop} [Decidable P] : (if P then 1 else 0) = 1 ↔ P := by
  constructor
  · intro h
    by_contra hp
    rw [ite_eq_right hp] at h
    omega
  · intro h
    rw [ite_eq_left h]

/-- The accumulator update: multiplying a `0/1` accumulator by a `0/1` bit
keeps the conjunction of the accumulated meaning and the new bit. -/
theorem ok_mul_bit {P Q : Prop} [Decidable P] {ok : ℕ} (hokle : ok ≤ 1)
    (hsem : ok = 1 ↔ Q) :
    ok * (if P then 1 else 0) = 1 ↔ Q ∧ P := by
  have hb : (if P then 1 else 0) ≤ 1 := by split <;> omega
  rw [mul_eq_one hokle hb, ite_one_eq_one, hsem]

/-! ## 6. Memory helper -/

/-- Equal memory values at an address, together with the encoded value at that
address in the old state, give the encoded value in the new state. -/
theorem mem_eq_of_memVal_eq {w : ℕ} {s t : State w} {a x : ℕ}
    (h : memVal t a = memVal s a) (hs : s.mem (encode w a) = encode w x) :
    t.mem (encode w a) = encode w x := by
  apply Fin.ext
  show (t.mem (encode w a)).val = (encode w x).val
  rw [← hs]
  exact h

/-! ## 7. One iteration -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- **One iteration of the support loop.**  From `SupInv` at a start
`i < L`, the prefix and the test run in the prefix cost plus `4` steps and
give `SupInv` at `i + 1` with the accumulator multiplied by the `smallOK` bit,
and the test register set to `i + 1 < L`. -/
theorem supBody_step_runsW {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hF : GateFacts n L u) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    {i ok : ℕ} (hi : i < L) (inv : SupInv hn hL0 hL st u B2 rb gb g rr i ok) :
    ∃ t, Runs supBody st t
        (24 * L * L + 4 * L + n * (56 * L + 22) +
          10 * Nat.clog 2 ((2 * L + countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩) - 1) /
            countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)) + 153 + 4) ∧
      SupInv hn hL0 hL t u B2 rb gb g rr (i + 1)
        (ok * (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0)) ∧
      regVal t rCond = (if i + 1 < L then 1 else 0) := by
  have h1w : 1 < 2 ^ width n L := one_lt_pow_width n L
  obtain ⟨t1, hrun1, hP1, hOK1, _hBit1, _hT1, _hDen1, hmem1⟩ :=
    supPrefix_runsW hn hL0 hL st g rr hF hu h17 B2 rb gb hB2def hGenW hReadW inv hi
  have hL1 : regVal t1 sL = L :=
    (regVal_of_preserves hrun1 supPrefixCode_preserves_sL).trans inv.hin.hL
  have hrun2 : Runs (block supCond) t1 (execBlock supCond t1) 3 := by
    have h := block_runs supCond t1
    rw [show 2 * supCond.length + 1 = 3 by rw [supCond_length]] at h
    exact h
  have hcond : regVal (execBlock supCond t1) rCond = (if i + 1 < L then 1 else 0) :=
    supCond_spec t1 hP1 hL1 h1w
  have hmem2 : (execBlock supCond t1).mem = t1.mem :=
    mem_execBlock_of_all supCond t1 (by decide)
  refine ⟨execBlock supCond t1, ?_, ?_, hcond⟩
  · simpa [supBody, supPrefixCode, show 1 + (24 * L * L + 4 * L + n * (56 * L + 22) +
        10 * Nat.clog 2 ((2 * L + countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩) - 1) /
          countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)) + 153) + 3 =
        24 * L * L + 4 * L + n * (56 * L + 22) +
          10 * Nat.clog 2 ((2 * L + countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩) - 1) /
            countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)) + 153 + 4 from by ring] using
      Runs.seq hrun1 hrun2
  · -- the invariant at `i + 1`
    have hbit1 : (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0) ≤ 1 := by
      split <;> omega
    have hokle' : ok * (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0) ≤ 1 := by
      calc ok * (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0)
          ≤ 1 * 1 := Nat.mul_le_mul inv.hokle hbit1
        _ = 1 := rfl
    refine ⟨?_, by omega, ?_, ?_, hokle', ?_⟩
    · -- `SupIn`
      refine ⟨?_, inv.hin.h8r, inv.hin.h8g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (regVal_execBlock_of_preserves supCond t1 sL (preserves_of_all (by decide))).trans hL1
      · -- reads flat
        intro a b
        have hA : rb + a.val * L + b.val < 2 ^ width n L := by
          have ha : a.val < n := a.isLt
          have hb : b.val < L := b.isLt
          have hmul : a.val * L + b.val < n * L := by
            have h1 : a.val * L + b.val < (a.val + 1) * L := by
              rw [Nat.add_mul, one_mul]
              omega
            have h2 : a.val + 1 ≤ n := by omega
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right L h2)
          omega
        have hne : rb + a.val * L + b.val ≠ 5 := by
          have := inv.hin.h8r
          omega
        exact mem_eq_of_memVal_eq
          ((memVal_congr hmem2).trans (hmem1 _ hA hne))
          (inv.hin.hReads a b)
      · -- genome flat
        intro j
        have hA : gb + j.val < 2 ^ width n L := by
          have := hGenW
          have := j.isLt
          omega
        have hne : gb + j.val ≠ 5 := by
          have := inv.hin.h8g
          omega
        exact mem_eq_of_memVal_eq
          ((memVal_congr hmem2).trans (hmem1 _ hA hne))
          (inv.hin.hGenome j)
      · exact (memVal_congr hmem2).trans ((hmem1 0 (lt_pow_width (by norm_num)) (by decide)).trans
          inv.hin.hN)
      · exact (memVal_congr hmem2).trans ((hmem1 1 (lt_pow_width (by norm_num)) (by decide)).trans
          inv.hin.hU)
      · exact (memVal_congr hmem2).trans ((hmem1 2 (lt_pow_width (by norm_num)) (by decide)).trans
          inv.hin.hB2)
      · exact (memVal_congr hmem2).trans ((hmem1 3 (lt_pow_width (by norm_num)) (by decide)).trans
          inv.hin.hRb)
      · exact (memVal_congr hmem2).trans ((hmem1 4 (lt_pow_width (by norm_num)) (by decide)).trans
          inv.hin.hGb)
    · -- `sP`
      exact (regVal_execBlock_of_preserves supCond t1 sP (preserves_of_all (by decide))).trans hP1
    · -- `memVal 5`
      exact (memVal_congr hmem2).trans hOK1
    · -- the meaning
      have hstep := ok_mul_bit (P := smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr = true)
        inv.hokle inv.hOKsem
      rw [hstep]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
        · exact h1 j hj'
        · have hje : j = ⟨i, hi⟩ := Fin.ext hj'
          rw [hje]
          exact h2
      · rintro h
        exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h ⟨i, hi⟩ (Nat.lt_succ_self i)⟩

/-! ## 8. The loop -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- **The support loop.**  From `SupInv` at a start `i <= L` with the test
register set, the loop reaches `i = L` in at most
`(L - i) (974 n + 7222) + 1` steps and keeps the invariant. -/
theorem supLoop_runsW {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hF : GateFacts n L u) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    {i ok : ℕ} (hi : i ≤ L)
    (inv : SupInv hn hL0 hL st u B2 rb gb g rr i ok)
    (hcond : regVal st rCond = (if i < L then 1 else 0)) :
    ∃ t K ok', Runs supLoop st t K ∧ K ≤ (L - i) * (974 * n + 7222) + 1 ∧
      SupInv hn hL0 hL t u B2 rb gb g rr L ok' ∧ regVal t rCond = 0 := by
  have hmain : ∀ d, d ≤ L → ∀ (s : State (width n L)) (ok : ℕ),
      SupInv hn hL0 hL s u B2 rb gb g rr (L - d) ok →
      regVal s rCond = (if L - d < L then 1 else 0) →
      ∃ t K ok', Runs supLoop s t K ∧ K ≤ d * (974 * n + 7222) + 1 ∧
        SupInv hn hL0 hL t u B2 rb gb g rr L ok' ∧ regVal t rCond = 0 := by
    intro d
    induction d with
    | zero =>
      intro _ s ok invs hc
      have h0 : regVal s rCond = 0 := by
        rw [hc]
        simp
      exact ⟨s, 1, ok, Runs.done h0, by omega, by simpa using invs, h0⟩
    | succ d ih =>
      intro hd s ok invs hc
      have hlt : L - (d + 1) < L := by omega
      obtain ⟨t1, hrun1, inv1, hcond1⟩ :=
        supBody_step_runsW hn hL0 hL s g rr hF hu h17 B2 rb gb hB2def hGenW hReadW
          hlt invs
      have hidx : L - (d + 1) + 1 = L - d := by omega
      rw [hidx] at inv1 hcond1
      have hcost : 24 * L * L + 4 * L + n * (56 * L + 22) +
          10 * Nat.clog 2 ((2 * L + countSmall hL0 g
            (nodeWindow hL0 g ⟨L - (d + 1), hlt⟩) - 1) /
            countSmall hL0 g (nodeWindow hL0 g ⟨L - (d + 1), hlt⟩)) + 153 + 4
          ≤ 974 * n + 7221 := by
        have hc : 0 < countSmall hL0 g (nodeWindow hL0 g ⟨L - (d + 1), hlt⟩) :=
          countSmall_pos_of_mem (mem_suppSmall.mpr ⟨⟨L - (d + 1), hlt⟩, rfl⟩)
        have h := supPrefix_cost_le (L := L) (n := n)
          (c := countSmall hL0 g (nodeWindow hL0 g ⟨L - (d + 1), hlt⟩))
          (by omega) h17 hc
        omega
      obtain ⟨t2, K2, ok2, hrun2, hK2, inv2, hc2⟩ := ih (by omega) t1 _ inv1 hcond1
      have hne : (s.get rCond).val ≠ 0 := by
        have h1 : regVal s rCond = 1 := by
          rw [hc]
          simp [hlt]
        show regVal s rCond ≠ 0
        rw [h1]
        norm_num
      refine ⟨t2, 1 + (24 * L * L + 4 * L + n * (56 * L + 22) +
          10 * Nat.clog 2 ((2 * L + countSmall hL0 g
            (nodeWindow hL0 g ⟨L - (d + 1), hlt⟩) - 1) /
            countSmall hL0 g (nodeWindow hL0 g ⟨L - (d + 1), hlt⟩)) + 153 + 4) + K2,
        ok2, Runs.more hne hrun1 hrun2, ?_, inv2, hc2⟩
      have hid : (d + 1) * (974 * n + 7222) =
          d * (974 * n + 7222) + (974 * n + 7222) := by ring
      omega
  obtain ⟨t, K, ok', hrun, hK, invL, hc0⟩ := hmain (L - i) (by omega) st ok (by
      rw [show L - (L - i) = i by omega]
      exact inv) (by
      rw [show L - (L - i) = i by omega]
      exact hcond)
  exact ⟨t, K, ok', hrun, hK, invL, hc0⟩

/-! ## 9. The final accumulator bit is `smallLinOK` -/

/-- At `i = L` the accumulated `0/1` bit is `smallLinOK`. -/
theorem ok_final_eq {L n : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L)
    (u : ℕ) (g : DNARead L) (rr : Fin n → DNARead L) {ok : ℕ}
    (hokle : ok ≤ 1)
    (hsem : ok = 1 ↔ ∀ j : Fin L, j.val < L →
      smallOK hn hL0 hL u g (nodeWindow hL0 g j) rr = true) :
    ok = (if smallLinOK hn hL0 hL u g rr then 1 else 0) := by
  have hall : (∀ j : Fin L, j.val < L →
        smallOK hn hL0 hL u g (nodeWindow hL0 g j) rr = true) ↔
      smallLinOK hn hL0 hL u g rr = true := by
    rw [smallLinOK_iff_all_starts hn hL0 hL]
    constructor
    · intro h j
      exact h j j.isLt
    · intro h j _
      exact h j
  have hiff : ok = 1 ↔ smallLinOK hn hL0 hL u g rr = true := hsem.trans hall
  by_cases h : smallLinOK hn hL0 hL u g rr = true
  · rw [h, ite_eq_left rfl]
    exact hiff.mpr h
  · rw [ite_eq_right h]
    have hok : ok ≠ 1 := fun ho => h (hiff.mp ho)
    omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- **The `(S)` linear test loop, from the prepared input state.**  With the
flat read and genome regions and the scratch constants prepared, `sP = 0` and
the accumulator cell `5` equal to `1`, the entry test and the loop run in at
most `L (974 n + 7222) + 5` steps and leave the accumulator bit equal to
`smallLinOK` (`O(nL)` at `L <= 17`). -/
theorem supLinOK_runsW {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hF : GateFacts n L u) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hin : SupIn st L n u B2 rb gb g rr)
    (hP0 : regVal st sP = 0) (hOK0 : memVal st 5 = 1) :
    ∃ t K, Runs supLinCode st t K ∧ K ≤ L * (974 * n + 7222) + 5 ∧
      memVal t 5 = (if smallLinOK hn hL0 hL u g rr then 1 else 0) ∧
      SupIn t L n u B2 rb gb g rr := by
  have h1w : 1 < 2 ^ width n L := one_lt_pow_width n L
  have hrun0 : Runs (block supCond) st (execBlock supCond st) 3 := by
    have h := block_runs supCond st
    rw [show 2 * supCond.length + 1 = 3 by rw [supCond_length]] at h
    exact h
  have hmem0 : (execBlock supCond st).mem = st.mem :=
    mem_execBlock_of_all supCond st (by decide)
  have hpP : regVal (execBlock supCond st) sP = 0 :=
    (supCond_preserves_sP st).trans hP0
  have hsl : regVal (execBlock supCond st) sL = L :=
    (supCond_preserves_sL st).trans hin.hL
  have hcond : regVal (execBlock supCond st) rCond = 1 := by
    have h := supCond_spec st hP0 hin.hL h1w
    rw [ite_eq_left hL0] at h
    exact h
  have hin' : SupIn (execBlock supCond st) L n u B2 rb gb g rr := by
    refine ⟨hsl, hin.h8r, hin.h8g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      rw [hmem0]
      exact hin.hReads a b
    · intro j
      rw [hmem0]
      exact hin.hGenome j
    · exact (memVal_congr hmem0).trans hin.hN
    · exact (memVal_congr hmem0).trans hin.hU
    · exact (memVal_congr hmem0).trans hin.hB2
    · exact (memVal_congr hmem0).trans hin.hRb
    · exact (memVal_congr hmem0).trans hin.hGb
  have inv0 : SupInv hn hL0 hL (execBlock supCond st) u B2 rb gb g rr 0 1 :=
    ⟨hin', by omega, hpP, (memVal_congr hmem0).trans hOK0, by norm_num, by
      constructor
      · intro _ j hj
        omega
      · intro _
        rfl⟩
  obtain ⟨t, K, ok', hrun, hK, invL, _hc⟩ :=
    supLoop_runsW hn hL0 hL (execBlock supCond st) g rr hF hu h17 B2 rb gb hB2def
      hGenW hReadW (i := 0) (ok := 1) (by omega) inv0 (by
        rw [hcond]
        exact (ite_eq_left hL0).symm)
  have hK' : K ≤ L * (974 * n + 7222) + 1 := by
    simpa using hK
  refine ⟨t, 1 + 3 + K, Runs.seq hrun0 hrun, by omega, ?_, invL.hin⟩
  exact invL.hOK.trans (ok_final_eq hn hL0 hL u g rr invL.hokle invL.hOKsem)


/-! ## Strong-gate wrappers (statements preserved) -/

theorem supBody_step_runs {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    {i ok : ℕ} (hi : i < L) (inv : SupInv hn hL0 hL st u B2 rb gb g rr i ok) :
    ∃ t, Runs supBody st t
        (24 * L * L + 4 * L + n * (56 * L + 22) +
          10 * Nat.clog 2 ((2 * L + countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩) - 1) /
            countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)) + 153 + 4) ∧
      SupInv hn hL0 hL t u B2 rb gb g rr (i + 1)
        (ok * (if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0)) ∧
      regVal t rCond = (if i + 1 < L then 1 else 0) :=
  supBody_step_runsW hn hL0 hL st g rr (GateFacts.of_gate hgate hL hu) hu h17 B2 rb gb hB2def hGenW hReadW hi inv

theorem supLoop_runs {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    {i ok : ℕ} (hi : i ≤ L)
    (inv : SupInv hn hL0 hL st u B2 rb gb g rr i ok)
    (hcond : regVal st rCond = (if i < L then 1 else 0)) :
    ∃ t K ok', Runs supLoop st t K ∧ K ≤ (L - i) * (974 * n + 7222) + 1 ∧
      SupInv hn hL0 hL t u B2 rb gb g rr L ok' ∧ regVal t rCond = 0 :=
  supLoop_runsW hn hL0 hL st g rr (GateFacts.of_gate hgate hL hu) hu h17 B2 rb gb hB2def hGenW hReadW hi inv hcond

theorem supLinOK_runs {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hin : SupIn st L n u B2 rb gb g rr)
    (hP0 : regVal st sP = 0) (hOK0 : memVal st 5 = 1) :
    ∃ t K, Runs supLinCode st t K ∧ K ≤ L * (974 * n + 7222) + 5 ∧
      memVal t 5 = (if smallLinOK hn hL0 hL u g rr then 1 else 0) ∧
      SupIn t L n u B2 rb gb g rr :=
  supLinOK_runsW hn hL0 hL st g rr (GateFacts.of_gate hgate hL hu) hu h17 B2 rb gb hB2def hGenW hReadW hin hP0 hOK0

end AssemblyP1.Noisy5BLGuardRAM17
