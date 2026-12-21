import AssemblyP1.Noisy5BLGuardRAM48

/-!
# The `bT` scratch cell (#506 milestone 3, exactly `epsilon = 1/20`, E43)

`Noisy5BLGuardRAM48` computes the `bndBase` cell.  This module computes the
last prepared high scratch cell of `GuardIn20W0`, the `bT` cell
`SBw n L + 11`, where `bT L u = 64 * (u + 4 + ceilLog2 (16 * L))`.

`ceilLog2 (16 * L)` is the number of halvings of `16 * L - 1` down to zero;
`btLoop_runs` proves this by strong induction, with the exact step count
`10 * ceilLog2 (16 * L) + 1` (ten steps per halving, one final test).  The
setup `btSetup` forms `16 * L - 1`, the finish block forms
`64 * (u + 4 + ceilLog2 (16 * L))` and stores it at `SBw n L + 11`.
`setup_runs49` then reassembles `GuardIn20W0` from a layout that prepares
neither high cell `8` nor `11`.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM49

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  regVal_execBlock_of_preserves mem_execBlock_of_all preserves_of_all)
open AssemblyP1.Noisy5BLGuardRAM6 (execBlock_append)
open AssemblyP1.Noisy5BLGuardRAM4 (mov_val)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def memVal_store_same memVal_store_other
  load_memVal one_lt_pow_width lt_pow_width)
open AssemblyP1.CleanRAMRegisterFrame (preservesInstr)
open AssemblyP1.Noisy5BLGuardCost (GateFacts Pw)
open AssemblyP1.CleanScoreWidth (W)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw SBw_add_lt_width)
open AssemblyP1.Noisy5BLGuardRAM30 (LayoutW layoutW_facts cbW qBaseW gBaseW rbW gbW bndBaseW
  nL_ge)
open AssemblyP1.Noisy5BLGuardRAM (ReadsFlat CntMem)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM19 (cellN cellRb cellGb)
open AssemblyP1.Noisy5BLGuardRAM45 (GuardIn20W0 globalCode e43_global_runsW)
open AssemblyP1.Noisy5BLGuardRAM37 (mem_eq_of_memVal_eq)
open AssemblyP1.Noisy5BLGuardRAM46 (powCode powCode_runs)
open AssemblyP1.Noisy5BLGuardRAM47 (Src rN rL rU rV rT rSB rK rAdr rW rY valCode cellCode
  cellValue flat specs offsets prepCode prep_runs)
open AssemblyP1.Noisy5BLGuardRAM48 (offsets48 specs48 specs48_fst hOffNe11_48 hOffLe48
  scratch_runs48)
open AssemblyP1.Noisy5BLGuardRAM7 (bT bDen GB)
open AssemblyP1.Noisy5BLGuardRAM18 (outOK)
open AssemblyP1.Noisy5BLGuardPsi (GQ ceilLog2 gate)
open AssemblyP1.Noisy5BLGuardExact (psiOK)
open AssemblyP1.Noisy5BLGuardRAM15 (b2_lt_width)
open AssemblyP1.Noisy5BLGuardRAM30 (le_two_pow)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.ResearchQuestions (DNA DNARead)

/-! ## 1. Division in a register -/

/-- Division of register values (division by zero is the machine's `0`). -/
theorem bin_div_val {w : ℕ} (s : State w) (d a b : Reg) (x y : ℕ)
    (ha : regVal s a = x) (hb : regVal s b = y) :
    regVal ((Instr.bin .div d a b).exec s) d = x / y := by
  have h1 : regVal ((Instr.bin .div d a b).exec s) d = (Bin.div.eval (s.get a) (s.get b)).val :=
    at_put_same s d _
  rw [h1]
  show (CleanRAMArithmetic.div (s.get a) (s.get b)).val = _
  rw [CleanRAMArithmetic.div_exact]
  change regVal s a / regVal s b = _
  rw [ha, hb]

/-! ## 2. Halving reaches zero after `ceilLog2` steps -/

/-- `m / 2^j = 0` exactly when `m < 2^j`. -/
theorem div_pow_two_eq_zero (m j : ℕ) : m / 2 ^ j = 0 ↔ m < 2 ^ j := by
  constructor
  · intro h
    by_contra hlt
    have hpos : 0 < m / 2 ^ j :=
      Nat.div_pos (Nat.le_of_not_lt hlt) (Nat.two_pow_pos j)
    omega
  · intro h
    exact Nat.div_eq_of_lt h

/-- `ceilLog2 (x+1)` counts the halvings of `x` down to zero: one more than
the count for `x/2`. -/
theorem clog_two_succ {x : ℕ} (hx : 1 ≤ x) :
    Nat.clog 2 (x + 1) = Nat.clog 2 (x / 2 + 1) + 1 := by
  have h := Nat.clog_of_one_lt (b := 2) (n := x + 1) (by norm_num) (by omega)
  have hdiv : (x + 1 + 2 - 1) / 2 = x / 2 + 1 := by
    rw [show x + 1 + 2 - 1 = x + 1 * 2 by omega,
      Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
  rw [hdiv] at h
  exact h

/-! ## 3. The program -/

/-- The halving loop body: `rW := rW / 2`, `rT := rT + 1`. -/
def btBody : List Instr := [.imm rK 2, .bin .div rW rW rK, .imm rY 1, .bin .add rT rT rY]

/-- `rW := 16*L - 1`, `rT := 0`. -/
def btSetup : List Instr :=
  [.imm rK 16, .bin .mul rW rL rK, .imm rY 1, .bin .sub rW rW rY, .imm rT 0]

/-- The halving loop. -/
def btLoop : Code := .loop rW (block btBody)

/-- Form `64 * (u + 4 + ceilLog2 (16*L))` and store it in the `bT` cell. -/
def btFinish : List Instr :=
  [.imm rK 4, .bin .add rV rU rK, .bin .add rV rV rT, .imm rK 64,
   .bin .mul rV rV rK, .imm rK 11, .bin .add rAdr rSB rK, .store rAdr rV]

/-- The `bT` cell program. -/
def btCode : Code := .seq (block btSetup) (.seq btLoop (block btFinish))

theorem btSetup_length : btSetup.length = 5 := rfl

theorem btBody_length : btBody.length = 4 := rfl

theorem btFinish_length : btFinish.length = 8 := rfl

/-! ## 4. One halving step -/

/-- The body only writes `rW`, `rT`, `rK` and `rY`. -/
theorem btBody_frame {w : ℕ} (s : State w) (r : Reg) (hr : r ∉ [rW, rT, rK, rY]) :
    regVal (execBlock btBody s) r = regVal s r :=
  regVal_execBlock_of_preserves btBody s r (by
    intro i hi
    simp only [btBody, List.mem_cons, List.mem_nil_iff, or_false] at hi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    have hr' : r ≠ rW ∧ r ≠ rT ∧ r ≠ rK ∧ r ≠ rY := by simpa using hr
    rcases hi with rfl | rfl | rfl | rfl
    · exact (by simpa [preservesInstr] using hr'.2.2.1)
    · exact (by simpa [preservesInstr] using hr'.1)
    · exact (by simpa [preservesInstr] using hr'.2.2.2)
    · exact (by simpa [preservesInstr] using hr'.2.1))


/-- One iteration of the halving loop: from `rW = x` and `rT = k`, the body
runs `9` steps and leaves `rW = x/2`, `rT = k+1`. -/
theorem btBody_runs {w : ℕ} (s : State w) (x k : ℕ)
    (hW : regVal s rW = x) (hT : regVal s rT = k)
    (h2w : 2 < 2 ^ w) (h1w : 1 < 2 ^ w) (hk : k + 1 < 2 ^ w) :
    ∃ t, Runs (block btBody) s t 9 ∧ regVal t rW = x / 2 ∧ regVal t rT = k + 1 ∧
      t.mem = s.mem ∧ (∀ r : Reg, r ∉ [rW, rT, rK, rY] → regVal t r = regVal s r) := by
  let s1 := (Instr.imm rK 2).exec s
  let s2 := (Instr.bin .div rW rW rK).exec s1
  let s3 := (Instr.imm rY 1).exec s2
  let s4 := (Instr.bin .add rT rT rY).exec s3
  have hW1 : regVal s1 rW = x :=
    (regVal_execBlock_of_preserves [Instr.imm rK 2] s rW (by decide)).trans hW
  have hK1 : regVal s1 rK = 2 := imm_val s rK 2 h2w
  have hW2 : regVal s2 rW = x / 2 := bin_div_val s1 rW rW rK x 2 hW1 hK1
  have hT2 : regVal s2 rT = k :=
    (regVal_execBlock_of_preserves [Instr.bin .div rW rW rK] s1 rT (by decide)).trans hT
  have hY3 : regVal s3 rY = 1 := imm_val s2 rY 1 h1w
  have hT3 : regVal s3 rT = k :=
    (regVal_execBlock_of_preserves [Instr.imm rY 1] s2 rT (by decide)).trans hT2
  have hT4 : regVal s4 rT = k + 1 := bin_add_val s3 rT rT rY k 1 hT3 hY3 hk
  have hW4 : regVal s4 rW = x / 2 :=
    (regVal_execBlock_of_preserves [Instr.bin .add rT rT rY] s3 rW (by decide)).trans hW2
  exact ⟨s4, by
    have h := block_runs btBody s
    rw [show execBlock btBody s = s4 from rfl, btBody_length,
      show 2 * 4 + 1 = 9 from rfl] at h
    exact h, hW4, hT4, mem_execBlock_of_all btBody s (by decide), btBody_frame s⟩

/-! ## 5. The halving loop -/

/-- **The halving loop.**  From `rW = x` and `rT = k`, the loop runs
`10 * ceilLog2 (x+1) + 1` steps and leaves `rW = 0` and
`rT = k + ceilLog2 (x+1)`. -/
theorem btLoop_runs {w : ℕ} (s : State w) (x k : ℕ)
    (hW : regVal s rW = x) (hT : regVal s rT = k)
    (h2w : 2 < 2 ^ w) (h1w : 1 < 2 ^ w)
    (hk : k + Nat.clog 2 (x + 1) < 2 ^ w) :
    ∃ t, Runs btLoop s t (10 * Nat.clog 2 (x + 1) + 1) ∧
      regVal t rW = 0 ∧ regVal t rT = k + Nat.clog 2 (x + 1) ∧ t.mem = s.mem ∧
      (∀ r : Reg, r ∉ [rW, rT, rK, rY] → regVal t r = regVal s r) := by
  induction x using Nat.strong_induction_on generalizing s k with
  | _ x ih =>
    rcases x with _ | y
    · have h0 : regVal s rW = 0 := hW
      refine ⟨s, Runs.done h0, h0, ?_, rfl, fun r _ => rfl⟩
      rw [hT, Nat.clog_one_right, Nat.add_zero]
    · have hW' : regVal s rW = y + 1 := hW
      have hk' : k + Nat.clog 2 (y + 1 + 1) < 2 ^ w := hk
      have hcs : Nat.clog 2 ((y + 1) / 2 + 1) + 1 = Nat.clog 2 (y + 1 + 1) :=
        (clog_two_succ (x := y + 1) (by omega)).symm
      have hclogpos : 0 < Nat.clog 2 (y + 1 + 1) := by
        rw [← hcs]
        omega
      have hk0 : k + 1 < 2 ^ w := by omega
      have hk1 : (k + 1) + Nat.clog 2 ((y + 1) / 2 + 1) < 2 ^ w := by omega
      obtain ⟨t1, hbody, hW1, hT1, hMem1, hFr1⟩ := btBody_runs s (y + 1) k hW' hT h2w h1w hk0
      obtain ⟨t2, hrest, hW2, hT2, hMem2, hFr2⟩ :=
        ih ((y + 1) / 2) (by omega) t1 (k + 1) hW1 hT1 hk1
      have hcost : 1 + 9 + (10 * Nat.clog 2 ((y + 1) / 2 + 1) + 1) =
          10 * Nat.clog 2 (y + 1 + 1) + 1 := by
        rw [← hcs]
        ring
      refine ⟨t2, hcost ▸ Runs.more (by show regVal s rW ≠ 0; rw [hW]; omega) hbody hrest,
        hW2, ?_, hMem2.trans hMem1, fun r hr => (hFr2 r hr).trans (hFr1 r hr)⟩
      rw [hT2]
      omega

/-! ## 6. The whole `bT` program -/

/-- `16 * L < 2 ^ width` (the setup multiplies `L` by `16`). -/
theorem sixteen_L_lt_width {n L u : ℕ} (hF : GateFacts n L u) : 16 * L < 2 ^ width n L := by
  have hW1 : 1 ≤ W n L := by have := hF.hW; omega
  have hle : 16 * L ≤ 2 ^ 4 * 2 ^ W n L := by
    calc 16 * L = 2 ^ 4 * L := by norm_num
      _ ≤ 2 ^ 4 * Pw n L := Nat.mul_le_mul_left _ hF.hLP
      _ = 2 ^ 4 * 2 ^ W n L := rfl
  have h4 : 2 ^ 4 * 2 ^ W n L =
      2 ^ (4 + W n L) := by rw [Nat.pow_add]
  have hexp : 4 + W n L < 16 * W n L := by
    omega
  have hlt : 2 ^ (4 + W n L) <
      2 ^ (16 * W n L) :=
    Nat.pow_lt_pow_right (by norm_num) hexp
  have hwidth : 2 ^ (16 * W n L) = 2 ^ width n L := by
    unfold width
    rfl
  rw [h4] at hle
  rw [hwidth] at hlt
  exact lt_of_le_of_lt hle hlt

/-- **The `bT` cell program.**  From the source invariant, `btCode` runs in
`10 * ceilLog2 (16*L) + 31` steps, stores `bT L u` in the high cell
`SBw n L + 11`, preserves the source registers and changes no other cell. -/
theorem btCode_runs {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (s : State (width n L)) (hN : regVal s rN = n) (hL : regVal s rL = L)
    (hU : regVal s rU = u) (hSB : regVal s rSB = SBw n L) :
    ∃ t, Runs btCode s t (10 * ceilLog2 (16 * L) + 31) ∧
      memVal t (SBw n L + 11) = bT L u ∧
      regVal t rN = n ∧ regVal t rL = L ∧ regVal t rU = u ∧
      regVal t rSB = SBw n L ∧
      (∀ x, x < 2 ^ width n L → x ≠ SBw n L + 11 → memVal t x = memVal s x) := by
  have hLa := layoutW_facts hF hL2
  have h16L : 16 * L < 2 ^ width n L := sixteen_L_lt_width hF
  have h2w : 2 < 2 ^ width n L := lt_pow_width (by norm_num)
  have h1w : 1 < 2 ^ width n L := lt_pow_width (by norm_num)
  have h64w : 64 < 2 ^ width n L := lt_pow_width (by norm_num)
  -- (A) the setup block
  have hK16 : regVal (execBlock [Instr.imm rK 16] s) rK = 16 :=
    imm_val s rK 16 (lt_pow_width (by norm_num))
  have hL0 : regVal (execBlock [Instr.imm rK 16] s) rL = L :=
    (regVal_execBlock_of_preserves [Instr.imm rK 16] s rL (by decide)).trans hL
  have hW16 : regVal (execBlock [Instr.imm rK 16, Instr.bin .mul rW rL rK] s) rW = 16 * L := by
    have h := bin_mul_val (execBlock [Instr.imm rK 16] s) rW rL rK L 16 hL0 hK16
      (by rw [mul_comm]; exact h16L)
    exact h.trans (by rw [mul_comm])
  let s1 := execBlock btSetup s
  have hSetup : Runs (block btSetup) s s1 (2 * 5 + 1) := by
    have h := block_runs btSetup s
    rw [show execBlock btSetup s = s1 from rfl, btSetup_length] at h
    exact h
  have hY1 : regVal (execBlock [Instr.imm rK 16, Instr.bin .mul rW rL rK, Instr.imm rY 1] s) rY = 1 :=
    imm_val _ rY 1 h1w
  have hWsub : regVal (execBlock [Instr.imm rK 16, Instr.bin .mul rW rL rK, Instr.imm rY 1,
      Instr.bin .sub rW rW rY] s) rW = 16 * L - 1 :=
    bin_sub_val _ rW rW rY (16 * L) 1 hW16 hY1
  have hW1 : regVal s1 rW = 16 * L - 1 :=
    (regVal_execBlock_of_preserves [Instr.imm rT 0] _ rW (by decide)).trans hWsub
  have hT1 : regVal s1 rT = 0 := imm_val _ rT 0 (by positivity)
  have hSrc1 : regVal s1 rN = n ∧ regVal s1 rL = L ∧ regVal s1 rU = u ∧
      regVal s1 rSB = SBw n L := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (regVal_execBlock_of_preserves btSetup s rN (by decide)).trans hN
    · exact (regVal_execBlock_of_preserves btSetup s rL (by decide)).trans hL
    · exact (regVal_execBlock_of_preserves btSetup s rU (by decide)).trans hU
    · exact (regVal_execBlock_of_preserves btSetup s rSB (by decide)).trans hSB
  -- (B) the halving loop
  have hclog_lt : Nat.clog 2 (16 * L) < 2 ^ width n L :=
    lt_of_le_of_lt (Nat.clog_le_of_le_pow (by
      have := Noisy5BLGuardRAM30.le_two_pow (16 * L)
      exact this)) h16L
  obtain ⟨s2, hLoop, hW2, hT2, hMemLoop, hFrLoop⟩ :=
    btLoop_runs s1 (16 * L - 1) 0 hW1 hT1 h2w h1w (by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ 16 * L)] using hclog_lt)
  have hMemSetup : s1.mem = s.mem := mem_execBlock_of_all btSetup s (by decide)
  have hclog : 0 + Nat.clog 2 (16 * L - 1 + 1) = ceilLog2 (16 * L) := by
    have hpos : 0 < 16 * L := by omega
    rw [Nat.zero_add, Nat.sub_add_cancel (by omega)]
    rfl
  have hT2' : regVal s2 rT = ceilLog2 (16 * L) := by
    rw [hclog] at hT2
    exact hT2
  have hU2 : regVal s2 rU = u := (hFrLoop rU (by decide)).trans hSrc1.2.2.1
  have hsum_le : u + 4 + ceilLog2 (16 * L) ≤ bT L u := by
    unfold bT
    exact Nat.le_mul_of_pos_left _ (by norm_num)
  have hu4 : u + 4 < 2 ^ width n L := lt_of_le_of_lt (by omega) hLa.hbTW
  have hsum : u + 4 + ceilLog2 (16 * L) < 2 ^ width n L := lt_of_le_of_lt hsum_le hLa.hbTW
  -- (C) the finish block, one instruction at a time
  let t1 := (Instr.imm rK 4).exec s2
  let t2 := (Instr.bin .add rV rU rK).exec t1
  let t3 := (Instr.bin .add rV rV rT).exec t2
  let t4 := (Instr.imm rK 64).exec t3
  let t5 := (Instr.bin .mul rV rV rK).exec t4
  let t6 := (Instr.imm rK 11).exec t5
  let t7 := (Instr.bin .add rAdr rSB rK).exec t6
  let t8 := (Instr.store rAdr rV).exec t7
  have hK1 : regVal t1 rK = 4 := imm_val s2 rK 4 (lt_pow_width (by norm_num))
  have hU1 : regVal t1 rU = u :=
    (regVal_execBlock_of_preserves [Instr.imm rK 4] s2 rU (by decide)).trans hU2
  have hV2 : regVal t2 rV = u + 4 := bin_add_val t1 rV rU rK u 4 hU1 hK1 hu4
  have hT2 : regVal t2 rT = ceilLog2 (16 * L) :=
    (regVal_execBlock_of_preserves [Instr.bin .add rV rU rK] t1 rT (by decide)).trans
      ((regVal_execBlock_of_preserves [Instr.imm rK 4] s2 rT (by decide)).trans hT2')
  have hV3 : regVal t3 rV = u + 4 + ceilLog2 (16 * L) :=
    bin_add_val t2 rV rV rT (u + 4) (ceilLog2 (16 * L)) hV2 hT2 hsum
  have hK4 : regVal t4 rK = 64 := imm_val t3 rK 64 h64w
  have hV4 : regVal t4 rV = u + 4 + ceilLog2 (16 * L) := by
    show regVal ((Instr.imm rK 64).exec t3) rV = _
    exact (regVal_execBlock_of_preserves [Instr.imm rK 64] t3 rV (by decide)).trans hV3
  have hfit : (u + 4 + ceilLog2 (16 * L)) * 64 < 2 ^ width n L := by
    rw [mul_comm]
    exact hLa.hbTW
  have hV5 : regVal t5 rV = bT L u :=
    (bin_mul_val t4 rV rV rK (u + 4 + ceilLog2 (16 * L)) 64 hV4 hK4 hfit).trans
      (by unfold bT; ring)
  have hK6 : regVal t6 rK = 11 := imm_val t5 rK 11 (lt_pow_width (by norm_num))
  have hSB2 : regVal s2 rSB = SBw n L := (hFrLoop rSB (by decide)).trans hSrc1.2.2.2
  have hSB6 : regVal t6 rSB = SBw n L :=
    (regVal_execBlock_of_preserves [Instr.imm rK 4, Instr.bin .add rV rU rK,
      Instr.bin .add rV rV rT, Instr.imm rK 64, Instr.bin .mul rV rV rK,
      Instr.imm rK 11] s2 rSB (by decide)).trans hSB2
  have hAdr7 : regVal t7 rAdr = SBw n L + 11 :=
    bin_add_val t6 rAdr rSB rK (SBw n L) 11 hSB6 hK6 (SBw_add_lt_width n L 11 (by norm_num))
  have hV7 : regVal t7 rV = bT L u :=
    (regVal_execBlock_of_preserves [Instr.imm rK 11, Instr.bin .add rAdr rSB rK] t5 rV
      (by decide)).trans hV5
  have hV8 : regVal t8 rV = bT L u := by
    show regVal ((Instr.store rAdr rV).exec t7) rV = _
    exact (regVal_execBlock_of_preserves [Instr.store rAdr rV] t7 rV (by decide)).trans hV7
  have hAdr8 : regVal t8 rAdr = SBw n L + 11 := by
    show regVal ((Instr.store rAdr rV).exec t7) rAdr = _
    exact (regVal_execBlock_of_preserves [Instr.store rAdr rV] t7 rAdr (by decide)).trans hAdr7
  have hMem8 : memVal t8 (SBw n L + 11) = bT L u :=
    memVal_store_same t7 rAdr rV (SBw n L + 11) (bT L u) hAdr7 hV7
  have hMem8out : ∀ x, x < 2 ^ width n L → x ≠ SBw n L + 11 → memVal t8 x = memVal s2 x := by
    intro x hx hx11
    have hstore := memVal_store_other t7 rAdr rV (SBw n L + 11) (bT L u) x hAdr7 hV7 hx11 hx
    have hpre : memVal t7 x = memVal s2 x := by
      show (t7.mem (encode (width n L) x)).val = (s2.mem (encode (width n L) x)).val
      have hmem : t7.mem = s2.mem :=
        mem_execBlock_of_all [Instr.imm rK 4, Instr.bin .add rV rU rK,
          Instr.bin .add rV rV rT, Instr.imm rK 64, Instr.bin .mul rV rV rK,
          Instr.imm rK 11, Instr.bin .add rAdr rSB rK] s2 (by decide)
      rw [hmem]
    rw [show memVal t8 x = memVal t7 x from hstore, hpre]
  -- (D) assembly
  let s3 := execBlock btFinish s2
  have hs3 : s3 = t8 := rfl
  have hFinish : Runs (block btFinish) s2 s3 (2 * 8 + 1) := by
    have h := block_runs btFinish s2
    rw [show execBlock btFinish s2 = s3 from rfl, btFinish_length] at h
    exact h
  have hN3 : regVal s3 rN = n :=
    (regVal_execBlock_of_preserves btFinish s2 rN (by decide)).trans
      ((hFrLoop rN (by decide)).trans hSrc1.1)
  have hL3 : regVal s3 rL = L :=
    (regVal_execBlock_of_preserves btFinish s2 rL (by decide)).trans
      ((hFrLoop rL (by decide)).trans hSrc1.2.1)
  have hU3 : regVal s3 rU = u :=
    (regVal_execBlock_of_preserves btFinish s2 rU (by decide)).trans hU2
  have hSB3 : regVal s3 rSB = SBw n L :=
    (regVal_execBlock_of_preserves btFinish s2 rSB (by decide)).trans hSB2
  refine ⟨s3, ?_, hMem8, hN3, hL3, hU3, hSB3, ?_⟩
  · have h := Runs.seq hSetup (Runs.seq hLoop hFinish)
    have hc : 1 + (2 * 5 + 1) + (1 + (10 * Nat.clog 2 (16 * L - 1 + 1) + 1) + (2 * 8 + 1)) =
        10 * ceilLog2 (16 * L) + 31 := by
      rw [show 16 * L - 1 + 1 = 16 * L from Nat.sub_add_cancel (by omega)]
      show 1 + (2 * 5 + 1) + (1 + (10 * Nat.clog 2 (16 * L) + 1) + (2 * 8 + 1)) =
        10 * Nat.clog 2 (16 * L) + 31
      ring
    exact hc ▸ h
  · intro x hx hx11
    rw [hs3, hMem8out x hx hx11]
    have h2 : memVal s2 x = memVal s1 x := by
      show (s2.mem (encode (width n L) x)).val = (s1.mem (encode (width n L) x)).val
      rw [hMemLoop]
    have h1 : memVal s1 x = memVal s x := by
      show (s1.mem (encode (width n L) x)).val = (s.mem (encode (width n L) x)).val
      rw [hMemSetup]
    rw [h2, h1]

/-! ## 7. The setup program without prepared high cells -/

/-- The outer setup: the layout base, the source registers, the `bT` cell and
the store phase.  Both high scratch cells `8` and `11` are computed. -/
def setupCode49 : Code :=
  .seq powCode (.seq (block prepCode) (.seq btCode (block (flat specs48))))

/-- The low input layout the setup starts from: registers `n`, `L`, the low
cells `u`, `n`, `rb`, `gb`, the read family, the genome copy, the genome
region and the count table.  Neither high scratch cell is prepared. -/
structure GuardIn20Pre49 {w : ℕ} (st : State w) (L n u : ℕ) (g : DNARead L)
    (rr : Fin n → DNARead L) : Prop where
  hN : regVal st 0 = n
  hL : regVal st 1 = L
  hU : memVal st 1 = u
  hMem0 : memVal st cellN = n
  hMemRb : memVal st cellRb = rbW n L u
  hMemGb : memVal st cellGb = gbW n L u
  hReads : ReadsFlat st (rbW n L u) rr
  hGenome : GenomeFlat st (gbW n L u) g
  hGMem : GMem st (gBaseW n L u) g
  hCnt : CntMem st cbW (fun a => readCount g a)

/-- **The setup writes the whole scratch layout.**  From the low input layout,
`setupCode49` computes `SBw`, the `bndBase` cell and the `bT` cell, writes
fifteen further high cells, and the result satisfies `GuardIn20W0`. -/
theorem setup_runs49 {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hpre : GuardIn20Pre49 st L n u g rr) :
    ∃ t, Runs setupCode49 st t
        (1 + (11 * Nat.log 2 (n * L + L + 2) + 36) +
          (1 + 5 + (1 + (10 * ceilLog2 (16 * L) + 31) +
            (2 * (flat specs48).length + 1)))) ∧
      GuardIn20W0 t L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
        (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr := by
  have hLa := layoutW_facts hF hL2
  have hnL : 17 ≤ n * L := nL_ge hF.hW hL2 hF.hLN
  obtain ⟨s1, hpow, _hPw1, hSB1, hN1, hL1, hmem1⟩ :=
    powCode_runs hF hL2 st hpre.hN hpre.hL
  have hMem1 : memVal s1 1 = u := by
    unfold memVal
    rw [hmem1]
    exact hpre.hU
  obtain ⟨hprep, hs2⟩ := prep_runs s1 hLa hN1 hL1 hSB1 hMem1
  let s2 := execBlock prepCode s1
  have hprep' : Runs (block prepCode) s1 s2 5 := hprep
  have hs2' : Src s2 n L u (SBw n L) := hs2
  -- the `bT` cell
  obtain ⟨s3, hbt, hbtMem, hbtN, hbtL, hbtU, hbtSB, hbtFrame⟩ :=
    btCode_runs hF hL2 s2 hs2'.hN hs2'.hL hs2'.hU hs2'.hSB
  have hs3' : Src s3 n L u (SBw n L) := ⟨hbtN, hbtL, hbtSB, hbtU⟩
  -- the store phase
  obtain ⟨s4, hcells, hs4, hcellMem, hcellsFrame⟩ := scratch_runs48 hF hL2 s3 hs3'
  have hprepMem : s2.mem = s1.mem := mem_execBlock_of_all prepCode s1 (by decide)
  have hframe : ∀ x, x < 2 ^ width n L → x ≠ SBw n L + 11 →
      (∀ j ∈ specs48.map Prod.fst, x ≠ SBw n L + j) → memVal s4 x = memVal st x := by
    intro x hx hne11 hne
    have h1 : memVal s4 x = memVal s3 x := hcellsFrame x hx hne
    have h2 : memVal s3 x = memVal s2 x := hbtFrame x hx hne11
    have h3 : memVal s2 x = memVal s1 x := by unfold memVal; rw [hprepMem]
    have h4 : memVal s1 x = memVal st x := by unfold memVal; rw [hmem1]
    exact h1.trans (h2.trans (h3.trans h4))
  have hnotcell : ∀ x, x < SBw n L → ∀ j ∈ specs48.map Prod.fst, x ≠ SBw n L + j := by
    intro x hx j _ h
    omega
  have hcell : ∀ k ∈ offsets48, memVal s4 (SBw n L + k) = cellValue n L u k := by
    intro k hk
    exact hcellMem k (by simpa [specs48_fst] using hk)
  have hfar : ∀ x, SBw n L + 17 ≤ x → x < 2 ^ width n L →
      memVal s4 x = memVal st x := by
    intro x hx hxW
    exact hframe x hxW (by omega) (fun j hj => by
      have hmem := hOffLe48 hj
      omega)
  have hlow : ∀ x, x < SBw n L → x < 2 ^ width n L → memVal s4 x = memVal st x := by
    intro x hx hxW
    exact hframe x hxW (by omega) (hnotcell x hx)
  refine ⟨s4, ?_, ?_⟩
  · have h1 := Runs.seq hprep' (Runs.seq hbt hcells)
    have h2 := Runs.seq hpow h1
    exact h2
  · have hU4 : memVal s4 1 = u := by
      have h1 : memVal s4 1 = memVal st 1 :=
        hlow 1 (by have := hLa.hSB17; omega) (lt_pow_width (by norm_num))
      exact h1.trans hpre.hU
    have hBT4 : memVal s4 (SBw n L + 11) = bT L u := by
      have h1 : memVal s4 (SBw n L + 11) = memVal s3 (SBw n L + 11) :=
        hcellsFrame _ (SBw_add_lt_width n L 11 (by norm_num))
          (fun j hj h => by have := hOffNe11_48 hj; omega)
      exact h1.trans hbtMem
    refine
      { hN := hs4.hN, hL := hs4.hL, hU := hU4
        hCb := (hcell 0 (by simp [offsets48])).trans (by rfl)
        hGBase := (hcell 1 (by simp [offsets48])).trans (by rfl)
        hQBase := (hcell 2 (by simp [offsets48])).trans (by rfl)
        hNL4 := (hcell 3 (by simp [offsets48])).trans (by rfl)
        hNL8 := (hcell 4 (by simp [offsets48])).trans (by rfl)
        hU2 := (hcell 5 (by simp [offsets48])).trans (by rfl)
        hOne := (hcell 7 (by simp [offsets48])).trans (by rfl)
        hReads := ?_
        hGenome := ?_
        hGMem := ?_
        hCnt := ?_
        hCb4 := hLa.hCb4, hQw := hLa.hQw, hGw := hLa.hGw
        hMem0 := (hlow 0 (by have := hLa.hSB17; omega) (lt_pow_width (by norm_num))).trans hpre.hMem0
        hMemRb := (hlow 3 (by have := hLa.hSB17; omega) (lt_pow_width (by norm_num))).trans hpre.hMemRb
        hMemGb := (hlow 4 (by have := hLa.hSB17; omega) (lt_pow_width (by norm_num))).trans hpre.hMemGb
        hMemL := (hcell 16 (by simp [offsets48])).trans (by rfl)
        hBndBase := (hcell 8 (by simp [offsets48])).trans (by rfl)
        hC0v := (hcell 9 (by simp [offsets48])).trans (by rfl)
        hL59v := (hcell 10 (by simp [offsets48])).trans (by rfl)
        hBTv := hBT4
        hBDenv := (hcell 12 (by simp [offsets48])).trans (by rfl)
        hGBv := (hcell 13 (by simp [offsets48])).trans (by rfl)
        hZero := (hcell 14 (by simp [offsets48])).trans (by rfl)
        hOnev := (hcell 15 (by simp [offsets48])).trans (by rfl)
        hBndDisjR := hLa.hBndDisjR, hDisjG := hLa.hDisjG, hBndW := hLa.hBndW
        hRbW := hLa.hRbW, hGbW := hLa.hGbW, hLow := hLa.hLow, hSB := hLa.hSB
        hCbOut := Or.inl (by have := hLa.hSB; have := hLa.hSB17; unfold cbW; omega)
        hAcc4Out := Or.inl (by have h1 := hLa.hSB; have h2 := hLa.hnL12_SB; omega)
        hAcc8Out := Or.inl (by have h1 := hLa.hSB; have h2 := hLa.hnL12_SB; omega)
        hAccW := hLa.hAccW
        hQOut := Or.inl (by have h1 := hLa.hSB; have h2 := hLa.hq_SB; omega)
        hGBaseOut := Or.inl (by have h1 := hLa.hg_SB; unfold bndBaseW; omega) }
    · -- the read family
      intro i j
      have hi : i.val < n := i.isLt
      have hj : j.val < L := j.isLt
      have hx : rbW n L u + i.val * L + j.val < 2 ^ width n L := by
        have hlt : i.val * L + j.val < n * L := by
          calc i.val * L + j.val < i.val * L + L := by omega
            _ = (i.val + 1) * L := by ring
            _ ≤ n * L := Nat.mul_le_mul_right _ (by omega)
        have := hLa.hRbW
        omega
      have hxG : SBw n L + 17 ≤ rbW n L u + i.val * L + j.val := by
        have := hLa.hrbSB
        omega
      calc s4.mem (encode (width n L) (rbW n L u + i.val * L + j.val))
          = st.mem (encode (width n L) (rbW n L u + i.val * L + j.val)) :=
            mem_eq_of_memVal_eq (hfar _ hxG hx)
        _ = encode (width n L) (rr i j).val := hpre.hReads i j
    · -- the genome copy
      intro j
      have hj : j.val < L := j.isLt
      have hx : gbW n L u + j.val < 2 ^ width n L := by have := hLa.hGbW; omega
      have hxG : SBw n L + 17 ≤ gbW n L u + j.val := by
        have := hLa.hgbSB
        omega
      calc s4.mem (encode (width n L) (gbW n L u + j.val))
          = st.mem (encode (width n L) (gbW n L u + j.val)) :=
            mem_eq_of_memVal_eq (hfar _ hxG hx)
        _ = encode (width n L) (g j).val := hpre.hGenome j
    · -- the genome region
      intro j
      have hj : j.val < L := j.isLt
      have hx : gBaseW n L u + j.val < 2 ^ width n L := by have := hLa.hGw; omega
      have hxS : gBaseW n L u + j.val < SBw n L := by
        have := hLa.hg_SB
        omega
      calc s4.mem (encode (width n L) (gBaseW n L u + j.val))
          = st.mem (encode (width n L) (gBaseW n L u + j.val)) :=
            mem_eq_of_memVal_eq (hlow _ hxS hx)
        _ = encode (width n L) (g j).val := hpre.hGMem j
    · -- the count table
      intro a
      have ha : a.val < 4 := a.isLt
      have hx : cbW + a.val < 2 ^ width n L := by have := hLa.hCb4; omega
      have hxS : cbW + a.val < SBw n L := by
        have h1 := hLa.hnL12_SB
        have h2 : cbW + a.val < n * L + 12 := by
          unfold cbW
          omega
        omega
      calc s4.mem (encode (width n L) (cbW + a.val))
          = st.mem (encode (width n L) (cbW + a.val)) :=
            mem_eq_of_memVal_eq (hlow _ hxS hx)
        _ = encode (width n L) (readCount g a) := hpre.hCnt a


/-! ## 8. The B2 fit on the `L <= 17` branch -/

/-- The extended store phase is `96` instructions long. -/
theorem flat_specs48_length : (flat specs48).length = 96 := by decide

/-- **The whole guard in `O(nL)` on the `L <= 17` branch.**  The `B2` word fit
is the only numerical hypothesis of `e43_global_runsW` that the layout does
not supply; for `L <= 17` it is discharged by `b2_lt_width`, and the setup of
`setup_runs49` is absorbed in the constant.  The bound is
`803843 * (n * L + 1)` (the global `803542` plus the setup's `300` and one). -/
theorem e43_global_runsW_small {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hL17 : L ≤ 17) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hpre : GuardIn20Pre49 st L n u g rr) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  have hnL : 17 ≤ n * L := nL_ge hF.hW hL2 hF.hLN
  have hLn : L ≤ n * L := Nat.le_mul_of_pos_left L hF.hn0
  have hfit : 2 * 56 ^ (L - 1) < 2 ^ width n L := b2_lt_width hF.hW hL17
  obtain ⟨t1, hsetup, hG⟩ := setup_runs49 hF hL2 hpre
  obtain ⟨t2, K2, hglob, hK2, hout⟩ :=
    e43_global_runsW hF hL2 hu3 hu6 hgate hfit hG
  refine ⟨t2, _, Runs.seq hsetup hglob, ?_, hout⟩
  have hlog : Nat.log 2 (n * L + L + 2) ≤ 4 * (n * L + 1) := by
    have h1 : Nat.log 2 (n * L + L + 2) ≤ n * L + L + 2 := Nat.log_le_self _ _
    omega
  have hclog : ceilLog2 (16 * L) ≤ 16 * (n * L + 1) := by
    have h1 : ceilLog2 (16 * L) ≤ 16 * L := Nat.clog_le_of_le_pow (le_two_pow (16 * L))
    omega
  have hK1 : 1 + (11 * Nat.log 2 (n * L + L + 2) + 36) +
      (1 + 5 + (1 + (10 * ceilLog2 (16 * L) + 31) + (2 * (flat specs48).length + 1))) ≤
      300 * (n * L + 1) := by
    rw [flat_specs48_length]
    omega
  omega

end AssemblyP1.Noisy5BLGuardRAM49
