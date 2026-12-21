import AssemblyP1.Noisy5BLGuardRAM45

/-!
# The outer setup of the guard layout (#506 milestone 3, exactly
`epsilon = 1/20`, E43)

Work in progress: the outer setup program that writes the scratch layout of
`GuardIn20W0` from the raw input.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM46

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val bin_add_val bin_mul_val bin_lt_val
  regVal_execBlock_of_preserves mem_execBlock_of_all)
open AssemblyP1.Noisy5BLGuardRAM4 (mov_val)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def)
open AssemblyP1.Noisy5BLGuardCost (GateFacts Pw pw_pow_lt_width)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw)
open AssemblyP1.Noisy5BLGuardRAM30 (Pw_lt_width)

/-! ## 1. Registers -/

abbrev rN : Reg := 0
abbrev rL : Reg := 1
abbrev rOne : Reg := 2
abbrev rC : Reg := 11
abbrev rT : Reg := 12
abbrev rM1 : Reg := 13
abbrev rM : Reg := 14
abbrev rPw : Reg := 15
abbrev rSB : Reg := 16
abbrev rP : Reg := 19
abbrev rC256 : Reg := 20
abbrev rTwo : Reg := 31

/-! ## 2. Computing `SBw n L = Pw n L ^ 2` from `n` and `L` -/

/-- `m := n*L + L + 2`, `m+1`, `p := 1`, flag `1`. -/
def powSetup : List Instr :=
  [.bin .mul rM rN rL,
   .bin .add rM rM rL,
   .imm rTwo 2,
   .bin .add rM rM rTwo,
   .imm rOne 1,
   .bin .add rM1 rM rOne,
   .imm rP 1,
   .imm rC 1]

/-- One iteration: double `p`, test `2p <= m`. -/
def powBody : List Instr := [.bin .add rT rP rP, .bin .lt rC rT rM1]

/-- The doubling loop: `p` becomes the largest power of two at most `m`. -/
def powLoop : Code := .loop rC (.seq (block powBody) (.branch rC (block [.mov rP rT]) .skip))

/-- `Pw = 256 * p`, `SBw = Pw * Pw`. -/
def powFinish : List Instr :=
  [.imm rC256 256, .bin .mul rPw rP rC256, .bin .mul rSB rPw rPw]

/-- The whole `SBw` computation. -/
def powCode : Code := .seq (block powSetup) (.seq powLoop (block powFinish))

theorem powSetup_length : powSetup.length = 8 := rfl

theorem powBody_length : powBody.length = 2 := rfl

theorem powFinish_length : powFinish.length = 3 := rfl

/-! ## 3. One iteration of the doubling loop -/

/-- The two-instruction body: `T := p + p`, flag `:= (T < m+1)`. -/
theorem powBody_runs {w : ℕ} (s : State w) (m p : ℕ)
    (hM1 : regVal s rM1 = m + 1) (hP : regVal s rP = p)
    (h2pW : p + p < 2 ^ w) (h1w : 1 < 2 ^ w) :
    ∃ t, Runs (block powBody) s t 5 ∧ regVal t rT = p + p ∧
      regVal t rC = (if p + p < m + 1 then 1 else 0) ∧
      regVal t rP = p ∧ regVal t rM1 = m + 1 := by
  let s1 := (Instr.bin .add rT rP rP).exec s
  let s2 := (Instr.bin .lt rC rT rM1).exec s1
  have hrun : Runs (block powBody) s s2 5 := by
    have h := block_runs powBody s
    rw [show execBlock powBody s = s2 from rfl, powBody_length] at h
    exact h
  have hT1 : regVal s1 rT = p + p := bin_add_val s rT rP rP p p hP hP h2pW
  have hM1_1 : regVal s1 rM1 = m + 1 :=
    (regVal_execBlock_of_preserves [Instr.bin .add rT rP rP] s rM1 (by decide)).trans hM1
  have hP_1 : regVal s1 rP = p :=
    (regVal_execBlock_of_preserves [Instr.bin .add rT rP rP] s rP (by decide)).trans hP
  have hC2 : regVal s2 rC = (if p + p < m + 1 then 1 else 0) :=
    bin_lt_val s1 rC rT rM1 (p + p) (m + 1) hT1 hM1_1 h1w
  have hT2 : regVal s2 rT = p + p :=
    (regVal_execBlock_of_preserves [Instr.bin .lt rC rT rM1] s1 rT (by decide)).trans hT1
  have hP2 : regVal s2 rP = p :=
    (regVal_execBlock_of_preserves [Instr.bin .lt rC rT rM1] s1 rP (by decide)).trans hP_1
  have hM1_2 : regVal s2 rM1 = m + 1 :=
    (regVal_execBlock_of_preserves [Instr.bin .lt rC rT rM1] s1 rM1 (by decide)).trans hM1_1
  exact ⟨s2, hrun, hT2, hC2, hP2, hM1_2⟩

/-- `a < b + 1` and `a <= b` are the same test. -/
theorem ite_lt_succ (a b : ℕ) :
    (if a < b + 1 then (1 : ℕ) else 0) = (if a ≤ b then 1 else 0) := by
  by_cases h : a ≤ b
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-! ## 4. The doubling loop -/

/-- **The doubling loop.**  From `p = 2^i`, flag `(2^i <= m)`, and
`2^(i+j) <= m < 2^(i+j+1)`, the loop runs `11 j + 10` steps and leaves
`p = 2^(i+j)` and the flag cleared.  (One extra iteration observes that
`2p > m`; it does not change `p`.) -/
theorem powLoop_runs {w : ℕ} (m : ℕ) (hm2W : m + m < 2 ^ w) (h1w : 1 < 2 ^ w) :
    ∀ (s : State w) (i j : ℕ),
      regVal s rP = 2 ^ i →
      regVal s rM1 = m + 1 →
      regVal s rC = (if 2 ^ i ≤ m then 1 else 0) →
      2 ^ (i + j) ≤ m → m < 2 ^ (i + j + 1) →
      ∃ t, Runs powLoop s t (11 * j + 10) ∧ regVal t rP = 2 ^ (i + j) ∧
        regVal t rC = 0 ∧ regVal t rM1 = m + 1 := by
  intro s i j
  induction j generalizing i s with
  | zero =>
      intro hP hM1 hC hlo hhi
      have hPm : 2 ^ i ≤ m := by simpa using hlo
      have hhi' : m < 2 ^ (i + 1) := by simpa using hhi
      have hlt : ¬ 2 ^ (i + 1) ≤ m := by omega
      have hCle : regVal s rC = 1 := by rw [hC, ite_eq_left hPm]
      obtain ⟨t1, hbody, hT, hC1, hP1, hM1'⟩ :=
        powBody_runs s m (2 ^ i) hM1 hP (lt_of_le_of_lt (Nat.add_le_add hPm hPm) hm2W) h1w
      have hC0 : regVal t1 rC = 0 := by
        rw [hC1]
        have h2 : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; ring
        rw [h2, ite_lt_succ]
        exact ite_eq_right hlt
      have hno : Runs (.branch rC (block [.mov rP rT]) .skip) t1 t1 2 :=
        Runs.no hC0 (Runs.skip t1)
      have hne : regVal s rC ≠ 0 := by rw [hCle]; norm_num
      refine ⟨t1, ?_, ?_, hC0, hM1'⟩
      · have hseq : Runs (.seq (block powBody) (.branch rC (block [.mov rP rT]) .skip))
            s t1 (1 + 5 + 2) := Runs.seq hbody hno
        have h : Runs powLoop s t1 (1 + (1 + 5 + 2) + 1) := Runs.more hne hseq (Runs.done hC0)
        have hc : 1 + (1 + 5 + 2) + 1 = 11 * 0 + 10 := by norm_num
        rw [hc] at h
        exact h
      · rw [hP1, Nat.add_zero]
  | succ j ih =>
      intro hP hM1 hC hlo hhi
      have h2i1 : 2 ^ (i + 1) ≤ m := by
        have hle : 2 ^ (i + 1) ≤ 2 ^ (i + (j + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hPm : 2 ^ i ≤ m := by
        have : 2 ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hCle : regVal s rC = 1 := by rw [hC, ite_eq_left hPm]
      obtain ⟨t1, hbody, hT, hC1, hP1, hM1'⟩ :=
        powBody_runs s m (2 ^ i) hM1 hP (lt_of_le_of_lt (Nat.add_le_add hPm hPm) hm2W) h1w
      have hC1' : regVal t1 rC = 1 := by
        rw [hC1]
        have h2 : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; ring
        rw [h2, ite_lt_succ, ite_eq_left h2i1]
      have hne : regVal s rC ≠ 0 := by rw [hCle]; norm_num
      have hne1 : regVal t1 rC ≠ 0 := by rw [hC1']; norm_num
      let t2 := execBlock [.mov rP rT] t1
      have hb : Runs (block [.mov rP rT]) t1 t2 3 := by
        have h := block_runs [.mov rP rT] t1
        rw [show execBlock [.mov rP rT] t1 = t2 from rfl] at h
        simpa using h
      have hP2 : regVal t2 rP = 2 ^ (i + 1) := by
        have h := mov_val t1 rP rT
        have h2 : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; ring
        exact h.trans (hT.trans h2)
      have hC2 : regVal t2 rC = (if 2 ^ (i + 1) ≤ m then 1 else 0) := by
        have h : regVal t2 rC = regVal t1 rC :=
          regVal_execBlock_of_preserves [.mov rP rT] t1 rC (by decide)
        rw [h, hC1', ite_eq_left h2i1]
      have hM1_2 : regVal t2 rM1 = m + 1 :=
        (regVal_execBlock_of_preserves [.mov rP rT] t1 rM1 (by decide)).trans hM1'
      have he : i + (j + 1) = (i + 1) + j := by omega
      obtain ⟨t3, hrest, hP3, hC3, hM1_3⟩ :=
        ih t2 (i + 1) hP2 hM1_2 hC2 (by rwa [he] at hlo) (by rwa [he] at hhi)
      refine ⟨t3, ?_, ?_, hC3, hM1_3⟩
      · have hbranch : Runs (.branch rC (block [.mov rP rT]) .skip) t1 t2 (1 + 3) :=
          Runs.yes hne1 hb
        have hseq : Runs (.seq (block powBody) (.branch rC (block [.mov rP rT]) .skip))
            s t2 (1 + 5 + (1 + 3)) := Runs.seq hbody hbranch
        have h : Runs powLoop s t3 (1 + (1 + 5 + (1 + 3)) + (11 * j + 10)) :=
          Runs.more hne hseq hrest
        have hc : 1 + (1 + 5 + (1 + 3)) + (11 * j + 10) = 11 * (j + 1) + 10 := by ring
        rw [hc] at h
        exact h
      · rw [hP3, he]


/-! ## 5. The setup block -/

theorem powSetup_runs {w : ℕ} (s : State w) (n L : ℕ)
    (hN : regVal s rN = n) (hL : regVal s rL = L)
    (hMW : n * L + L + 3 < 2 ^ w) :
    Runs (block powSetup) s (execBlock powSetup s) 17 ∧
      regVal (execBlock powSetup s) rM = n * L + L + 2 ∧
      regVal (execBlock powSetup s) rM1 = n * L + L + 3 ∧
      regVal (execBlock powSetup s) rP = 1 ∧
      regVal (execBlock powSetup s) rC = 1 ∧
      regVal (execBlock powSetup s) rN = n ∧
      regVal (execBlock powSetup s) rL = L ∧
      (execBlock powSetup s).mem = s.mem := by
  let s1 := (Instr.bin .mul rM rN rL).exec s
  let s2 := (Instr.bin .add rM rM rL).exec s1
  let s3 := (Instr.imm rTwo 2).exec s2
  let s4 := (Instr.bin .add rM rM rTwo).exec s3
  let s5 := (Instr.imm rOne 1).exec s4
  let s6 := (Instr.bin .add rM1 rM rOne).exec s5
  let s7 := (Instr.imm rP 1).exec s6
  let s8 := (Instr.imm rC 1).exec s7
  have hrun : Runs (block powSetup) s s8 17 := by
    have h := block_runs powSetup s
    rw [show execBlock powSetup s = s8 from rfl, powSetup_length] at h
    exact h
  have hM1 : regVal s1 rM = n * L := bin_mul_val s rM rN rL n L hN hL (by omega)
  have hL1 : regVal s1 rL = L :=
    (regVal_execBlock_of_preserves [Instr.bin .mul rM rN rL] s rL (by decide)).trans hL
  have hM2 : regVal s2 rM = n * L + L :=
    bin_add_val s1 rM rM rL (n * L) L hM1 hL1 (by omega)
  have hM3 : regVal s3 rM = n * L + L :=
    (regVal_execBlock_of_preserves [Instr.imm rTwo 2] s2 rM (by decide)).trans hM2
  have hTwo3 : regVal s3 rTwo = 2 := imm_val s2 rTwo 2 (by omega)
  have hM4 : regVal s4 rM = n * L + L + 2 :=
    bin_add_val s3 rM rM rTwo (n * L + L) 2 hM3 hTwo3 (by omega)
  have hM8 : regVal s8 rM = n * L + L + 2 := by
    have h : s8 = execBlock [Instr.imm rOne 1, Instr.bin .add rM1 rM rOne,
        Instr.imm rP 1, Instr.imm rC 1] s4 := rfl
    rw [h]
    exact (regVal_execBlock_of_preserves _ s4 rM (by decide)).trans hM4
  have hOne5 : regVal s5 rOne = 1 := imm_val s4 rOne 1 (by omega)
  have hM5 : regVal s5 rM = n * L + L + 2 :=
    (regVal_execBlock_of_preserves [Instr.imm rOne 1] s4 rM (by decide)).trans hM4
  have hM16 : regVal s6 rM1 = n * L + L + 3 :=
    bin_add_val s5 rM1 rM rOne (n * L + L + 2) 1 hM5 hOne5 (by omega)
  have hM1_8 : regVal s8 rM1 = n * L + L + 3 := by
    have h : s8 = execBlock [Instr.imm rP 1, Instr.imm rC 1] s6 := rfl
    rw [h]
    exact (regVal_execBlock_of_preserves _ s6 rM1 (by decide)).trans hM16
  have hP7 : regVal s7 rP = 1 := imm_val s6 rP 1 (by omega)
  have hP8 : regVal s8 rP = 1 := by
    have h : s8 = execBlock [Instr.imm rC 1] s7 := rfl
    rw [h]
    exact (regVal_execBlock_of_preserves _ s7 rP (by decide)).trans hP7
  have hC8 : regVal s8 rC = 1 := imm_val s7 rC 1 (by omega)
  have hN8 : regVal s8 rN = n := by
    have h : s8 = execBlock powSetup s := rfl
    rw [h]
    exact regVal_execBlock_of_preserves powSetup s rN (by decide) |>.trans hN
  have hL8 : regVal s8 rL = L := by
    have h : s8 = execBlock powSetup s := rfl
    rw [h]
    exact regVal_execBlock_of_preserves powSetup s rL (by decide) |>.trans hL
  exact ⟨hrun, hM8, hM1_8, hP8, hC8, hN8, hL8, mem_execBlock_of_all powSetup s (by decide)⟩

/-! ## 6. The finish block -/

theorem two_pow_log_mul (n L : ℕ) :
    2 ^ Nat.log 2 (n * L + L + 2) * 256 = Pw n L := by
  show _ = 2 ^ AssemblyP1.CleanScoreWidth.W n L
  unfold AssemblyP1.CleanScoreWidth.W AssemblyP1.CleanTableCost.wordBits
  rw [pow_add]
  norm_num

set_option maxRecDepth 4000 in
theorem pw_mul_pw_eq_SBw (n L : ℕ) : Pw n L * Pw n L = SBw n L := by
  rw [show SBw n L = Pw n L ^ 2 from rfl, pow_two]

set_option maxRecDepth 4000 in
theorem pw_mul_pw_lt_width {n L : ℕ} (hW : 1 ≤ CleanScoreWidth.W n L) :
    Pw n L * Pw n L < 2 ^ width n L := by
  have h := pw_pow_lt_width (n := n) (L := L) (a := 2) (by norm_num) hW
  rwa [pow_two] at h

theorem two_pow_log_mul_lt {n L : ℕ} (h : Pw n L < 2 ^ width n L) :
    2 ^ Nat.log 2 (n * L + L + 2) * 256 < 2 ^ width n L := by
  rwa [two_pow_log_mul]

theorem two_pow_log_mul_sq_lt {n L : ℕ} (hW : 1 ≤ CleanScoreWidth.W n L) :
    (2 ^ Nat.log 2 (n * L + L + 2) * 256) *
      (2 ^ Nat.log 2 (n * L + L + 2) * 256) < 2 ^ width n L := by
  rw [two_pow_log_mul]
  exact pw_mul_pw_lt_width hW

theorem powFinish_runs {n L : ℕ} {w : ℕ} (s : State w) (p : ℕ)
    (hP : regVal s rP = p)
    (h256W : 256 < 2 ^ w)
    (hpW : p * 256 < 2 ^ w)
    (hqW : (p * 256) * (p * 256) < 2 ^ w)
    (hpPw : p * 256 = Pw n L) :
    Runs (block powFinish) s (execBlock powFinish s) 7 ∧
      regVal (execBlock powFinish s) rPw = Pw n L ∧
      regVal (execBlock powFinish s) rSB = SBw n L ∧
      regVal (execBlock powFinish s) rP = p := by
  let s1 := (Instr.imm rC256 256).exec s
  let s2 := (Instr.bin .mul rPw rP rC256).exec s1
  let s3 := (Instr.bin .mul rSB rPw rPw).exec s2
  have hrun : Runs (block powFinish) s s3 7 := by
    have h := block_runs powFinish s
    rw [show execBlock powFinish s = s3 from rfl, powFinish_length] at h
    exact h
  have hC256 : regVal s1 rC256 = 256 := imm_val s rC256 256 h256W
  have hP1 : regVal s1 rP = p :=
    (regVal_execBlock_of_preserves [Instr.imm rC256 256] s rP (by decide)).trans hP
  have hPw2 : regVal s2 rPw = p * 256 :=
    bin_mul_val s1 rPw rP rC256 p 256 hP1 hC256 hpW
  have hPw2' : regVal s2 rPw = Pw n L := by rw [hPw2, hpPw]
  have hSB3 : regVal s3 rSB = (p * 256) * (p * 256) :=
    bin_mul_val s2 rSB rPw rPw (p * 256) (p * 256) hPw2 hPw2 hqW
  have hSB3' : regVal s3 rSB = SBw n L := by
    rw [hSB3, hpPw]
    exact pw_mul_pw_eq_SBw n L
  have hP3 : regVal s3 rP = p :=
    (regVal_execBlock_of_preserves [Instr.bin .mul rSB rPw rPw] s2 rP (by decide)).trans
      ((regVal_execBlock_of_preserves [Instr.bin .mul rPw rP rC256] s1 rP (by decide)).trans hP1)
  have hPw3 : regVal s3 rPw = Pw n L :=
    (regVal_execBlock_of_preserves [Instr.bin .mul rSB rPw rPw] s2 rPw (by decide)).trans hPw2'
  exact ⟨hrun, hPw3, hSB3', hP3⟩

/-! ## 7. The whole `SBw` computation -/

/-- `m = n*L + L + 2` is below `Pw^2`. -/
theorem m_le_pw_sq {n L u : ℕ} (hF : GateFacts n L u) : n * L + L + 2 ≤ Pw n L ^ 2 := by
  have hnLP := hF.hnLP
  have hLP := hF.hLP
  have hP3 : 3 ≤ Pw n L := by
    have h35 : (2 : ℕ) ^ 35 ≤ Pw n L := hF.h235
    have : (3 : ℕ) ≤ 2 ^ 35 := by norm_num
    omega
  have h1 : n * L + L + 2 ≤ Pw n L + Pw n L + 2 := by omega
  have h2 : Pw n L + Pw n L + 2 ≤ Pw n L * Pw n L := by
    calc Pw n L + Pw n L + 2 ≤ Pw n L + Pw n L + Pw n L := by omega
      _ = 3 * Pw n L := by ring
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_right _ hP3
  have h3 : Pw n L * Pw n L = Pw n L ^ 2 := by ring
  omega

/-- `Pw^2 + Pw^2 <= Pw^3`. -/
theorem pw_sq_add_sq_le_cube {n L : ℕ} (hP2 : 2 ≤ Pw n L) :
    Pw n L ^ 2 + Pw n L ^ 2 ≤ Pw n L ^ 3 := by
  calc Pw n L ^ 2 + Pw n L ^ 2 = 2 * Pw n L ^ 2 := by ring
    _ ≤ Pw n L * Pw n L ^ 2 := Nat.mul_le_mul_right _ hP2
    _ = Pw n L ^ 3 := by ring

/-- Under the gate facts the working values of the setup fit a word. -/
theorem pow_work_bounds {n L u : ℕ} (hF : GateFacts n L u) :
    n * L + L + 3 < 2 ^ width n L ∧
      (n * L + L + 2) + (n * L + L + 2) < 2 ^ width n L ∧
      256 < 2 ^ width n L ∧ Pw n L * Pw n L < 2 ^ width n L := by
  have hW := hF.hW
  have hP2 : 2 ≤ Pw n L := AssemblyP1.Noisy5BLGuardRAM2.lePw_of_pow hW
  have hm := m_le_pw_sq hF
  have h3W : Pw n L ^ 3 < 2 ^ width n L := pw_pow_lt_width (by norm_num) (by omega)
  have hsq := pw_sq_add_sq_le_cube hP2
  have hP3 : 3 ≤ Pw n L := by
    have h35 : (2 : ℕ) ^ 35 ≤ Pw n L := hF.h235
    have : (3 : ℕ) ≤ 2 ^ 35 := by norm_num
    omega
  have hsq3 : 3 ≤ Pw n L ^ 2 := by
    calc 3 ≤ 3 * 3 := by norm_num
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul hP3 hP3
      _ = Pw n L ^ 2 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : n * L + L + 3 ≤ Pw n L ^ 3 := by omega
    exact lt_of_le_of_lt h h3W
  · have h : (n * L + L + 2) + (n * L + L + 2) ≤ Pw n L ^ 3 := by
      have : (n * L + L + 2) + (n * L + L + 2) ≤ Pw n L ^ 2 + Pw n L ^ 2 := by omega
      omega
    exact lt_of_le_of_lt h h3W
  · have h : (256 : ℕ) < 2 ^ 128 := by norm_num
    have h128 : 128 ≤ width n L := AssemblyP1.Noisy5BLGuardRAM15.width_ge_128 n L
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) h128)
  · exact pw_mul_pw_lt_width (by omega)
/-- An instruction that is not a store. -/
def NoStoreInstr : Instr → Prop
  | .store _ _ => False
  | _ => True

/-- A code with no store instruction. -/
def NoStore : Code → Prop
  | .skip => True
  | .prim i => NoStoreInstr i
  | .seq a b => NoStore a ∧ NoStore b
  | .branch _ a b => NoStore a ∧ NoStore b
  | .loop _ body => NoStore body

/-- A run of a store-free code leaves the memory unchanged. -/
theorem Runs.mem_eq_of_noStore {w : ℕ} {c : Code} {s t : State w} {k : ℕ}
    (h : Runs c s t k) (hn : NoStore c) : t.mem = s.mem := by
  induction h with
  | skip => rfl
  | prim i s =>
      cases i with
      | imm d k => rfl
      | mov d src => rfl
      | bin op d a b => rfl
      | load d a => rfl
      | store a src => exact hn.elim
      | readBit d ok =>
          unfold Instr.exec
          cases s.bits with
          | nil => rfl
          | cons b bs => rfl
  | seq ha hb iha ihb => exact (ihb hn.2).trans (iha hn.1)
  | yes _ ha iha => exact iha hn.1
  | no _ hb ihb => exact ihb hn.2
  | done => rfl
  | more _ hb hl ib il => exact (il hn).trans (ib hn)

/-- A block of store-free instructions is store-free. -/
theorem noStore_block (is : List Instr) (h : ∀ i ∈ is, NoStoreInstr i) : NoStore (block is) := by
  induction is with
  | nil => trivial
  | cons i is ih => exact ⟨h i (by simp), ih (fun j hj => h j (by simp [hj]))⟩

/-- The computation stores nothing. -/
theorem noStore_powCode : NoStore powCode := by
  have h1 : NoStore (block powSetup) := noStore_block _ (by intro i hi; fin_cases hi; all_goals exact True.intro)
  have h2 : NoStore (block powBody) := noStore_block _ (by intro i hi; fin_cases hi; all_goals exact True.intro)
  have h3 : NoStore (block [Instr.mov rP rT]) := noStore_block _ (by intro i hi; fin_cases hi; all_goals exact True.intro)
  have h4 : NoStore (block powFinish) := noStore_block _ (by intro i hi; fin_cases hi; all_goals exact True.intro)
  unfold powCode powLoop NoStore
  exact ⟨h1, ⟨h2, ⟨h3, trivial⟩⟩, h4⟩

set_option maxRecDepth 4000 in
/-- **`SBw` from `n` and `L`.**  Under the gate facts, `powCode` computes
`Pw n L` and `SBw n L = Pw n L ^ 2` in `11 * Nat.log 2 (n*L+L+2) + 36`
steps, preserving registers `n` and `L` and the memory. -/
theorem powCode_runs {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (s : State (width n L))
    (hN : regVal s rN = n) (hL : regVal s rL = L) :
    ∃ t, Runs powCode s t (11 * Nat.log 2 (n * L + L + 2) + 36) ∧
      regVal t rPw = Pw n L ∧ regVal t rSB = SBw n L ∧
      regVal t rN = n ∧ regVal t rL = L ∧ t.mem = s.mem := by
  obtain ⟨hMW, hm2W, h256W, hPwMulW⟩ := pow_work_bounds hF
  have hW := hF.hW
  have hPwW : Pw n L < 2 ^ width n L := Pw_lt_width (by omega)
  have hset := powSetup_runs s n L hN hL hMW
  have hrun1 : Runs (block powSetup) s (execBlock powSetup s) 17 := hset.1
  have hM : regVal (execBlock powSetup s) rM = n * L + L + 2 := hset.2.1
  have hM1 : regVal (execBlock powSetup s) rM1 = n * L + L + 3 := hset.2.2.1
  have hP : regVal (execBlock powSetup s) rP = 1 := hset.2.2.2.1
  have hC : regVal (execBlock powSetup s) rC = 1 := hset.2.2.2.2.1
  have hC0 : regVal (execBlock powSetup s) rC =
      (if 2 ^ 0 ≤ n * L + L + 2 then 1 else 0) := by
    rw [hC, ite_eq_left (by omega)]
  have hlo : 2 ^ (0 + Nat.log 2 (n * L + L + 2)) ≤ n * L + L + 2 := by
    rw [Nat.zero_add]
    exact Nat.pow_log_le_self 2 (by omega)
  have hhi : n * L + L + 2 < 2 ^ (0 + Nat.log 2 (n * L + L + 2) + 1) := by
    rw [Nat.zero_add]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  obtain ⟨t2, hrun2, hP2, hC2, hM12⟩ :=
    powLoop_runs (n * L + L + 2) hm2W (by omega) (execBlock powSetup s) 0
      (Nat.log 2 (n * L + L + 2)) hP hM1 hC0 hlo hhi
  have hP2' : regVal t2 rP = 2 ^ Nat.log 2 (n * L + L + 2) := by
    simpa using hP2
  have hfin := powFinish_runs t2 (2 ^ Nat.log 2 (n * L + L + 2)) hP2' h256W
    (two_pow_log_mul_lt hPwW) (two_pow_log_mul_sq_lt (by omega)) (two_pow_log_mul n L)
  have hrun3 : Runs (block powFinish) t2 (execBlock powFinish t2) 7 := hfin.1
  have hPw3 : regVal (execBlock powFinish t2) rPw = Pw n L := hfin.2.1
  have hSB3 : regVal (execBlock powFinish t2) rSB = SBw n L := hfin.2.2.1
  have hrun : Runs powCode s (execBlock powFinish t2)
      (11 * Nat.log 2 (n * L + L + 2) + 36) := by
    have h12 : Runs (.seq powLoop (block powFinish)) (execBlock powSetup s)
        (execBlock powFinish t2)
        (1 + (11 * Nat.log 2 (n * L + L + 2) + 10) + 7) := Runs.seq hrun2 hrun3
    have h : Runs powCode s (execBlock powFinish t2)
        (1 + 17 + (1 + (11 * Nat.log 2 (n * L + L + 2) + 10) + 7)) := Runs.seq hrun1 h12
    have hc : 1 + 17 + (1 + (11 * Nat.log 2 (n * L + L + 2) + 10) + 7) =
        11 * Nat.log 2 (n * L + L + 2) + 36 := by ring
    rw [hc] at h
    exact h
  have hN3 : regVal (execBlock powFinish t2) rN = n :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun (by decide)).trans hN
  have hL3 : regVal (execBlock powFinish t2) rL = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun (by decide)).trans hL
  have hmem : (execBlock powFinish t2).mem = s.mem :=
    Runs.mem_eq_of_noStore hrun noStore_powCode
  exact ⟨execBlock powFinish t2, hrun, hPw3, hSB3, hN3, hL3, hmem⟩

/-! ## 8. The `B2` word fit is not a general consequence -/

/-- The word fit `2 * 56^(L-1) < 2^width` is **false** in general: at
`n = 2`, `L = 40` the width is `224` bits while `2 * 56^39 > 2^224`.  So the
fit cannot be discharged from `2 <= L` alone; `b2_lt_width` proves it for
`L <= 17`, and that is the only proved branch. -/
theorem b2_fit_fails : ¬ (2 * 56 ^ (40 - 1) < 2 ^ width 2 40) := by
  decide

set_option maxRecDepth 4000 in
set_option exponentiation.threshold 4096 in
/-- Even with the gate facts the fit can fail: at `n = 10^7 * 200 * 14`,
`L = 200`, `u = 3` the gate facts hold (`n` is exactly the gate's minimum
`10^7 * L * (u + ceilLog2 L + 3)`), the width is `800` bits, and
`2 * 56^199 > 2^800`.  Hence the `L <= 17` branch is not just the currently
proved one: no discharge uniform in `L` can exist. -/
theorem b2_fit_fails_gated :
    ∃ n L u, GateFacts n L u ∧ ¬ (2 * 56 ^ (L - 1) < 2 ^ width n L) := by
  refine ⟨10 ^ 7 * 200 * 14, 200, 3, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  · decide

end AssemblyP1.Noisy5BLGuardRAM46
