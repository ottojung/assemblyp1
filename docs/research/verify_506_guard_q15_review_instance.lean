import AssemblyP1.Noisy5BLGuardRAM5

/-!
# Kernel-checked instance for the q15 review (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Companion to `docs/research/lean-506-guard-q15-review-506.md`. It builds a
concrete state and inhabits the hypotheses of `qPre_runs` and of two per-group
body segments (`qSeg1a_runs` and `qSeg2a_runs`), so those hypotheses are not
vacuous. The `Runs` derivations are obtained by applying the kernel-checked
theorems of `AssemblyP1/Noisy5BLGuardRAM5.lean` at concrete inputs.

* `qPre_runs`: `hn : 1 ≤ n`, `hLr : regVal s rL = L`, `hU : regVal s rU = u`,
  `hBase : regVal s rBase = base`, plus `QFits n L u` (from `qFits_of_gate`).
  At `(n, L, u) = (140000000, 2, 3)` the gate holds
  (`10^7 * 2 * (3 + ceilLog2 2 + 3) = 140000000 ≤ 140000000`), so `QFits` is
  inhabited and `qPre_runs` yields `Runs qPreCode s t 45` with `QPreInv`
  (`G = 43`, `half = 22`, `T = 980`, `rPtr = base`, `rRem = 43`, `rCount = 0`).
* `qSeg1a_runs`: table load at `p = 1000`, all five table words `0` (empty
  memory), `rPtr = 1000`, `rOne = 1`. Yields `Runs qSeg1a ... 21` with
  `rCard = rS0 = ... = rS3 = 0` and `rPtr = 1005`.
* `qSeg2a_runs`: sum of squares on the concrete state whose four letter sums
  are `1, 2, 3, 4` (nonzero, so the arithmetic is exercised): yields
  `Runs qSeg2a ... 15` with `rX = 1^2 + 2^2 + 3^2 + 4^2 = 30`.

This file is not imported by the library; check it with
`lake env lean <this file>`.
-/

set_option autoImplicit false

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM5
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.CleanScoreWidth

namespace Q15Instance

/-- The register file: the three inputs, the table base, the pointer, the
constant one, the four letter sums, and zero elsewhere. -/
def regs (n L u base ptr s0 s1 s2 s3 : ℕ) : Reg → ℕ :=
  fun q =>
    if q = rN then n
    else if q = rL then L
    else if q = rU then u
    else if q = rBase then base
    else if q = rPtr then ptr
    else if q = rOne then 1
    else if q = rS0 then s0
    else if q = rS1 then s1
    else if q = rS2 then s2
    else if q = rS3 then s3
    else 0

/-- A state whose registers are `regs`, with empty memory and bit tape. -/
def instState (w n L u base ptr s0 s1 s2 s3 : ℕ) : State w :=
  { regs := fun q => encode w (regs n L u base ptr s0 s1 s2 s3 q),
    mem := fun _ => encode w 0,
    bits := [] }

/-! ## 1. The word width leaves room for the inputs -/

theorem n_lt_width (n L : ℕ) (hL : 1 ≤ L) : n < 2 ^ width n L := by
  have h := AssemblyP1.CleanScoreWidth.nL_le_word n L
  have hW : AssemblyP1.CleanScoreWidth.W n L ≤ width n L := by
    unfold AssemblyP1.CleanRAMArithmetic.width
    omega
  have h2 : 2 ^ AssemblyP1.CleanScoreWidth.W n L ≤ 2 ^ width n L :=
    Nat.pow_le_pow_right (by norm_num) hW
  have hnle : n ≤ n * L + L + 2 := by
    have : n ≤ n * L := Nat.le_mul_of_pos_right n (by omega)
    omega
  omega

/-! ## 2. Register values of the concrete state -/

theorem regVal_N {w n L u base ptr s0 s1 s2 s3 : ℕ} (h : n < 2 ^ w) :
    regVal (instState w n L u base ptr s0 s1 s2 s3) rN = n := by
  show (encode w (regs n L u base ptr s0 s1 s2 s3 rN)).val = n
  rw [show regs n L u base ptr s0 s1 s2 s3 rN = n from by simp [regs]]
  exact encode_exact w n h

theorem regVal_L {w n L u base ptr s0 s1 s2 s3 : ℕ} (h : L < 2 ^ w) :
    regVal (instState w n L u base ptr s0 s1 s2 s3) rL = L := by
  show (encode w (regs n L u base ptr s0 s1 s2 s3 rL)).val = L
  rw [show regs n L u base ptr s0 s1 s2 s3 rL = L from by
    simp only [regs, rN, rL]
    norm_num]
  exact encode_exact w L h

theorem regVal_U {w n L u base ptr s0 s1 s2 s3 : ℕ} (h : u < 2 ^ w) :
    regVal (instState w n L u base ptr s0 s1 s2 s3) rU = u := by
  show (encode w (regs n L u base ptr s0 s1 s2 s3 rU)).val = u
  rw [show regs n L u base ptr s0 s1 s2 s3 rU = u from by
    simp only [regs, rN, rL, rU]
    norm_num]
  exact encode_exact w u h

theorem regVal_Base {w n L u base ptr s0 s1 s2 s3 : ℕ} (h : base < 2 ^ w) :
    regVal (instState w n L u base ptr s0 s1 s2 s3) rBase = base := by
  show (encode w (regs n L u base ptr s0 s1 s2 s3 rBase)).val = base
  rw [show regs n L u base ptr s0 s1 s2 s3 rBase = base from by
    simp only [regs, rN, rL, rU, rBase]
    norm_num]
  exact encode_exact w base h

theorem regVal_Ptr {w n L u base ptr s0 s1 s2 s3 : ℕ} (h : ptr < 2 ^ w) :
    regVal (instState w n L u base ptr s0 s1 s2 s3) rPtr = ptr := by
  show (encode w (regs n L u base ptr s0 s1 s2 s3 rPtr)).val = ptr
  rw [show regs n L u base ptr s0 s1 s2 s3 rPtr = ptr from by
    simp only [regs, rN, rL, rU, rBase, rPtr]
    norm_num]
  exact encode_exact w ptr h

theorem regVal_One {w n L u base ptr s0 s1 s2 s3 : ℕ} (h : (1 : ℕ) < 2 ^ w) :
    regVal (instState w n L u base ptr s0 s1 s2 s3) rOne = 1 := by
  show (encode w (regs n L u base ptr s0 s1 s2 s3 rOne)).val = 1
  rw [show regs n L u base ptr s0 s1 s2 s3 rOne = 1 from by
    simp only [regs, rN, rL, rU, rBase, rPtr, rOne]
    norm_num]
  exact encode_exact w 1 h

theorem regVal_S0 {w n L u base ptr s0 s1 s2 s3 : ℕ} (h : s0 < 2 ^ w) :
    regVal (instState w n L u base ptr s0 s1 s2 s3) rS0 = s0 := by
  show (encode w (regs n L u base ptr s0 s1 s2 s3 rS0)).val = s0
  rw [show regs n L u base ptr s0 s1 s2 s3 rS0 = s0 from by
    simp only [regs, rN, rL, rU, rBase, rPtr, rOne, rS0]
    norm_num]
  exact encode_exact w s0 h

theorem regVal_S1 {w n L u base ptr s0 s1 s2 s3 : ℕ} (h : s1 < 2 ^ w) :
    regVal (instState w n L u base ptr s0 s1 s2 s3) rS1 = s1 := by
  show (encode w (regs n L u base ptr s0 s1 s2 s3 rS1)).val = s1
  rw [show regs n L u base ptr s0 s1 s2 s3 rS1 = s1 from by
    simp only [regs, rN, rL, rU, rBase, rPtr, rOne, rS0, rS1]
    norm_num]
  exact encode_exact w s1 h

theorem regVal_S2 {w n L u base ptr s0 s1 s2 s3 : ℕ} (h : s2 < 2 ^ w) :
    regVal (instState w n L u base ptr s0 s1 s2 s3) rS2 = s2 := by
  show (encode w (regs n L u base ptr s0 s1 s2 s3 rS2)).val = s2
  rw [show regs n L u base ptr s0 s1 s2 s3 rS2 = s2 from by
    simp only [regs, rN, rL, rU, rBase, rPtr, rOne, rS0, rS1, rS2]
    norm_num]
  exact encode_exact w s2 h

theorem regVal_S3 {w n L u base ptr s0 s1 s2 s3 : ℕ} (h : s3 < 2 ^ w) :
    regVal (instState w n L u base ptr s0 s1 s2 s3) rS3 = s3 := by
  show (encode w (regs n L u base ptr s0 s1 s2 s3 rS3)).val = s3
  rw [show regs n L u base ptr s0 s1 s2 s3 rS3 = s3 from by
    simp only [regs, rN, rL, rU, rBase, rPtr, rOne, rS0, rS1, rS2, rS3]
    norm_num]
  exact encode_exact w s3 h

/-! ## 3. The `QFits` hypothesis from the gate -/

theorem qFits_instance : QFits 140000000 2 3 := by
  have hgate : gate 2 3 140000000 = true := by
    decide
  have hL : 2 ≤ 2 := by norm_num
  have hU : 3 ≤ 3 := by norm_num
  exact qFits_of_gate hgate hL hU

/-! ## 4. The `qPre_runs` instance -/

theorem qPre_instance :
    ∃ (t : State (width 140000000 2)),
      Runs qPreCode (instState (width 140000000 2) 140000000 2 3 1000 0 0 0 0 0) t 45 ∧
        QPreInv t 140000000 2 3 1000 := by
  have hw : 140000000 < 2 ^ width 140000000 2 := n_lt_width 140000000 2 (by norm_num)
  have hN : regVal (instState (width 140000000 2) 140000000 2 3 1000 0 0 0 0 0) rN = 140000000 :=
    regVal_N hw
  have hLr : regVal (instState (width 140000000 2) 140000000 2 3 1000 0 0 0 0 0) rL = 2 :=
    regVal_L (by omega)
  have hU : regVal (instState (width 140000000 2) 140000000 2 3 1000 0 0 0 0 0) rU = 3 :=
    regVal_U (by omega)
  have hBase : regVal (instState (width 140000000 2) 140000000 2 3 1000 0 0 0 0 0) rBase = 1000 :=
    regVal_Base (lt_of_le_of_lt (by norm_num : (1000 : ℕ) ≤ 140000000) hw)
  have hf : QFits 140000000 2 3 := qFits_instance
  obtain ⟨t, hrun, hinv⟩ :=
    qPre_runs (instState (width 140000000 2) 140000000 2 3 1000 0 0 0 0 0) hf hN hLr hU hBase
  exact ⟨t, hrun, hinv⟩

/-! ## 5. The `qSeg1a_runs` instance -/

theorem qSeg1a_instance :
    ∃ (t : State (width 140000000 2)),
      Runs (block qSeg1a)
        (instState (width 140000000 2) 140000000 2 3 1000 1000 0 0 0 0) t 21 ∧
        regVal t rCard = 0 ∧ regVal t rS0 = 0 ∧ regVal t rS1 = 0 ∧
        regVal t rS2 = 0 ∧ regVal t rS3 = 0 ∧ regVal t rPtr = 1005 := by
  have hw : 140000000 < 2 ^ width 140000000 2 := n_lt_width 140000000 2 (by norm_num)
  have hOne : regVal (instState (width 140000000 2) 140000000 2 3 1000 1000 0 0 0 0) rOne = 1 :=
    regVal_One (by omega)
  have hPtr : regVal (instState (width 140000000 2) 140000000 2 3 1000 1000 0 0 0 0) rPtr = 1000 :=
    regVal_Ptr (by omega)
  have hp : 1000 + 5 < 2 ^ width 140000000 2 :=
    lt_of_le_of_lt (by norm_num : (1005 : ℕ) ≤ 140000000) hw
  -- Empty memory returns 0 at every address, so all five table words are 0.
  have hM0 : (instState (width 140000000 2) 140000000 2 3 1000 1000 0 0 0 0).mem
      (encode (width 140000000 2) 1000) = encode (width 140000000 2) 0 := rfl
  have hM1 : (instState (width 140000000 2) 140000000 2 3 1000 1000 0 0 0 0).mem
      (encode (width 140000000 2) (1000 + 1)) = encode (width 140000000 2) 0 := rfl
  have hM2 : (instState (width 140000000 2) 140000000 2 3 1000 1000 0 0 0 0).mem
      (encode (width 140000000 2) (1000 + 2)) = encode (width 140000000 2) 0 := rfl
  have hM3 : (instState (width 140000000 2) 140000000 2 3 1000 1000 0 0 0 0).mem
      (encode (width 140000000 2) (1000 + 3)) = encode (width 140000000 2) 0 := rfl
  have hM4 : (instState (width 140000000 2) 140000000 2 3 1000 1000 0 0 0 0).mem
      (encode (width 140000000 2) (1000 + 4)) = encode (width 140000000 2) 0 := rfl
  have hc : (0 : ℕ) < 2 ^ width 140000000 2 := Nat.two_pow_pos _
  have h0 : (0 : ℕ) < 2 ^ width 140000000 2 := Nat.two_pow_pos _
  have h1 : (0 : ℕ) < 2 ^ width 140000000 2 := Nat.two_pow_pos _
  have h2 : (0 : ℕ) < 2 ^ width 140000000 2 := Nat.two_pow_pos _
  have h3 : (0 : ℕ) < 2 ^ width 140000000 2 := Nat.two_pow_pos _
  obtain ⟨t, hrun, hCard, hS0, hS1, hS2, hS3, hPtr, _⟩ :=
    qSeg1a_runs (instState (width 140000000 2) 140000000 2 3 1000 1000 0 0 0 0)
      1000 0 0 0 0 0 hPtr hOne hM0 hM1 hM2 hM3 hM4 hp hc h0 h1 h2 h3
  exact ⟨t, hrun, hCard, hS0, hS1, hS2, hS3, hPtr⟩

/-! ## 6. The `qSeg2a_runs` instance (nonzero letter sums) -/

theorem qSeg2a_instance :
    ∃ (t : State (width 140000000 2)),
      Runs (block qSeg2a)
        (instState (width 140000000 2) 140000000 2 3 1000 1000 1 2 3 4) t 15 ∧
        regVal t rX = 30 := by
  have hw : 140000000 < 2 ^ width 140000000 2 := n_lt_width 140000000 2 (by norm_num)
  have hf : QFits 140000000 2 3 := qFits_instance
  have hS0 : regVal (instState (width 140000000 2) 140000000 2 3 1000 1000 1 2 3 4) rS0 = 1 :=
    regVal_S0 (by omega)
  have hS1 : regVal (instState (width 140000000 2) 140000000 2 3 1000 1000 1 2 3 4) rS1 = 2 :=
    regVal_S1 (by omega)
  have hS2 : regVal (instState (width 140000000 2) 140000000 2 3 1000 1000 1 2 3 4) rS2 = 3 :=
    regVal_S2 (by omega)
  have hS3 : regVal (instState (width 140000000 2) 140000000 2 3 1000 1000 1 2 3 4) rS3 = 4 :=
    regVal_S3 (by omega)
  have hbig : (4 : ℕ) ≤ Pw 140000000 2 :=
    le_trans (by norm_num : (4 : ℕ) ≤ 2 ^ 35) (Nat.pow_le_pow_right (by norm_num) hf.hW)
  have b0 : (1 : ℕ) ≤ Pw 140000000 2 := le_trans (by norm_num) hbig
  have b1 : (2 : ℕ) ≤ Pw 140000000 2 := le_trans (by norm_num) hbig
  have b2 : (3 : ℕ) ≤ Pw 140000000 2 := le_trans (by norm_num) hbig
  have b3 : (4 : ℕ) ≤ Pw 140000000 2 := hbig
  obtain ⟨t, hrun, hX, _⟩ :=
    qSeg2a_runs (instState (width 140000000 2) 140000000 2 3 1000 1000 1 2 3 4) hf 1 2 3 4
      hS0 hS1 hS2 hS3 b0 b1 b2 b3
  exact ⟨t, hrun, by simpa using hX⟩

end Q15Instance

open Q15Instance in
#print axioms Q15Instance.qPre_instance

open Q15Instance in
#print axioms Q15Instance.qSeg1a_instance

open Q15Instance in
#print axioms Q15Instance.qSeg2a_instance
