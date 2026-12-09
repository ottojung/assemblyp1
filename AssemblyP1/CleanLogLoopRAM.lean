import AssemblyP1.CleanRAMMachine
import AssemblyP1.CleanLogLoop
import AssemblyP1.CleanTableCost

/-!
Operational refinement for the clean log series loop.

This file gives one fixed `CleanRAMMachine.Code` program that implements
the actual `CleanLogLoop.seriesPair` loop, including the `q / D`
normalization and the `2 * k + 1` denominator.  The proof uses finite word
registers, explicit arithmetic instructions, a loop invariant, and an
`O(M)` operational `Runs` derivation.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace AssemblyP1.CleanLogLoopRAM

open CleanRAMMachine
open CleanRAMArithmetic
open CleanLogLoop
open CleanTableCost

abbrev Reg := Fin 32

def rT : Reg := 0
def rS : Reg := 1
def rQ : Reg := 2
def rD : Reg := 3
def rRem : Reg := 4
def rDen : Reg := 5
def rTmp : Reg := 6
def rOne : Reg := 7
def rTwo : Reg := 8

/-- Fixed fused seriesPair body.  Registers:
`rT` term, `rS` sum, `rQ` ratio q, `rD` scale D,
`rRem` remaining iterations, `rDen` denominator `2*k+1`,
`rTmp` scratch, `rOne=1`, `rTwo=2`. -/
def seriesPairBody : Code :=
  block
    [ .bin .add rTmp rT rT,      -- tmp = 2*t
      .bin .div rTmp rTmp rDen,  -- tmp = 2*t / den
      .bin .add rS rS rTmp,      -- s = s + tmp
      .bin .mul rTmp rT rQ,      -- tmp = t*q
      .bin .div rT rTmp rD,      -- t = t*q / D
      .bin .sub rRem rRem rOne,  -- rem = rem - 1
      .bin .add rDen rDen rTwo ] -- den = den + 2

def seriesPairLoop : Code := .loop rRem seriesPairBody

def regVal {w : ℕ} (s : State w) (r : Reg) : ℕ := (s.get r).val

@[simp] theorem regVal_put_same {w : ℕ} (s : State w) (r : Reg) (v : Word w) :
    regVal (s.put r v) r = v.val := by simp [regVal]

theorem regVal_put_other {w : ℕ} (s : State w) (r q : Reg) (v : Word w)
    (h : q ≠ r) : regVal (s.put r v) q = regVal s q := by
  simp [regVal, get_put_other, h]

-- Register distinctness facts used by simp.
theorem ne_TS : rT ≠ rS := by decide
theorem ne_TQ : rT ≠ rQ := by decide
theorem ne_TD : rT ≠ rD := by decide
theorem ne_TRem : rT ≠ rRem := by decide
theorem ne_TDen : rT ≠ rDen := by decide
theorem ne_TTmp : rT ≠ rTmp := by decide
theorem ne_TOne : rT ≠ rOne := by decide
theorem ne_TTwo : rT ≠ rTwo := by decide
theorem ne_ST : rS ≠ rT := by decide
theorem ne_SQ : rS ≠ rQ := by decide
theorem ne_SD : rS ≠ rD := by decide
theorem ne_SRem : rS ≠ rRem := by decide
theorem ne_SDen : rS ≠ rDen := by decide
theorem ne_STmp : rS ≠ rTmp := by decide
theorem ne_SOne : rS ≠ rOne := by decide
theorem ne_STwo : rS ≠ rTwo := by decide
theorem ne_QT : rQ ≠ rT := by decide
theorem ne_QS : rQ ≠ rS := by decide
theorem ne_QD : rQ ≠ rD := by decide
theorem ne_QRem : rQ ≠ rRem := by decide
theorem ne_QDen : rQ ≠ rDen := by decide
theorem ne_QTmp : rQ ≠ rTmp := by decide
theorem ne_QOne : rQ ≠ rOne := by decide
theorem ne_QTwo : rQ ≠ rTwo := by decide
theorem ne_DT : rD ≠ rT := by decide
theorem ne_DS : rD ≠ rS := by decide
theorem ne_DQ : rD ≠ rQ := by decide
theorem ne_DRem : rD ≠ rRem := by decide
theorem ne_DDen : rD ≠ rDen := by decide
theorem ne_DTmp : rD ≠ rTmp := by decide
theorem ne_DOne : rD ≠ rOne := by decide
theorem ne_DTwo : rD ≠ rTwo := by decide
theorem ne_RemT : rRem ≠ rT := by decide
theorem ne_RemS : rRem ≠ rS := by decide
theorem ne_RemQ : rRem ≠ rQ := by decide
theorem ne_RemD : rRem ≠ rD := by decide
theorem ne_RemDen : rRem ≠ rDen := by decide
theorem ne_RemTmp : rRem ≠ rTmp := by decide
theorem ne_RemOne : rRem ≠ rOne := by decide
theorem ne_RemTwo : rRem ≠ rTwo := by decide
theorem ne_DenT : rDen ≠ rT := by decide
theorem ne_DenS : rDen ≠ rS := by decide
theorem ne_DenQ : rDen ≠ rQ := by decide
theorem ne_DenD : rDen ≠ rD := by decide
theorem ne_DenRem : rDen ≠ rRem := by decide
theorem ne_DenTmp : rDen ≠ rTmp := by decide
theorem ne_DenOne : rDen ≠ rOne := by decide
theorem ne_DenTwo : rDen ≠ rTwo := by decide
theorem ne_TmpT : rTmp ≠ rT := by decide
theorem ne_TmpS : rTmp ≠ rS := by decide
theorem ne_TmpQ : rTmp ≠ rQ := by decide
theorem ne_TmpD : rTmp ≠ rD := by decide
theorem ne_TmpRem : rTmp ≠ rRem := by decide
theorem ne_TmpDen : rTmp ≠ rDen := by decide
theorem ne_TmpOne : rTmp ≠ rOne := by decide
theorem ne_TmpTwo : rTmp ≠ rTwo := by decide
theorem ne_OneT : rOne ≠ rT := by decide
theorem ne_OneS : rOne ≠ rS := by decide
theorem ne_OneQ : rOne ≠ rQ := by decide
theorem ne_OneD : rOne ≠ rD := by decide
theorem ne_OneRem : rOne ≠ rRem := by decide
theorem ne_OneDen : rOne ≠ rDen := by decide
theorem ne_OneTmp : rOne ≠ rTmp := by decide
theorem ne_OneTwo : rOne ≠ rTwo := by decide
theorem ne_TwoT : rTwo ≠ rT := by decide
theorem ne_TwoS : rTwo ≠ rS := by decide
theorem ne_TwoQ : rTwo ≠ rQ := by decide
theorem ne_TwoD : rTwo ≠ rD := by decide
theorem ne_TwoRem : rTwo ≠ rRem := by decide
theorem ne_TwoDen : rTwo ≠ rDen := by decide
theorem ne_TwoTmp : rTwo ≠ rTmp := by decide
theorem ne_TwoOne : rTwo ≠ rOne := by decide

def Inv {w : ℕ} (D z q M : ℕ) (s : State w) (k : ℕ) : Prop :=
  regVal s rT = (seriesPair D z q k).1 ∧
  regVal s rS = (seriesPair D z q k).2 ∧
  regVal s rQ = q ∧
  regVal s rD = D ∧
  regVal s rRem = M - k ∧
  regVal s rDen = 2 * k + 1 ∧
  regVal s rOne = 1 ∧
  regVal s rTwo = 2

/-- Arithmetic fit for one seriesPair step on width-`w` words. -/
structure Fits (w D z q M k : ℕ) : Prop where
  hT2 : (seriesPair D z q k).1 + (seriesPair D z q k).1 < 2^w
  hAdd : (seriesPair D z q k).2 + 2 * (seriesPair D z q k).1 / (2 * k + 1) < 2^w
  hMul : (seriesPair D z q k).1 * q < 2^w
  hRem : 1 ≤ M - k
  hDen : 2 * k + 1 + 2 < 2^w

theorem body_runs {w : ℕ} (s : State w) :
    Runs seriesPairBody s
      (execBlock
        [ .bin .add rTmp rT rT,
          .bin .div rTmp rTmp rDen,
          .bin .add rS rS rTmp,
          .bin .mul rTmp rT rQ,
          .bin .div rT rTmp rD,
          .bin .sub rRem rRem rOne,
          .bin .add rDen rDen rTwo ] s) 15 := by
  simpa [seriesPairBody] using (block_runs
      [ .bin .add rTmp rT rT,
        .bin .div rTmp rTmp rDen,
        .bin .add rS rS rTmp,
        .bin .mul rTmp rT rQ,
        .bin .div rT rTmp rD,
        .bin .sub rRem rRem rOne,
        .bin .add rDen rDen rTwo ] s)

def bodyState {w : ℕ} (s : State w) : State w :=
  execBlock
    [ .bin .add rTmp rT rT,
      .bin .div rTmp rTmp rDen,
      .bin .add rS rS rTmp,
      .bin .mul rTmp rT rQ,
      .bin .div rT rTmp rD,
      .bin .sub rRem rRem rOne,
      .bin .add rDen rDen rTwo ] s

/-- The body preserves the loop invariant for one actual `seriesPair` step. -/
theorem body_preserves {w D z q M k : ℕ} {s : State w}
    (hInv : Inv D z q M s k) (hFit : Fits w D z q M k) (_hk : k < M) :
    Inv D z q M (bodyState s) (k + 1) := by
  rcases hInv with ⟨hT, hS, hQ, hD, hRem, hDen, hOne, hTwo⟩
  -- Name intermediate states.
  let s1 := (Instr.bin .add rTmp rT rT).exec s
  let s2 := (Instr.bin .div rTmp rTmp rDen).exec s1
  let s3 := (Instr.bin .add rS rS rTmp).exec s2
  let s4 := (Instr.bin .mul rTmp rT rQ).exec s3
  let s5 := (Instr.bin .div rT rTmp rD).exec s4
  let s6 := (Instr.bin .sub rRem rRem rOne).exec s5
  let s7 := (Instr.bin .add rDen rDen rTwo).exec s6
  have hbs : bodyState s = s7 := by
    simp [bodyState, execBlock, s1, s2, s3, s4, s5, s6, s7]
  -- s1: tmp := T + T
  have s1T : regVal s1 rT = (seriesPair D z q k).1 := by
    simpa [s1, Instr.exec, regVal, get_put_other _ _ _ _ ne_TTmp] using hT
  have s1S : regVal s1 rS = (seriesPair D z q k).2 := by
    simpa [s1, Instr.exec, regVal, get_put_other _ _ _ _ ne_STmp] using hS
  have s1Q : regVal s1 rQ = q := by
    simpa [s1, Instr.exec, regVal, get_put_other _ _ _ _ ne_QTmp] using hQ
  have s1D : regVal s1 rD = D := by
    simpa [s1, Instr.exec, regVal, get_put_other _ _ _ _ ne_DTmp] using hD
  have s1Rem : regVal s1 rRem = M - k := by
    simpa [s1, Instr.exec, regVal, get_put_other _ _ _ _ ne_RemTmp] using hRem
  have s1Den : regVal s1 rDen = 2 * k + 1 := by
    simpa [s1, Instr.exec, regVal, get_put_other _ _ _ _ ne_DenTmp] using hDen
  have s1One : regVal s1 rOne = 1 := by
    simpa [s1, Instr.exec, regVal, get_put_other _ _ _ _ ne_OneTmp] using hOne
  have s1Two : regVal s1 rTwo = 2 := by
    simpa [s1, Instr.exec, regVal, get_put_other _ _ _ _ ne_TwoTmp] using hTwo
  have s1Tmp : regVal s1 rTmp = (seriesPair D z q k).1 + (seriesPair D z q k).1 := by
    have hget : (s1.get rTmp).val = (Bin.eval .add (s.get rT) (s.get rT)).val := by
      simp [s1, Instr.exec]
    rw [regVal, hget]
    change (CleanRAMArithmetic.add (s.get rT) (s.get rT)).val = _
    rw [add_exact]
    · simp [regVal] at hT; simp [hT]
    · simp [regVal] at hT; simp [hT]; exact hFit.hT2
  -- s2
  have s2T : regVal s2 rT = (seriesPair D z q k).1 := by
    simpa [s2, Instr.exec, regVal, get_put_other _ _ _ _ ne_TTmp] using s1T
  have s2S : regVal s2 rS = (seriesPair D z q k).2 := by
    simpa [s2, Instr.exec, regVal, get_put_other _ _ _ _ ne_STmp] using s1S
  have s2Q : regVal s2 rQ = q := by
    simpa [s2, Instr.exec, regVal, get_put_other _ _ _ _ ne_QTmp] using s1Q
  have s2D : regVal s2 rD = D := by
    simpa [s2, Instr.exec, regVal, get_put_other _ _ _ _ ne_DTmp] using s1D
  have s2Rem : regVal s2 rRem = M - k := by
    simpa [s2, Instr.exec, regVal, get_put_other _ _ _ _ ne_RemTmp] using s1Rem
  have s2Den : regVal s2 rDen = 2 * k + 1 := by
    simpa [s2, Instr.exec, regVal, get_put_other _ _ _ _ ne_DenTmp] using s1Den
  have s2One : regVal s2 rOne = 1 := by
    simpa [s2, Instr.exec, regVal, get_put_other _ _ _ _ ne_OneTmp] using s1One
  have s2Two : regVal s2 rTwo = 2 := by
    simpa [s2, Instr.exec, regVal, get_put_other _ _ _ _ ne_TwoTmp] using s1Two
  have s2Tmp : regVal s2 rTmp = (2 * (seriesPair D z q k).1) / (2 * k + 1) := by
    have hget : (s2.get rTmp).val = (Bin.eval .div (s1.get rTmp) (s1.get rDen)).val := by
      simp [s2, Instr.exec]
    rw [regVal, hget]
    change (CleanRAMArithmetic.div (s1.get rTmp) (s1.get rDen)).val = _
    rw [div_exact]
    simp [regVal] at s1Tmp s1Den
    rw [s1Tmp, s1Den]
    ring_nf
  -- s3
  have s3T : regVal s3 rT = (seriesPair D z q k).1 := by
    simpa [s3, Instr.exec, regVal, get_put_other _ _ _ _ ne_TS] using s2T
  have s3Q : regVal s3 rQ = q := by
    simpa [s3, Instr.exec, regVal, get_put_other _ _ _ _ ne_QS] using s2Q
  have s3D : regVal s3 rD = D := by
    simpa [s3, Instr.exec, regVal, get_put_other _ _ _ _ ne_DS] using s2D
  have s3Rem : regVal s3 rRem = M - k := by
    simpa [s3, Instr.exec, regVal, get_put_other _ _ _ _ ne_RemS] using s2Rem
  have s3Den : regVal s3 rDen = 2 * k + 1 := by
    simpa [s3, Instr.exec, regVal, get_put_other _ _ _ _ ne_DenS] using s2Den
  have s3One : regVal s3 rOne = 1 := by
    simpa [s3, Instr.exec, regVal, get_put_other _ _ _ _ ne_OneS] using s2One
  have s3Two : regVal s3 rTwo = 2 := by
    simpa [s3, Instr.exec, regVal, get_put_other _ _ _ _ ne_TwoS] using s2Two
  have s3S : regVal s3 rS = (seriesPair D z q k).2 + 2 * (seriesPair D z q k).1 / (2 * k + 1) := by
    have hget : (s3.get rS).val = (Bin.eval .add (s2.get rS) (s2.get rTmp)).val := by
      simp [s3, Instr.exec]
    rw [regVal, hget]
    change (CleanRAMArithmetic.add (s2.get rS) (s2.get rTmp)).val = _
    rw [add_exact]
    · simp [regVal] at s2S s2Tmp
      rw [s2S, s2Tmp]
    · simp [regVal] at s2S s2Tmp
      rw [s2S, s2Tmp]
      exact hFit.hAdd
  -- s4
  have s4T : regVal s4 rT = (seriesPair D z q k).1 := by
    simpa [s4, Instr.exec, regVal, get_put_other _ _ _ _ ne_TTmp] using s3T
  have s4S : regVal s4 rS = (seriesPair D z q k).2 + 2 * (seriesPair D z q k).1 / (2 * k + 1) := by
    simpa [s4, Instr.exec, regVal, get_put_other _ _ _ _ ne_STmp] using s3S
  have s4Q : regVal s4 rQ = q := by
    simpa [s4, Instr.exec, regVal, get_put_other _ _ _ _ ne_QTmp] using s3Q
  have s4D : regVal s4 rD = D := by
    simpa [s4, Instr.exec, regVal, get_put_other _ _ _ _ ne_DTmp] using s3D
  have s4Rem : regVal s4 rRem = M - k := by
    simpa [s4, Instr.exec, regVal, get_put_other _ _ _ _ ne_RemTmp] using s3Rem
  have s4Den : regVal s4 rDen = 2 * k + 1 := by
    simpa [s4, Instr.exec, regVal, get_put_other _ _ _ _ ne_DenTmp] using s3Den
  have s4One : regVal s4 rOne = 1 := by
    simpa [s4, Instr.exec, regVal, get_put_other _ _ _ _ ne_OneTmp] using s3One
  have s4Two : regVal s4 rTwo = 2 := by
    simpa [s4, Instr.exec, regVal, get_put_other _ _ _ _ ne_TwoTmp] using s3Two
  have s4Tmp : regVal s4 rTmp = (seriesPair D z q k).1 * q := by
    have hget : (s4.get rTmp).val = (Bin.eval .mul (s3.get rT) (s3.get rQ)).val := by
      simp [s4, Instr.exec]
    rw [regVal, hget]
    change (CleanRAMArithmetic.mul (s3.get rT) (s3.get rQ)).val = _
    rw [mul_exact]
    · simp [regVal] at s3T s3Q; rw [s3T, s3Q]
    · simp [regVal] at s3T s3Q; rw [s3T, s3Q]; exact hFit.hMul
  -- s5
  have s5S : regVal s5 rS = (seriesPair D z q k).2 + 2 * (seriesPair D z q k).1 / (2 * k + 1) := by
    simpa [s5, Instr.exec, regVal, get_put_other _ _ _ _ ne_ST] using s4S
  have s5Q : regVal s5 rQ = q := by
    simpa [s5, Instr.exec, regVal, get_put_other _ _ _ _ ne_QT] using s4Q
  have s5D : regVal s5 rD = D := by
    simpa [s5, Instr.exec, regVal, get_put_other _ _ _ _ ne_DT] using s4D
  have s5Rem : regVal s5 rRem = M - k := by
    simpa [s5, Instr.exec, regVal, get_put_other _ _ _ _ ne_RemT] using s4Rem
  have s5Den : regVal s5 rDen = 2 * k + 1 := by
    simpa [s5, Instr.exec, regVal, get_put_other _ _ _ _ ne_DenT] using s4Den
  have s5One : regVal s5 rOne = 1 := by
    simpa [s5, Instr.exec, regVal, get_put_other _ _ _ _ ne_OneT] using s4One
  have s5Two : regVal s5 rTwo = 2 := by
    simpa [s5, Instr.exec, regVal, get_put_other _ _ _ _ ne_TwoT] using s4Two
  have s5T : regVal s5 rT = (seriesPair D z q k).1 * q / D := by
    have hget : (s5.get rT).val = (Bin.eval .div (s4.get rTmp) (s4.get rD)).val := by
      simp [s5, Instr.exec]
    rw [regVal, hget]
    change (CleanRAMArithmetic.div (s4.get rTmp) (s4.get rD)).val = _
    rw [div_exact]
    simp [regVal] at s4Tmp s4D
    rw [s4Tmp, s4D]
  -- s6
  have s6T : regVal s6 rT = (seriesPair D z q k).1 * q / D := by
    simpa [s6, Instr.exec, regVal, get_put_other _ _ _ _ ne_TRem] using s5T
  have s6S : regVal s6 rS = (seriesPair D z q k).2 + 2 * (seriesPair D z q k).1 / (2 * k + 1) := by
    simpa [s6, Instr.exec, regVal, get_put_other _ _ _ _ ne_SRem] using s5S
  have s6Q : regVal s6 rQ = q := by
    simpa [s6, Instr.exec, regVal, get_put_other _ _ _ _ ne_QRem] using s5Q
  have s6D : regVal s6 rD = D := by
    simpa [s6, Instr.exec, regVal, get_put_other _ _ _ _ ne_DRem] using s5D
  have s6Den : regVal s6 rDen = 2 * k + 1 := by
    simpa [s6, Instr.exec, regVal, get_put_other _ _ _ _ ne_DenRem] using s5Den
  have s6One : regVal s6 rOne = 1 := by
    simpa [s6, Instr.exec, regVal, get_put_other _ _ _ _ ne_OneRem] using s5One
  have s6Two : regVal s6 rTwo = 2 := by
    simpa [s6, Instr.exec, regVal, get_put_other _ _ _ _ ne_TwoRem] using s5Two
  have s6Rem : regVal s6 rRem = M - (k + 1) := by
    have hget : (s6.get rRem).val = (Bin.eval .sub (s5.get rRem) (s5.get rOne)).val := by
      simp [s6, Instr.exec]
    rw [regVal, hget]
    change (CleanRAMArithmetic.sub (s5.get rRem) (s5.get rOne)).val = _
    rw [sub_exact]
    simp [regVal] at s5Rem s5One
    rw [s5Rem, s5One]
    omega
  -- s7
  have s7T : regVal s7 rT = (seriesPair D z q k).1 * q / D := by
    simpa [s7, Instr.exec, regVal, get_put_other _ _ _ _ ne_TDen] using s6T
  have s7S : regVal s7 rS = (seriesPair D z q k).2 + 2 * (seriesPair D z q k).1 / (2 * k + 1) := by
    simpa [s7, Instr.exec, regVal, get_put_other _ _ _ _ ne_SDen] using s6S
  have s7Q : regVal s7 rQ = q := by
    simpa [s7, Instr.exec, regVal, get_put_other _ _ _ _ ne_QDen] using s6Q
  have s7D : regVal s7 rD = D := by
    simpa [s7, Instr.exec, regVal, get_put_other _ _ _ _ ne_DDen] using s6D
  have s7Rem : regVal s7 rRem = M - (k + 1) := by
    simpa [s7, Instr.exec, regVal, get_put_other _ _ _ _ ne_RemDen] using s6Rem
  have s7One : regVal s7 rOne = 1 := by
    simpa [s7, Instr.exec, regVal, get_put_other _ _ _ _ ne_OneDen] using s6One
  have s7Two : regVal s7 rTwo = 2 := by
    simpa [s7, Instr.exec, regVal, get_put_other _ _ _ _ ne_TwoDen] using s6Two
  have s7Den : regVal s7 rDen = 2 * (k + 1) + 1 := by
    have hget : (s7.get rDen).val = (Bin.eval .add (s6.get rDen) (s6.get rTwo)).val := by
      simp [s7, Instr.exec]
    rw [regVal, hget]
    change (CleanRAMArithmetic.add (s6.get rDen) (s6.get rTwo)).val = _
    rw [add_exact]
    · simp [regVal] at s6Den s6Two
      rw [s6Den, s6Two]
      omega
    · simp [regVal] at s6Den s6Two
      rw [s6Den, s6Two]
      exact hFit.hDen
  -- assemble
  rw [hbs]
  refine ⟨?_, ?_, s7Q, s7D, s7Rem, s7Den, s7One, s7Two⟩
  · simpa [seriesPair] using s7T
  · simpa [seriesPair] using s7S

theorem seriesPairLoop_runs_aux {w D z q M : ℕ}
    (hFit : ∀ k < M, Fits w D z q M k) :
    ∀ k (s : State w), k ≤ M → Inv D z q M s (M - k) →
      ∃ t, Runs seriesPairLoop s t (16 * k + 1) ∧ Inv D z q M t M := by
  intro k
  induction k with
  | zero =>
    intro s _ hk
    have hrem : regVal s rRem = 0 := by simpa using hk.2.2.2.2.1
    refine ⟨s, ?_, ?_⟩
    · have h0 : (s.get rRem).val = 0 := by simpa [regVal] using hrem
      simpa [seriesPairLoop] using (Runs.done (r := rRem) (b := seriesPairBody) h0)
    · simpa [Nat.sub_zero] using hk
  | succ k ih =>
    intro s hkM hkInv
    have hlt : M - (k + 1) < M := by omega
    have hrv : regVal s rRem = k + 1 := by
      have hr := hkInv.2.2.2.2.1
      omega
    have hremPos : (s.get rRem).val ≠ 0 := by
      simp only [regVal] at hrv
      omega
    have hFitStep : Fits w D z q M (M - (k + 1)) := hFit _ hlt
    have hBody : Runs seriesPairBody s (bodyState s) 15 := body_runs s
    have hInvNext : Inv D z q M (bodyState s) (M - k) := by
      have h := body_preserves (D := D) (z := z) (q := q) (M := M) (k := M - (k + 1))
        (s := s) hkInv hFitStep hlt
      have hkEq : M - (k + 1) + 1 = M - k := by omega
      simpa [hkEq] using h
    obtain ⟨t, hRunRest, hInvM⟩ := ih (bodyState s) (by omega) hInvNext
    refine ⟨t, ?_, hInvM⟩
    have hLoop : Runs seriesPairLoop s t (1 + 15 + (16 * k + 1)) :=
      Runs.more hremPos hBody hRunRest
    have hArith : 1 + 15 + (16 * k + 1) = 16 * (k + 1) + 1 := by omega
    simpa [hArith] using hLoop

/-- Main loop theorem: from an initial invariant at `0`, the fixed
`seriesPairLoop` program computes the actual `seriesPair D z q M` in
`16*M+1` RAM steps (one body block of 15 instructions plus one loop-test
dispatch per iteration, plus the final loop-test dispatch). -/
theorem seriesPairLoop_runs {w D z q M : ℕ} {s : State w}
    (hInv : Inv D z q M s 0)
    (hFit : ∀ k < M, Fits w D z q M k) :
    ∃ t, Runs seriesPairLoop s t (16 * M + 1) ∧
      regVal t rT = (seriesPair D z q M).1 ∧
      regVal t rS = (seriesPair D z q M).2 := by
  have h0 := seriesPairLoop_runs_aux (w := w) (D := D) (z := z) (q := q) (M := M) hFit M s le_rfl
    (by simpa using hInv)
  obtain ⟨t, hr, hinv⟩ := h0
  exact ⟨t, hr, hinv.1, hinv.2.1⟩

/-- Concrete arithmetic-fit hypotheses from the existing clean log bounds.
This is the width/fit condition the RAM loop needs: the fixed-point term,
sum, product, and denominator stay below `2^w` at every iteration. -/
theorem fits_of_width {w D z q M k : ℕ}
    (hk : k < M)
    (hz : z ≤ D) (hq : q ≤ D)
    (_hT2 : 2 * D < 2^w)
    (hAdd : 2 * D * M + 2 * D < 2^w)
    (hMul : D * q < 2^w)
    (_hRem : M - k < 2^w)
    (hDen : 2 * M + 1 < 2^w) :
    Fits w D z q M k := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have ht := termsFixed_le D z q hz hq k
    have hle : (seriesPair D z q k).1 ≤ D := by
      simpa [seriesPair_spec] using ht
    omega
  · have ht := termsFixed_le D z q hz hq k
    have hs : (seriesPair D z q k).2 ≤ 2 * D * k := by
      simpa [seriesPair_spec] using logSeriesFixed_le D z q k hz hq
    have hleT : (seriesPair D z q k).1 ≤ D := by
      simpa [seriesPair_spec] using ht
    have hterm : 2 * (seriesPair D z q k).1 / (2 * k + 1) ≤ 2 * D := by
      have hle : 2 * (seriesPair D z q k).1 ≤ 2 * D := by omega
      exact (Nat.div_le_self _ _).trans hle
    have hkM : k ≤ M := Nat.le_of_lt hk
    have hsum : (seriesPair D z q k).2 + 2 * (seriesPair D z q k).1 / (2 * k + 1)
        ≤ 2 * D * M + 2 * D := by
      have h1 : (seriesPair D z q k).2 ≤ 2 * D * M := by
        calc (seriesPair D z q k).2 ≤ 2 * D * k := hs
          _ ≤ 2 * D * M := Nat.mul_le_mul_left _ hkM
      omega
    exact lt_of_le_of_lt hsum hAdd
  · have ht := termsFixed_le D z q hz hq k
    have hle : (seriesPair D z q k).1 ≤ D := by simpa [seriesPair_spec] using ht
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hMul
  · omega
  · omega

/-- End-to-end operational refinement for the loop body alone:
under the stated width/fit hypotheses, the fixed RAM loop computes the
actual `seriesPair` result. -/
theorem seriesPairLoop_correct {w D z q M : ℕ} {s : State w}
    (hInv : Inv D z q M s 0)
    (hz : z ≤ D) (hq : q ≤ D)
    (hT2 : 2 * D < 2^w)
    (hAdd : 2 * D * M + 2 * D < 2^w)
    (hMul : D * q < 2^w)
    (hRem : M < 2^w)
    (hDen : 2 * M + 1 < 2^w) :
    ∃ t, Runs seriesPairLoop s t (16 * M + 1) ∧
      regVal t rT = (seriesPair D z q M).1 ∧
      regVal t rS = (seriesPair D z q M).2 := by
  refine seriesPairLoop_runs hInv ?_
  intro k hk
  exact fits_of_width (w := w) hk hz hq hT2 hAdd hMul (by omega) hDen


#print axioms seriesPairLoop_correct
end AssemblyP1.CleanLogLoopRAM
