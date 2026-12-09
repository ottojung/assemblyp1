import AssemblyP1.CleanLogRatioRAM
import AssemblyP1.CleanLogPrecision

/-!
Operational refinement of the `logInt` normalization entry.

`CleanLogLoop.logInt D M j` is `k * ratioFixed D M 1 1 +
ratioFixed D M (j - p) p` with `k = Nat.log2 j` and `p = 2^k`
(`CleanIntegerLog`).  This module gives the actual machine realization of
the doubling scan that computes `Nat.log2 j` and `p = 2^k`.

Registers: the scan uses `11..14` plus the shared `rTmp = 6` and
`rOne = 7`; the ratio program (`CleanLogRatioRAM`) uses `0..10`.
Register `31` is reserved as the driver scratch base and is not touched.

Delivered in this file:
* `scan_exit`: the exit test `j < 2*p` together with `p = 2^k ≤ j` and
  `0 < j` gives `Nat.log2 j = k`;
* `scanBody_effect`: one body execution (11 charged steps) updates
  `p := 2*p`, `k := k+1`, and sets `cond = 0 ↔ j < 2*p` for the new `p`;
* `scanLoop_runs`: from `p = 1`, `k = 0` and a correct entry test, the
  loop runs exactly `12 * Nat.log2 j + 1` steps and leaves
  `k = Nat.log2 j`, `p = 2 ^ Nat.log2 j` and `cond = 0`.

Remaining unproved for a full `logInt` refinement: the entry-test
initialization Code, the `2^k` / `j - p` materialization, the two
`ratioFixed` call compositions with register framing, and the final
combine block.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanLogIntRAM

open CleanRAMMachine
open CleanRAMArithmetic
open CleanRAMNumeric
open CleanLogLoop
open CleanLogLoopRAM
open CleanLogRatioRAM
open CleanIntegerLog

def rK : CleanRAMMachine.Reg := 11
def rP : CleanRAMMachine.Reg := 12
def rJ : CleanRAMMachine.Reg := 13
def rCond : CleanRAMMachine.Reg := 14

/-- Register value as a natural number. -/
abbrev RV {w : ℕ} (s : CleanRAMMachine.State w) (r : CleanRAMMachine.Reg) : ℕ :=
  (s.get r).val

/-- One doubling iteration: `p := 2*p`, `k := k+1`, and
`cond := 1 - (j < 2*p)`, i.e. `cond ≠ 0 ↔ 2*p ≤ j`.
Invariant: `p = 2^k` and `p ≤ j`. -/
def scan : List Arith :=
  [ .bin .add rP rP rP,
    .bin .add rK rK rOne,
    .bin .add rTmp rP rP,
    .bin .lt rCond rJ rTmp,
    .bin .sub rCond rOne rCond ]

def scanBody : Code := block (scan.map Arith.instr)
def scanLoop : Code := .loop rCond scanBody

/-- Exit specification: from the invariant `p = 2^k`, `p ≤ j`, `0 < j` and
the exit test `j < 2*p`, the scan has found the exact binary logarithm
`Nat.log2 j = k` and `p = 2^k`. -/
theorem scan_exit {j p k : ℕ} (hj : 0 < j) (hp : p = 2 ^ k) (hpj : p ≤ j)
    (hexit : j < 2 * p) : Nat.log2 j = k ∧ p = 2 ^ k := by
  refine ⟨?_, hp⟩
  have hne : j ≠ 0 := by omega
  rw [Nat.log2_eq_iff hne]
  constructor
  · omega
  · have : 2 ^ (k + 1) = 2 * p := by rw [hp]; ring
    omega

/-- Body arithmetic is one block of five named primitives. -/
theorem scan_length : scan.length = 5 := rfl

/-- Arithmetic safety of one body execution, with the loop-entry facts
`p = 2^k`, `2*p ≤ j` (so the body is actually taken) and `2*j < 2^w`.
Each bound is the `result < 2^w` premise of `step_refines`. -/
theorem scan_safe {w j p k : ℕ} {s : CleanRAMMachine.State w}
    (hJ : RV s rJ = j) (hP : RV s rP = p) (hK : RV s rK = k)
    (hOne : RV s rOne = 1)
    (hp : p = 2 ^ k) (h2p : 2 * p ≤ j) (h2j : 2 * j < 2 ^ w) :
    Safe w scan (RV s) := by
  have hj : 0 < j := by
    have : 0 < p := by rw [hp]; positivity
    omega
  have h2w : 2 < 2 ^ w := by
    have : 2 ≤ 2 * j := by omega
    omega
  have hk : k + 1 < 2 ^ w := by
    have h1 : k + 1 ≤ p := by
      have := Nat.lt_two_pow_self (n := k)
      omega
    omega
  have hpp : p + p < 2 ^ w := by omega
  have hpppp : (p + p) + (p + p) < 2 ^ w := by omega
  simp only [RV, rJ, rP, rK, rOne] at hJ hP hK hOne
  simp [scan, Safe, Arith.result, Arith.update, Arith.dst, natEval, rJ, rP, rK,
    rCond, rTmp, rOne, hJ, hP, hK, hOne]
  refine ⟨hpp, hk, hpppp, ?_, ?_⟩
  · split <;> omega
  · split <;> omega

/-- One actual body execution: eleven charged steps, with the exact register
effect. The new test register is `cond = 0 ↔ j < 2*(2*p)`. -/
theorem scanBody_effect {w j p k : ℕ} {s : CleanRAMMachine.State w}
    (hJ : RV s rJ = j) (hP : RV s rP = p) (hK : RV s rK = k)
    (hOne : RV s rOne = 1) (hp : p = 2 ^ k) (h2p : 2 * p ≤ j)
    (h2j : 2 * j < 2 ^ w) :
    ∃ t, Runs scanBody s t 11 ∧ RV t rP = 2 * p ∧ RV t rK = k + 1 ∧
      RV t rJ = j ∧ RV t rCond = (if j < 2 * (2 * p) then 0 else 1) ∧
      RV t rOne = 1 ∧ t.mem = s.mem ∧ t.bits = s.bits := by
  obtain ⟨t, hr, hv, hm, hb⟩ := block_refines scan s (scan_safe hJ hP hK hOne hp h2p h2j)
  have hcalc : ∀ r, RV t r = calculate scan (RV s) r := fun r => congrFun hv r
  have hvals : calculate scan (RV s) rP = 2 * p ∧
      calculate scan (RV s) rK = k + 1 ∧
      calculate scan (RV s) rJ = j ∧
      calculate scan (RV s) rCond = (if j < 2 * (2 * p) then 0 else 1) ∧
      calculate scan (RV s) rOne = 1 := by
    have hsub : ∀ c : Prop, [Decidable c] →
        1 - (if c then 1 else 0) = (if c then 0 else 1) := by
      intro c _
      by_cases h : c <;> simp [h]
    have hpp2 : p + p = 2 * p := by ring
    have hcond2 : 2 * p + 2 * p = 2 * (2 * p) := by ring
    simp only [RV, rJ, rP, rK, rOne] at hJ hP hK hOne
    simp [scan, calculate, Arith.update, Arith.result, Arith.dst, natEval,
      Function.update, rJ, rP, rK, rCond, rTmp, rOne, hJ, hP, hK, hOne, hsub, hpp2,
      hcond2]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hvals
  refine ⟨t, by simpa [scanBody, scan_length] using hr, ?_, ?_, ?_, ?_, ?_, hm, hb⟩
  · exact (hcalc rP).trans h1
  · exact (hcalc rK).trans h2
  · exact (hcalc rJ).trans h3
  · exact (hcalc rCond).trans h4
  · exact (hcalc rOne).trans h5

/-- Exit case of the actual loop: a zero test register costs one dispatch. -/
theorem scanLoop_done {w : ℕ} {s : CleanRAMMachine.State w}
    (h : (s.get rCond).val = 0) : Runs scanLoop s s 1 :=
  Runs.done h

/-- Continue case of the actual loop: nonzero test, one body, then the rest. -/
theorem scanLoop_more {w : ℕ} {s t u : CleanRAMMachine.State w} {j k : ℕ}
    (h : (s.get rCond).val ≠ 0) (hb : Runs scanBody s t j)
    (hl : Runs scanLoop t u k) : Runs scanLoop s u (1 + j + k) :=
  Runs.more h hb hl

/-- Exact loop refinement. Under `2*j < 2^w` and `0 < j`, from any `k` with
`p = 2^k ≤ j` and a correct test `cond = 0 ↔ j < 2^(k+1)`, the loop runs
`12*(Nat.log2 j - k)+1` steps and leaves `k = Nat.log2 j`,
`p = 2 ^ Nat.log2 j` and `cond = 0`. -/
theorem scanLoop_runs_aux {w j : ℕ} (hj : 0 < j) (h2j : 2 * j < 2 ^ w) :
    ∀ k (s : CleanRAMMachine.State w), k ≤ Nat.log2 j →
      RV s rJ = j → RV s rP = 2 ^ k → RV s rK = k → RV s rOne = 1 →
      (RV s rCond = 0 ↔ j < 2 ^ (k + 1)) →
      ∃ t, Runs scanLoop s t (12 * (Nat.log2 j - k) + 1) ∧
        RV t rK = Nat.log2 j ∧ RV t rP = 2 ^ Nat.log2 j ∧ RV t rCond = 0 := by
  suffices ∀ m, ∀ k (s : CleanRAMMachine.State w), Nat.log2 j - k = m →
      k ≤ Nat.log2 j →
      RV s rJ = j → RV s rP = 2 ^ k → RV s rK = k → RV s rOne = 1 →
      (RV s rCond = 0 ↔ j < 2 ^ (k + 1)) →
      ∃ t, Runs scanLoop s t (12 * (Nat.log2 j - k) + 1) ∧
        RV t rK = Nat.log2 j ∧ RV t rP = 2 ^ Nat.log2 j ∧ RV t rCond = 0 by
    intro k s hk
    exact this (Nat.log2 j - k) k s rfl hk
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k s hm hk hJ hP hK hOne hCond
    by_cases hzero : RV s rCond = 0
    · -- exit: the test is already zero
      have hexit : j < 2 ^ (k + 1) := hCond.mp hzero
      have hpow : 2 ^ Nat.log2 j ≤ j := ((Nat.log2_eq_iff (by omega)).1 rfl).1
      have hpk : 2 ^ k ≤ j :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans hpow
      have hlog : Nat.log2 j = k := by
        exact (scan_exit hj rfl hpk (by
          have h : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
          omega)).1
      refine ⟨s, ?_, hK.trans hlog.symm, hP.trans (by rw [hlog]), hzero⟩
      have hsub : Nat.log2 j - k = 0 := by omega
      simpa [scanLoop, hsub] using
        (Runs.done (r := rCond) (b := scanBody) hzero)
    · -- continue: one body, then the induction hypothesis
      have hge : 2 ^ (k + 1) ≤ j := by
        have hnot : ¬ j < 2 ^ (k + 1) := fun h => hzero (hCond.mpr h)
        omega
      have h2p : 2 * 2 ^ k ≤ j := by
        have h : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
        omega
      have hklt : k < Nat.log2 j := by
        have := (Nat.le_log2 (by omega)).2 hge
        omega
      obtain ⟨t, hbody, hP', hK', hJ', hCond', hOne', _hm, _hb⟩ :=
        scanBody_effect hJ hP hK hOne rfl h2p h2j
      have hkm : Nat.log2 j - (k + 1) = (Nat.log2 j - k) - 1 := by omega
      have hlt : Nat.log2 j - (k + 1) < m := by omega
      have hk' : k + 1 ≤ Nat.log2 j := by omega
      have hcond' : (RV t rCond = 0 ↔ j < 2 ^ ((k + 1) + 1)) := by
        rw [hCond']
        have hpow : 2 ^ ((k + 1) + 1) = 2 * (2 * 2 ^ k) := by ring
        rw [hpow]
        by_cases hc : j < 2 * (2 * 2 ^ k) <;> simp [hc]
      obtain ⟨u, hrest, hK'', hP'', hCond''⟩ :=
        ih _ hlt (k + 1) t rfl hk' hJ'
          (by
            have h : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
            simpa [h] using hP')
          hK' hOne' hcond'
      refine ⟨u, ?_, hK'', hP'', hCond''⟩
      have hcost : 1 + 11 + (12 * (Nat.log2 j - (k + 1)) + 1) =
          12 * (Nat.log2 j - k) + 1 := by omega
      exact hcost ▸ Runs.more hzero hbody hrest

/-- Main scan theorem: from `p = 1`, `k = 0`, a correct entry test
`cond = 0 ↔ j < 2`, `0 < j` and `2*j < 2^w`, the actual loop runs exactly
`12 * Nat.log2 j + 1` charged steps and computes the binary logarithm. -/
theorem scanLoop_runs {w j : ℕ} (hj : 0 < j) (h2j : 2 * j < 2 ^ w)
    {s : CleanRAMMachine.State w} (hJ : RV s rJ = j) (hP : RV s rP = 1)
    (hK : RV s rK = 0) (hOne : RV s rOne = 1)
    (hCond : (RV s rCond = 0 ↔ j < 2)) :
    ∃ t, Runs scanLoop s t (12 * Nat.log2 j + 1) ∧ RV t rK = Nat.log2 j ∧
      RV t rP = 2 ^ Nat.log2 j ∧ RV t rCond = 0 := by
  obtain ⟨t, hr, hK', hP', hCond'⟩ :=
    scanLoop_runs_aux hj h2j 0 s (Nat.zero_le _) hJ (by simpa using hP) hK hOne
      (by simpa using hCond)
  exact ⟨t, by simpa using hr, hK', hP', hCond'⟩

/-- Source-level unfolding of the entry: `logInt` is the combine of the two
`ratioFixed` calls at the scan's `k` and `p`. -/
theorem logInt_eq (D M j : ℕ) :
    logInt D M j =
      Nat.log2 j * ratioFixed D M 1 1 +
        ratioFixed D M (j - 2 ^ Nat.log2 j) (2 ^ Nat.log2 j) := rfl

#print axioms scan_exit
#print axioms scanBody_effect
#print axioms scanLoop_runs

end AssemblyP1.CleanLogIntRAM
