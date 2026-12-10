import AssemblyP1.CleanLogRatioRAM
import AssemblyP1.CleanLogPrecision
import AssemblyP1.CleanRAMSpillCall

/-!
Operational refinement of the `logInt` normalization entry.

`CleanLogLoop.logInt D M j` is `k * ratioFixed D M 1 1 +
ratioFixed D M (j - p) p` with `k = Nat.log2 j` and `p = 2^k`
(`CleanIntegerLog`).  This module gives the actual machine realization of
the doubling scan that computes `Nat.log2 j` and `p = 2^k`.

Registers: the scan uses `11..14` plus the shared `rTmp = 6` and
`rOne = 7`; the ratio program (`CleanLogRatioRAM`) uses `0..10`;
`rR1 = 15` keeps the first ratio result. The spill protocol uses `30` as
address scratch and `31` as its base; `31` is only read, never written.

Delivered in this file:
* `scan_exit`: the exit test `j < 2*p` together with `p = 2^k ≤ j` and
  `0 < j` gives `Nat.log2 j = k`;
* `scanBody_effect`: one body execution (11 charged steps) updates
  `p := 2*p`, `k := k+1`, and sets `cond = 0 ↔ j < 2*p` for the new `p`;
* `scanLoop_runs`: from `p = 1`, `k = 0` and a correct entry test, the
  loop runs exactly `12 * Nat.log2 j + 1` steps and leaves
  `k = Nat.log2 j`, `p = 2 ^ Nat.log2 j` and `cond = 0`;
* `normalize_runs`: explicit entry initialization followed by the scan,
  with a frame for every register other than `one,p,k,tmp,cond`;
* `ratioFixedCode_preserves_high`: the ratio program writes only
  registers `0..10`, hence preserves every register `11..31` (the spill
  base `31` and the first-result register `15` in particular);
* `ratioCall_runs`: one save/restore composed `ratioFixedCode` call with
  exact output in `rS`, restored saved registers and memory frame outside
  the spill region;
* `logIntCode_runs`: the full fixed entry program (normalize, first call,
  second call, combine) computes `logInt D M j` in `rS` within
  `12*log2 j + 32*M + 261` RAM steps.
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
open CleanRAMRegisterFrame
open CleanRAMSpillCall
open CleanTableCost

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

/-! ## Entry initialization and normalization -/

/-- Scratch register holding the first `ratioFixed` result across the
second call.  Registers `15..29` are free; `30` is the spill address
scratch and `31` the spill base. -/
def rR1 : CleanRAMMachine.Reg := 15

/-- Registers saved and restored around each ratio call. -/
def persistent : List CleanRAMMachine.Reg := [rJ, rP, rK, rD, rRem]

theorem persistent_length : persistent.length = 5 := rfl

/-- Entry initialization: `one = 1`, `p = 1`, `k = 0`, and the doubling
scan test `cond = 0 ↔ j < 2`. -/
def entryInit : List Arith :=
  [ .imm rOne 1,
    .imm rP 1,
    .imm rK 0,
    .imm rTmp 2,
    .bin .lt rCond rJ rTmp,
    .bin .sub rCond rOne rCond ]

def entryInitCode : Code := block (entryInit.map Arith.instr)

theorem entryInit_length : entryInit.length = 6 := rfl

theorem entryInit_safe {w j : ℕ} {s : State w}
    (hJ : RV s rJ = j) (h2 : 2 < 2 ^ w) : Safe w entryInit (RV s) := by
  have hJ' : (s.get 13).val = j := hJ
  have hw0 : ¬ w = 0 := by intro h; rw [h] at h2; norm_num at h2
  simp [entryInit, Safe, Arith.result, Arith.update, Arith.dst, natEval, rJ, rP, rK,
    rCond, rTmp, rOne, hJ']
  refine ⟨hw0, h2, ?_, ?_⟩
  · split <;> omega
  · split <;> omega

theorem entryInit_runs {w j : ℕ} {s : State w}
    (hJ : RV s rJ = j) (h2 : 2 < 2 ^ w) :
    ∃ t, Runs entryInitCode s t (2 * entryInit.length + 1) ∧
      RV t rJ = j ∧ RV t rP = 1 ∧ RV t rK = 0 ∧ RV t rOne = 1 ∧
      RV t rCond = (if j < 2 then 0 else 1) ∧
      t.mem = s.mem ∧ t.bits = s.bits := by
  obtain ⟨t, hr, hv, hm, hb⟩ := block_refines entryInit s (entryInit_safe hJ h2)
  have hJ' : (s.get 13).val = j := hJ
  have hsub : ∀ c : Prop, [Decidable c] →
      1 - (if c then 1 else 0) = (if c then 0 else 1) := by
    intro c _
    by_cases h : c <;> simp [h]
  refine ⟨t, by simpa [entryInitCode] using hr, ?_, ?_, ?_, ?_, ?_, hm, hb⟩
  · simpa [RV, CleanRAMDecode.regVal, entryInit, calculate, Arith.update, Arith.dst,
      Arith.result, Function.update, rJ, rP, rK, rCond, rTmp, rOne, natEval, hJ']
      using congrFun hv rJ
  · simpa [RV, CleanRAMDecode.regVal, entryInit, calculate, Arith.update, Arith.dst,
      Arith.result, Function.update, rJ, rP, rK, rCond, rTmp, rOne, natEval, hJ']
      using congrFun hv rP
  · simpa [RV, CleanRAMDecode.regVal, entryInit, calculate, Arith.update, Arith.dst,
      Arith.result, Function.update, rJ, rP, rK, rCond, rTmp, rOne, natEval, hJ']
      using congrFun hv rK
  · simpa [RV, CleanRAMDecode.regVal, entryInit, calculate, Arith.update, Arith.dst,
      Arith.result, Function.update, rJ, rP, rK, rCond, rTmp, rOne, natEval, hJ']
      using congrFun hv rOne
  · simpa [RV, CleanRAMDecode.regVal, entryInit, calculate, Arith.update, Arith.dst,
      Arith.result, Function.update, rJ, rP, rK, rCond, rTmp, rOne, natEval, hJ', hsub]
      using congrFun hv rCond

theorem scanLoop_pure : codePureB scanLoop = true := by
  change codePureB (block (scan.map Arith.instr)) = true
  apply block_pure
  intro i hi
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
  exact arith_instr_pure a

theorem scanLoop_preserves (r : CleanRAMMachine.Reg) (h1 : r ≠ rP) (h2 : r ≠ rK)
    (h3 : r ≠ rTmp) (h4 : r ≠ rCond) : preserves r scanLoop := by
  change preserves r (block (scan.map Arith.instr))
  unfold scan
  simp [block, preserves, preservesInstr, Arith.instr, h1, h2, h3, h4]

theorem entryInit_preserves (r : CleanRAMMachine.Reg) (h1 : r ≠ rOne) (h2 : r ≠ rP)
    (h3 : r ≠ rK) (h4 : r ≠ rTmp) (h5 : r ≠ rCond) : preserves r entryInitCode := by
  simp [entryInitCode, entryInit, block, preserves, preservesInstr, Arith.instr,
    h1, h2, h3, h4, h5]

/-- Entry initialization followed by the exact doubling scan. -/
def normalizeCode : Code := .seq entryInitCode scanLoop

theorem normalize_runs {w j : ℕ} (hj : 0 < j) (h2j : 2 * j < 2 ^ w)
    {s : State w} (hJ : RV s rJ = j) :
    ∃ t, Runs normalizeCode s t
        (1 + (2 * entryInit.length + 1) + (12 * Nat.log2 j + 1)) ∧
      RV t rK = Nat.log2 j ∧ RV t rP = 2 ^ Nat.log2 j ∧ RV t rCond = 0 ∧
      RV t rJ = j ∧
      (∀ r, r ≠ rOne → r ≠ rP → r ≠ rK → r ≠ rTmp → r ≠ rCond →
        RV t r = RV s r) ∧
      t.mem = s.mem ∧ t.bits = s.bits := by
  have h2 : 2 < 2 ^ w := by omega
  obtain ⟨u, hu, hJu, hPu, hKu, hOneu, hCondu, hmu, hbu⟩ := entryInit_runs hJ h2
  have hCond' : (RV u rCond = 0 ↔ j < 2) := by
    rw [hCondu]
    by_cases h : j < 2 <;> simp [h]
  obtain ⟨t, ht, hKt, hPt, hCondt⟩ := scanLoop_runs hj h2j hJu hPu hKu hOneu hCond'
  have hpresU : ∀ r, r ≠ rOne → r ≠ rP → r ≠ rK → r ≠ rTmp → r ≠ rCond →
      RV u r = RV s r := by
    intro r h1 h2' h3 h4 h5
    exact congrArg Fin.val (run_frame hu (entryInit_preserves r h1 h2' h3 h4 h5))
  have hpresT : ∀ r, r ≠ rOne → r ≠ rP → r ≠ rK → r ≠ rTmp → r ≠ rCond →
      RV t r = RV u r := by
    intro r _ h2' h3 h4 h5
    exact congrArg Fin.val (run_frame ht (scanLoop_preserves r h2' h3 h4 h5))
  refine ⟨t, ?_, hKt, hPt, hCondt, ?_, ?_, ?_, ?_⟩
  · simpa [normalizeCode] using Runs.seq hu ht
  · exact (hpresT rJ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hJu
  · intro r h1 h2' h3 h4 h5
    exact (hpresT r h1 h2' h3 h4 h5).trans (hpresU r h1 h2' h3 h4 h5)
  · exact (runs_pure ht scanLoop_pure).1.trans hmu
  · exact (runs_pure ht scanLoop_pure).2.trans hbu

#print axioms scan_exit
#print axioms scanBody_effect
#print axioms scanLoop_runs
#print axioms normalize_runs

/-! ## The ratio program only writes registers `0..10` -/

theorem setupCode_preserves_high (r : CleanRAMMachine.Reg) (hr : 11 ≤ r.val) : preserves r setupCode := by
  apply preserves_block
  intro i hi
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
  simp only [setup, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Arith.instr, preservesInstr]
     intro h
     rw [h] at hr
     simp [rT, rS, rQ, rDen, rTmp, rOne, rTwo] at hr)

theorem seriesPairBody_preserves_high (r : CleanRAMMachine.Reg) (hr : 11 ≤ r.val) :
    preserves r seriesPairBody := by
  apply preserves_block
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [preservesInstr]
     intro h
     rw [h] at hr
     simp [rT, rS, rRem, rDen, rTmp] at hr)

theorem ratioFixedCode_preserves_high (r : CleanRAMMachine.Reg) (hr : 11 ≤ r.val) :
    preserves r ratioFixedCode :=
  ⟨setupCode_preserves_high r hr, seriesPairBody_preserves_high r hr⟩

theorem ratioFixedCode_preserves_31 : preserves 31 ratioFixedCode :=
  ratioFixedCode_preserves_high 31 (by decide)

theorem ratioFixedCode_preserves_R1 : preserves rR1 ratioFixedCode :=
  ratioFixedCode_preserves_high rR1 (by decide)

/-! ## One saved/restored `ratioFixedCode` call -/

/-- A single call to the verified `ratioFixedCode` under the spill
protocol.  The five persistent registers are saved and restored; the
result stays in `rS`, the first-result register `rR1` is preserved, and
memory outside the spill region is framed. -/
theorem ratioCall_runs {w D M a b base i : ℕ} {s : State w}
    (hD : RV s rD = D) (hM : RV s rRem = M)
    (hA : RV s rA = a) (hB : RV s rB = b)
    (hbase : CleanRAMDecode.regVal s 31 = base)
    (hf : base + i + persistent.length < 2 ^ w)
    (hF : RatioFits w D M a b) :
    ∃ t k, Runs (CleanRAMSpillCall.call i persistent ratioFixedCode) s t k ∧
      k ≤ 16 * persistent.length + 4 + (16 * M + 27) ∧
      RV t rS = ratioFixed D M a b ∧
      (∀ r ∈ persistent, RV t r = RV s r) ∧
      CleanRAMDecode.regVal t 31 = base ∧
      RV t rR1 = RV s rR1 ∧
      (∀ a, a.val < base + i ∨ base + i + persistent.length ≤ a.val →
        t.mem a = s.mem a) ∧
      t.bits = s.bits := by
  have hregs : ∀ r ∈ persistent, r ≠ 30 ∧ r ≠ 31 := by
    intro r hr
    simp only [persistent, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  have hn : persistent.Nodup := by decide
  have hbody : ∀ u : State w, Saved s u base i persistent →
      (∀ r, r ≠ 30 → u.get r = s.get r) →
      (∀ a : Word w, a.val < base + i ∨ base + i + persistent.length ≤ a.val →
        u.mem a = s.mem a) →
      u.bits = s.bits →
      ∃ v k, Runs ratioFixedCode u v k ∧
        k ≤ (1 + (2 * setup.length + 1) + (16 * M + 1)) ∧
        Saved s v base i persistent ∧
        CleanRAMDecode.regVal v 31 = base ∧
        (RV v rS = ratioFixed D M a b ∧ v.get rR1 = s.get rR1 ∧
          (∀ a, a.val < base + i ∨ base + i + persistent.length ≤ a.val →
            v.mem a = s.mem a) ∧
          v.bits = s.bits) := by
    intro u hs hframe hmem hbits
    have hDu : RV u rD = D := (congrArg Fin.val (hframe rD (by decide))).trans hD
    have hMu : RV u rRem = M := (congrArg Fin.val (hframe rRem (by decide))).trans hM
    have hAu : RV u rA = a := (congrArg Fin.val (hframe rA (by decide))).trans hA
    have hBu : RV u rB = b := (congrArg Fin.val (hframe rB (by decide))).trans hB
    obtain ⟨v, hv, hSv, hmemv, hbitsv⟩ :=
      ratioFixedCode_correct_width (s := u) ⟨hDu, hMu, hAu, hBu⟩ hF
    refine ⟨v, _, hv, le_rfl, ?_, ?_, hSv, ?_, ?_, ?_⟩
    · intro kk
      rw [hmemv]
      exact hs kk
    · have h31 : v.get 31 = u.get 31 := run_frame hv ratioFixedCode_preserves_31
      exact (congrArg Fin.val h31).trans ((congrArg Fin.val (hframe 31 (by decide))).trans hbase)
    · exact (run_frame hv ratioFixedCode_preserves_R1).trans (hframe rR1 (by decide))
    · intro addr hout
      rw [hmemv]
      exact hmem addr hout
    · exact hbitsv.trans hbits
  obtain ⟨t, v, k, ht, hP, hcells, htm, htb, hframeT, h31T, hkT⟩ :=
    CleanRAMSpillCall.call_runs s base i persistent ratioFixedCode hbase hf hregs hn
      (fun v => RV v rS = ratioFixed D M a b ∧ v.get rR1 = s.get rR1 ∧
        (∀ a, a.val < base + i ∨ base + i + persistent.length ≤ a.val →
          v.mem a = s.mem a) ∧
        v.bits = s.bits)
      (1 + (2 * setup.length + 1) + (16 * M + 1)) hbody
  refine ⟨t, k, ht, ?_, ?_, ?_, h31T, ?_, ?_, ?_⟩
  · have h : 1 + (2 * setup.length + 1) + (16 * M + 1) = 16 * M + 27 := by
      simp [setup]
      ring
    omega
  · have h1 : t.get rS = v.get rS := hframeT rS (by decide) (by decide)
    exact (congrArg Fin.val h1).trans hP.1
  · intro r hr
    obtain ⟨kk, hkk⟩ := List.mem_iff_get.mp hr
    rw [← hkk]
    exact congrArg Fin.val (hcells kk)
  · have h1 : t.get rR1 = v.get rR1 := hframeT rR1 (by decide) (by decide)
    exact (congrArg Fin.val h1).trans (congrArg Fin.val hP.2.1)
  · rw [htm]
    exact hP.2.2.1
  · rw [htb]
    exact hP.2.2.2

#print axioms ratioFixedCode_preserves_high
#print axioms ratioCall_runs

/-! ## Fixed stage blocks and the full entry program -/

def firstArgs : List Arith := [.imm rA 1, .imm rB 1]
def firstArgsCode : Code := block (firstArgs.map Arith.instr)

/-- Materialize `a = j - p` and `b = p` for the second ratio call. -/
def secondArgs : List Arith := [.bin .sub rA rJ rP]
def secondArgsCode : Code :=
  .seq (block (secondArgs.map Arith.instr)) (.prim (.mov rB rP))

/-- Combine the two ratio results: `k * ratio1 + ratio2`. -/
def combine : List Arith :=
  [ .bin .mul rTmp rK rR1,
    .bin .add rTmp rTmp rS ]
def combineCode : Code :=
  .seq (block (combine.map Arith.instr)) (.prim (.mov rS rTmp))

theorem natEval_add (a b : ℕ) : natEval .add a b = a + b := rfl
theorem natEval_mul (a b : ℕ) : natEval .mul a b = a * b := rfl
theorem natEval_sub (a b : ℕ) : natEval .sub a b = a - b := rfl

theorem firstArgs_length : firstArgs.length = 2 := rfl
theorem secondArgs_length : secondArgs.length = 1 := rfl
theorem combine_length : combine.length = 2 := rfl

theorem firstArgs_runs {w : ℕ} {s : State w} (h1 : 1 < 2 ^ w) :
    ∃ t, Runs firstArgsCode s t (2 * firstArgs.length + 1) ∧
      RV t rA = 1 ∧ RV t rB = 1 ∧
      (∀ r, r ≠ rA → r ≠ rB → RV t r = RV s r) ∧
      t.mem = s.mem ∧ t.bits = s.bits := by
  have hw0 : ¬ w = 0 := by intro h; rw [h] at h1; norm_num at h1
  have hs : Safe w firstArgs (RV s) := by
    simp [firstArgs, Safe, Arith.result, rA, rB]
    exact hw0
  obtain ⟨t, hr, hv, hm, hb⟩ := block_refines firstArgs s hs
  refine ⟨t, by simpa [firstArgsCode] using hr, ?_, ?_, ?_, hm, hb⟩
  · simpa [RV, CleanRAMDecode.regVal, firstArgs, calculate, Arith.update, Arith.dst,
      Arith.result, Function.update, rA, rB] using congrFun hv rA
  · simpa [RV, CleanRAMDecode.regVal, firstArgs, calculate, Arith.update, Arith.dst,
      Arith.result, Function.update, rA, rB] using congrFun hv rB
  · intro r h1 h2
    simpa [RV, CleanRAMDecode.regVal, firstArgs, calculate, Arith.update, Arith.dst,
      Arith.result, Function.update, h1, h2] using congrFun hv r

theorem secondArgs_runs {w j p : ℕ} {s : State w}
    (hJ : RV s rJ = j) (hP : RV s rP = p)
    (hjw : j < 2 ^ w) (_hpw : p < 2 ^ w) :
    ∃ t, Runs secondArgsCode s t (1 + (2 * secondArgs.length + 1) + 1) ∧
      RV t rA = j - p ∧ RV t rB = p ∧
      (∀ r, r ≠ rA → r ≠ rB → RV t r = RV s r) ∧
      t.mem = s.mem ∧ t.bits = s.bits := by
  have hJ' : (s.get 13).val = j := hJ
  have hP' : (s.get 12).val = p := hP
  have hs : Safe w secondArgs (RV s) := by
    simp [secondArgs, Safe, Arith.result, natEval, rJ, rP, rA,
      hJ', hP']
    omega
  obtain ⟨u, hu, hv, hm, hb⟩ := block_refines secondArgs s hs
  have huA : RV u rA = j - p := by
    simpa [RV, CleanRAMDecode.regVal, secondArgs, calculate, Arith.update, Arith.dst,
      Arith.result, Function.update, rJ, rP, rA, hJ', hP', natEval_sub]
      using congrFun hv rA
  have hpresU : ∀ r, r ≠ rA → RV u r = RV s r := by
    intro r hr
    simpa [RV, CleanRAMDecode.regVal, secondArgs, calculate, Arith.update, Arith.dst,
      Arith.result, Function.update, hr] using congrFun hv r
  let t := (Instr.mov rB rP).exec u
  have htA : t.get rA = u.get rA := by
    simp [t, Instr.exec, get_put_other _ _ _ _ (by decide : rA ≠ rB)]
  have htB : t.get rB = u.get rP := by simp [t, Instr.exec]
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [secondArgsCode, t] using Runs.seq hu (Runs.prim (.mov rB rP) u)
  · exact (congrArg Fin.val htA).trans huA
  · exact (congrArg Fin.val htB).trans ((hpresU rP (by decide)).trans hP)
  · intro r h1 h2
    have h : t.get r = u.get r := by
      simp [t, Instr.exec, get_put_other _ _ _ _ h2]
    exact (congrArg Fin.val h).trans (hpresU r h1)
  · exact hm
  · exact hb

theorem combine_runs {w k r1 r2 : ℕ} {s : State w}
    (hK : RV s rK = k) (hR1 : RV s rR1 = r1) (hS : RV s rS = r2)
    (hmul : k * r1 < 2 ^ w) (hadd : k * r1 + r2 < 2 ^ w) :
    ∃ t, Runs combineCode s t (1 + (2 * combine.length + 1) + 1) ∧
      RV t rS = k * r1 + r2 ∧ t.mem = s.mem ∧ t.bits = s.bits := by
  have hK' : (s.get 11).val = k := hK
  have hR1' : (s.get 15).val = r1 := hR1
  have hS' : (s.get 1).val = r2 := hS
  have hs : Safe w combine (RV s) := by
    simp [combine, Safe, Arith.result, Arith.update, Arith.dst, natEval, rK, rR1, rS, rTmp,
      hK', hR1', hS']
    exact ⟨hmul, hadd⟩
  obtain ⟨u, hu, hv, hm, hb⟩ := block_refines combine s hs
  have huT : RV u rTmp = k * r1 + r2 := by
    have h := congrFun hv rTmp
    simpa [RV, CleanRAMDecode.regVal, combine, calculate, Arith.update, Arith.dst,
      Arith.result, Function.update, rK, rR1, rS, rTmp, hK', hR1', hS',
      natEval_add, natEval_mul] using h
  let t := (Instr.mov rS rTmp).exec u
  have htS : t.get rS = u.get rTmp := by simp [t, Instr.exec]
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · simpa [combineCode, t] using Runs.seq hu (Runs.prim (.mov rS rTmp) u)
  · exact (congrArg Fin.val htS).trans huT
  · exact hm
  · exact hb

theorem movR1_runs {w : ℕ} {s : State w} :
    ∃ t, Runs (.prim (.mov rR1 rS)) s t 1 ∧ RV t rR1 = RV s rS ∧
      (∀ r, r ≠ rR1 → RV t r = RV s r) ∧ t.mem = s.mem ∧ t.bits = s.bits := by
  refine ⟨(Instr.mov rR1 rS).exec s, Runs.prim _ s, ?_, ?_, rfl, rfl⟩
  · simp [Instr.exec, RV]
  · intro r hr
    simp [Instr.exec, RV, get_put_other _ _ _ _ hr]

/-- Arithmetic and width data for one `logInt` entry. -/
structure EntryFits (w D M j : ℕ) : Prop where
  j_pos : 0 < j
  two_j : 2 * j < 2 ^ w
  ratio_first : RatioFits w D M 1 1
  ratio_second : RatioFits w D M (j - 2 ^ Nat.log2 j) (2 ^ Nat.log2 j)
  mul_fit : Nat.log2 j * ratioFixed D M 1 1 < 2 ^ w
  sum_fit : Nat.log2 j * ratioFixed D M 1 1 +
      ratioFixed D M (j - 2 ^ Nat.log2 j) (2 ^ Nat.log2 j) < 2 ^ w

/-- The full fixed entry program: normalize `j`, call `ratioFixed` on
`(1,1)`, keep the result, call it on `(j-p,p)`, and combine. -/
def logIntCode (i : ℕ) : Code :=
  .seq normalizeCode
    (.seq firstArgsCode
      (.seq (CleanRAMSpillCall.call i persistent ratioFixedCode)
        (.seq (.prim (.mov rR1 rS))
          (.seq secondArgsCode
            (.seq (CleanRAMSpillCall.call i persistent ratioFixedCode)
              combineCode)))))

/-- Operational `logInt` entry: the fixed program computes the actual
`logInt D M j` in `rS`, with all persistent registers restored around the
two ratio calls and memory framed outside the spill region. -/
theorem logIntCode_runs {w D M j base i : ℕ} {s : State w}
    (hJ : RV s rJ = j) (hD : RV s rD = D) (hM : RV s rRem = M)
    (hbase : CleanRAMDecode.regVal s 31 = base)
    (hf : base + i + persistent.length < 2 ^ w)
    (hF : EntryFits w D M j) :
    ∃ t k, Runs (logIntCode i) s t k ∧ RV t rS = logInt D M j ∧
      k ≤ 12 * Nat.log2 j + 32 * M + 261 ∧
      (∀ a, a.val < base + i ∨ base + i + persistent.length ≤ a.val →
        t.mem a = s.mem a) ∧
      t.bits = s.bits := by
  have h2w : 2 < 2 ^ w := by have := hF.two_j; have := hF.j_pos; omega
  have hjw : j < 2 ^ w := by have := hF.two_j; omega
  obtain ⟨s1, h1run, hK1, hP1, _hCond1, hJ1, hpres1, hm1, hb1⟩ :=
    normalize_runs hF.j_pos hF.two_j hJ
  have hD1 : RV s1 rD = D :=
    (hpres1 rD (by decide) (by decide) (by decide) (by decide) (by decide)).trans hD
  have hM1 : RV s1 rRem = M :=
    (hpres1 rRem (by decide) (by decide) (by decide) (by decide) (by decide)).trans hM
  have h31₁ : CleanRAMDecode.regVal s1 31 = base :=
    (hpres1 31 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbase
  obtain ⟨s2, h2run, hA2, hB2, hpres2, hm2, hb2⟩ := firstArgs_runs (s := s1) (by omega)
  have hD2 : RV s2 rD = D := (hpres2 rD (by decide) (by decide)).trans hD1
  have hM2 : RV s2 rRem = M := (hpres2 rRem (by decide) (by decide)).trans hM1
  have hJ2 : RV s2 rJ = j := (hpres2 rJ (by decide) (by decide)).trans hJ1
  have hP2 : RV s2 rP = 2 ^ Nat.log2 j :=
    (hpres2 rP (by decide) (by decide)).trans hP1
  have hK2 : RV s2 rK = Nat.log2 j :=
    (hpres2 rK (by decide) (by decide)).trans hK1
  have h31₂ : CleanRAMDecode.regVal s2 31 = base :=
    (hpres2 31 (by decide) (by decide)).trans h31₁
  obtain ⟨s3, k3, h3run, hk3, hS3, hrest3, h31₃, hR1₃, hmem3, hb3⟩ :=
    ratioCall_runs (D := D) (M := M) (a := 1) (b := 1)
      hD2 hM2 hA2 hB2 h31₂ hf hF.ratio_first
  have hJ3 : RV s3 rJ = j := (hrest3 rJ (by simp [persistent])).trans hJ2
  have hP3 : RV s3 rP = 2 ^ Nat.log2 j := (hrest3 rP (by simp [persistent])).trans hP2
  have hK3 : RV s3 rK = Nat.log2 j := (hrest3 rK (by simp [persistent])).trans hK2
  have hD3 : RV s3 rD = D := (hrest3 rD (by simp [persistent])).trans hD2
  have hM3 : RV s3 rRem = M := (hrest3 rRem (by simp [persistent])).trans hM2
  obtain ⟨s4, h4run, hR1₄, hpres4, hm4, hb4⟩ := movR1_runs (s := s3)
  have hR1₄' : RV s4 rR1 = ratioFixed D M 1 1 := hR1₄.trans hS3
  have hJ4 : RV s4 rJ = j := (hpres4 rJ (by decide)).trans hJ3
  have hP4 : RV s4 rP = 2 ^ Nat.log2 j := (hpres4 rP (by decide)).trans hP3
  have hK4 : RV s4 rK = Nat.log2 j := (hpres4 rK (by decide)).trans hK3
  have hD4 : RV s4 rD = D := (hpres4 rD (by decide)).trans hD3
  have hM4 : RV s4 rRem = M := (hpres4 rRem (by decide)).trans hM3
  have h31₄ : CleanRAMDecode.regVal s4 31 = base := by
    have := hpres4 31 (by decide)
    exact this.trans h31₃
  obtain ⟨s5, h5run, hA5, hB5, hpres5, hm5, hb5⟩ :=
    secondArgs_runs hJ4 hP4 hjw (lt_of_le_of_lt (Nat.log2_self_le hF.j_pos.ne') hjw)
  have hD5 : RV s5 rD = D := (hpres5 rD (by decide) (by decide)).trans hD4
  have hM5 : RV s5 rRem = M := (hpres5 rRem (by decide) (by decide)).trans hM4
  have hJ5 : RV s5 rJ = j := (hpres5 rJ (by decide) (by decide)).trans hJ4
  have hK5 : RV s5 rK = Nat.log2 j := (hpres5 rK (by decide) (by decide)).trans hK4
  have hR1₅ : RV s5 rR1 = ratioFixed D M 1 1 :=
    (hpres5 rR1 (by decide) (by decide)).trans hR1₄'
  have h31₅ : CleanRAMDecode.regVal s5 31 = base := (hpres5 31 (by decide) (by decide)).trans h31₄
  obtain ⟨s6, k6, h6run, hk6, hS6, hrest6, h31₆, hR1₆, hmem6, hb6⟩ :=
    ratioCall_runs (D := D) (M := M) (a := j - 2 ^ Nat.log2 j) (b := 2 ^ Nat.log2 j)
      hD5 hM5 hA5 hB5 h31₅ hf hF.ratio_second
  have hK6 : RV s6 rK = Nat.log2 j := (hrest6 rK (by simp [persistent])).trans hK5
  have hR1₆' : RV s6 rR1 = ratioFixed D M 1 1 := hR1₆.trans hR1₅
  obtain ⟨s7, h7run, hS7, hm7, hb7⟩ :=
    combine_runs hK6 hR1₆' hS6 hF.mul_fit hF.sum_fit
  have hfinal : RV s7 rS = logInt D M j := by
    rw [hS7, logInt_eq]
  have hk3' : k3 ≤ 16 * M + 111 := by
    have h : 16 * persistent.length + 4 + (16 * M + 27) = 16 * M + 111 := by
      rw [persistent_length]; ring
    omega
  have hk6' : k6 ≤ 16 * M + 111 := by
    have h : 16 * persistent.length + 4 + (16 * M + 27) = 16 * M + 111 := by
      rw [persistent_length]; ring
    omega
  have hmemFinal : ∀ a, a.val < base + i ∨ base + i + persistent.length ≤ a.val →
      s7.mem a = s.mem a := by
    intro addr hout
    have h45 : s5.mem addr = s3.mem addr := by rw [hm5, hm4]
    have h20 : s2.mem addr = s.mem addr := by rw [hm2, hm1]
    have h32 : s3.mem addr = s2.mem addr := hmem3 addr hout
    have h63 : s6.mem addr = s3.mem addr := (hmem6 addr hout).trans h45
    rw [hm7, h63, h32, h20]
  have hbitsFinal : s7.bits = s.bits := by
    rw [hb7, hb6, hb5, hb4, hb3, hb2, hb1]
  let ktot := 1 + (1 + (2 * entryInit.length + 1) + (12 * Nat.log2 j + 1)) +
    (1 + (2 * firstArgs.length + 1) +
      (1 + k3 +
        (1 + 1 +
          (1 + (1 + (2 * secondArgs.length + 1) + 1) +
            (1 + k6 + (1 + (2 * combine.length + 1) + 1))))))
  have hrun : Runs (logIntCode i) s s7 ktot := by
    dsimp [logIntCode, ktot]
    exact Runs.seq h1run (Runs.seq h2run (Runs.seq h3run (Runs.seq h4run
      (Runs.seq h5run (Runs.seq h6run h7run)))))
  have hk : ktot ≤ 12 * Nat.log2 j + 32 * M + 261 := by
    have h3 := hk3'
    have h6 := hk6'
    dsimp [ktot]
    simp only [entryInit_length, firstArgs_length, secondArgs_length, combine_length] at h3 h6 ⊢
    omega
  exact ⟨s7, ktot, hrun, hfinal, hk, hmemFinal, hbitsFinal⟩

/-- Concrete satisfiability of `EntryFits` from input-size bounds: if
`D, M, j` fit in `t` bits, `j` is positive and the word is wider than
`3*t+4`, every arithmetic-fit condition holds. -/
theorem entryFits_of_le_pow {w t D M j : ℕ}
    (hj : 0 < j) (hD : D ≤ 2 ^ t) (hM : M ≤ 2 ^ t) (hj2 : j ≤ 2 ^ t)
    (hw : 3 * t + 4 < w) : EntryFits w D M j := by
  have hbig : 2 ^ (3 * t + 4) < 2 ^ w := Nat.pow_lt_pow_right (by decide) hw
  have mono : ∀ e ≤ 3 * t + 4, 2 ^ e ≤ 2 ^ (3 * t + 4) := fun e he =>
    Nat.pow_le_pow_right (by decide) he
  have h2j : 2 * j < 2 ^ w := by
    have h : 2 * j ≤ 2 ^ (t + 1) := by rw [pow_succ']; omega
    exact lt_of_le_of_lt (le_trans h (mono _ (by omega))) hbig
  have hp : 2 ^ Nat.log2 j ≤ j := Nat.log2_self_le hj.ne'
  have hpsub : j - 2 ^ Nat.log2 j ≤ 2 ^ t := (Nat.sub_le _ _).trans hj2
  have hpt : 2 ^ Nat.log2 j ≤ 2 ^ t := hp.trans hj2
  have hratio1 : RatioFits w D M 1 1 :=
    ratioFits_of_le_pow hD hM (by omega) (by omega) hw
  have hratio2 : RatioFits w D M (j - 2 ^ Nat.log2 j) (2 ^ Nat.log2 j) :=
    ratioFits_of_le_pow hD hM hpsub hpt hw
  have hk : Nat.log2 j ≤ t := by
    have h : Nat.log2 j < t + 1 := (Nat.log2_lt (k := t + 1) hj.ne').2 (by
      have hlt : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega)
    omega
  have hr1 : ratioFixed D M 1 1 ≤ 2 * D * M := ratioFixed_le D M 1 1 (le_refl 1)
  have hjp : j - 2 ^ Nat.log2 j ≤ 2 ^ Nat.log2 j := by
    have := Nat.lt_log2_self (n := j)
    omega
  have hr2 : ratioFixed D M (j - 2 ^ Nat.log2 j) (2 ^ Nat.log2 j) ≤ 2 * D * M :=
    ratioFixed_le D M _ _ hjp
  have hDM : 2 * D * M ≤ 2 ^ (2 * t + 1) := by
    have h : D * M ≤ 2 ^ (2 * t) := by
      rw [show 2 * t = t + t by ring, pow_add]
      exact Nat.mul_le_mul hD hM
    rw [show 2 * t + 1 = 2 * t + 1 by rfl, pow_succ]
    nlinarith
  have ht2 : t ≤ 2 ^ t := le_of_lt (Nat.lt_two_pow_self)
  have hk1 : Nat.log2 j * ratioFixed D M 1 1 ≤ 2 ^ (3 * t + 1) := by
    calc Nat.log2 j * ratioFixed D M 1 1
        ≤ t * (2 * D * M) := Nat.mul_le_mul hk hr1
      _ ≤ 2 ^ t * 2 ^ (2 * t + 1) := Nat.mul_le_mul ht2 hDM
      _ = 2 ^ (3 * t + 1) := by rw [← pow_add]; congr 1; ring
  have hmul : Nat.log2 j * ratioFixed D M 1 1 < 2 ^ w :=
    lt_of_le_of_lt (hk1.trans (mono _ (by omega))) hbig
  have hr2' : ratioFixed D M (j - 2 ^ Nat.log2 j) (2 ^ Nat.log2 j) ≤ 2 ^ (2 * t + 1) :=
    hr2.trans hDM
  have hsum : Nat.log2 j * ratioFixed D M 1 1 +
      ratioFixed D M (j - 2 ^ Nat.log2 j) (2 ^ Nat.log2 j) < 2 ^ w := by
    have h : Nat.log2 j * ratioFixed D M 1 1 +
        ratioFixed D M (j - 2 ^ Nat.log2 j) (2 ^ Nat.log2 j) ≤
        2 ^ (3 * t + 1) + 2 ^ (2 * t + 1) := add_le_add hk1 hr2'
    have hstep : 2 ^ (3 * t + 1) + 2 ^ (2 * t + 1) ≤ 2 ^ (3 * t + 2) := by
      have hle : 2 ^ (2 * t + 1) ≤ 2 ^ (3 * t + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have he : 2 ^ (3 * t + 1) + 2 ^ (3 * t + 1) = 2 ^ (3 * t + 2) := by
        rw [show 3 * t + 2 = (3 * t + 1) + 1 by ring, pow_succ]
        ring
      omega
    exact lt_of_le_of_lt (h.trans hstep) (lt_of_le_of_lt (mono _ (by omega)) hbig)
  exact ⟨hj, h2j, hratio1, hratio2, hmul, hsum⟩

#print axioms firstArgs_runs
#print axioms secondArgs_runs
#print axioms combine_runs
#print axioms movR1_runs
#print axioms logIntCode_runs
#print axioms entryFits_of_le_pow

end AssemblyP1.CleanLogIntRAM
