import AssemblyP1.CleanLogLoopRAM
import AssemblyP1.CleanRAMNumeric

/-!
Operational refinement for the actual `CleanLogLoop.ratioFixed`.

This extends the verified `seriesPairLoop` by a fixed arithmetic
initialization block that computes
`z = D*a/(a+2*b)` and `q = D*a^2/(a+2*b)^2`, sets the loop constants,
and then runs the existing series loop.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace AssemblyP1.CleanLogRatioRAM

open CleanRAMMachine
open CleanRAMArithmetic
open CleanRAMNumeric
open CleanLogLoop
open CleanLogLoopRAM

def rA : CleanRAMMachine.Reg := 9
def rB : CleanRAMMachine.Reg := 10

abbrev RV {w : ℕ} (s : State w) (r : CleanRAMMachine.Reg) : ℕ := CleanRAMDecode.regVal s r

/-- Fixed initialization block.  Inputs: `rD = D`, `rRem = M`,
`rA = a`, `rB = b`.  It computes the ratioFixed initial term/ratio,
sets `rS = 0`, `rDen = 1`, `rOne = 1`, `rTwo = 2`, and preserves
`rD` and `rRem`. -/
def setup : List Arith :=
  [ .imm rOne 1,
    .imm rTwo 2,
    .bin .add rTmp rB rB,
    .bin .add rDen rA rTmp,
    .bin .mul rTmp rD rA,
    .bin .div rT rTmp rDen,
    .bin .mul rTmp rA rA,
    .bin .mul rTmp rD rTmp,
    .bin .mul rQ rDen rDen,
    .bin .div rQ rTmp rQ,
    .imm rS 0,
    .imm rDen 1 ]

def setupCode : Code := block (setup.map Arith.instr)
def ratioFixedCode : Code := .seq setupCode seriesPairLoop

def InputInv {w : ℕ} (D M a b : ℕ) (s : State w) : Prop :=
  RV s rD = D ∧ RV s rRem = M ∧ RV s rA = a ∧ RV s rB = b

/-- Arithmetic-fit hypotheses for initialization + series loop. -/
structure RatioFits (w D M a b : ℕ) : Prop where
  two_lt : 2 < 2 ^ w
  bb_lt : b + b < 2 ^ w
  a_den_lt : a + 2 * b < 2 ^ w
  da_lt : D * a < 2 ^ w
  aa_lt : a * a < 2 ^ w
  den_sq_lt : (a + 2 * b) * (a + 2 * b) < 2 ^ w
  daa_lt : D * (a * a) < 2 ^ w
  twoD_lt : 2 * D < 2 ^ w
  sum_lt : 2 * D * M + 2 * D < 2 ^ w
  DD_lt : D * D < 2 ^ w
  M_lt : 2 * M + 1 < 2 ^ w

/-! ## Memory and tape preservation -/

/-- Instructions that touch only registers. -/
def instrPureB : Instr → Bool
  | .imm _ _ => true
  | .mov _ _ => true
  | .bin _ _ _ _ => true
  | .load _ _ => false
  | .store _ _ => false
  | .readBit _ _ => false

def codePureB : Code → Bool
  | .skip => true
  | .prim i => instrPureB i
  | .seq a b => codePureB a && codePureB b
  | .branch _ a b => codePureB a && codePureB b
  | .loop _ b => codePureB b

theorem instrPure_exec {w : ℕ} {i : Instr} (h : instrPureB i = true) (s : State w) :
    (i.exec s).mem = s.mem ∧ (i.exec s).bits = s.bits := by
  cases i with
  | imm d k => exact ⟨rfl, rfl⟩
  | mov d r => exact ⟨rfl, rfl⟩
  | bin op d lhs rhs => exact ⟨rfl, rfl⟩
  | load d a => simp [instrPureB] at h
  | store a r => simp [instrPureB] at h
  | readBit d ok => simp [instrPureB] at h

theorem runs_pure {w : ℕ} :
    ∀ {c : Code} {s t : State w} {k : ℕ}, Runs c s t k → codePureB c = true →
      t.mem = s.mem ∧ t.bits = s.bits
  | _, _, _, _, .skip s, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .prim i s, h => instrPure_exec h s
  | _, _, _, _, .seq ha hb, h => by
      simp only [codePureB, Bool.and_eq_true] at h
      obtain ⟨hm1, ht1⟩ := runs_pure ha h.1
      obtain ⟨hm2, ht2⟩ := runs_pure hb h.2
      exact ⟨hm2.trans hm1, ht2.trans ht1⟩
  | _, _, _, _, .yes hg ha, h => by
      simp only [codePureB, Bool.and_eq_true] at h
      exact runs_pure ha h.1
  | _, _, _, _, .no hg hb, h => by
      simp only [codePureB, Bool.and_eq_true] at h
      exact runs_pure hb h.2
  | _, _, _, _, .done hg, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .more hg hb hl, h => by
      simp only [codePureB] at h
      obtain ⟨hm1, ht1⟩ := runs_pure hb h
      obtain ⟨hm2, ht2⟩ := runs_pure hl h
      exact ⟨hm2.trans hm1, ht2.trans ht1⟩

theorem arith_instr_pure (a : Arith) : instrPureB a.instr = true := by
  cases a <;> rfl

theorem block_pure {is : List Instr} (h : ∀ i ∈ is, instrPureB i = true) :
    codePureB (block is) = true := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    show codePureB (Code.seq (.prim i) (block is)) = true
    simp [codePureB, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem ratioSetupCode_pure : codePureB setupCode = true :=
  block_pure (fun i hi => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    exact arith_instr_pure a)

theorem seriesPairBody_pure : codePureB seriesPairBody = true := by
  apply block_pure
  intro i hi
  simp only [seriesPairBody, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem seriesPairLoop_pure : codePureB seriesPairLoop = true :=
  seriesPairBody_pure

theorem ratioFixedCode_pure : codePureB ratioFixedCode = true := by
  simp [ratioFixedCode, codePureB, ratioSetupCode_pure, seriesPairLoop_pure]

theorem ratioFixedCode_preserves {w : ℕ} {s t : State w} {k : ℕ}
    (h : Runs ratioFixedCode s t k) : t.mem = s.mem ∧ t.bits = s.bits :=
  runs_pure h ratioFixedCode_pure

theorem setup_safe {w D M a b : ℕ} {s : State w}
    (hIn : InputInv D M a b s) (hF : RatioFits w D M a b) :
    Safe w setup (RV s) := by
  rcases hIn with ⟨hD, hM, hA, hB⟩
  have h2 : 2 < 2 ^ w := hF.two_lt
  have h1 : 1 < 2 ^ w := by omega
  have h0 : 0 < 2 ^ w := by omega
  have hw0 : ¬ w = 0 := by intro h; rw [h] at h2; norm_num at h2
  simp only [CleanRAMDecode.regVal] at hD hM hA hB
  have hD' : (s.get 3).val = D := by simpa [rD] using hD
  have hM' : (s.get 4).val = M := by simpa [rRem] using hM
  have hA' : (s.get 9).val = a := by simpa [rA] using hA
  have hB' : (s.get 10).val = b := by simpa [rB] using hB
  simp [setup, Safe, Arith.result, Arith.update, Arith.dst, natEval,
    rT, rS, rQ, rD, rRem, rDen, rTmp, rOne, rTwo, rA, rB,
    Function.update, hD', hM', hA', hB', RV, CleanRAMDecode.regVal]
  refine ⟨?_, h2, hF.bb_lt, ?_, hF.da_lt, ?_, hF.aa_lt, hF.daa_lt, ?_, ?_, ?_⟩
  · exact hw0
  · have := hF.a_den_lt; omega
  · exact (Nat.div_le_self _ _).trans_lt hF.da_lt
  · simpa [two_mul, Nat.mul_assoc] using hF.den_sq_lt
  · refine (Nat.div_le_self _ _).trans_lt ?_
    simpa [two_mul, Nat.mul_assoc] using hF.daa_lt
  · exact hw0

theorem setup_runs {w D M a b : ℕ} {s : State w}
    (hIn : InputInv D M a b s) (hF : RatioFits w D M a b) :
    ∃ t, Runs setupCode s t (2 * setup.length + 1) ∧
      Inv D (D * a / (a + 2 * b)) (D * a ^ 2 / (a + 2 * b) ^ 2) M t 0 ∧
      t.mem = s.mem ∧ t.bits = s.bits := by
  rcases hIn with ⟨hD, hM, hA, hB⟩
  simp only [CleanRAMDecode.regVal] at hD hM hA hB
  have hD' : (s.get 3).val = D := by simpa [rD] using hD
  have hM' : (s.get 4).val = M := by simpa [rRem] using hM
  have hA' : (s.get 9).val = a := by simpa [rA] using hA
  have hB' : (s.get 10).val = b := by simpa [rB] using hB
  have hs : Safe w setup (RV s) := setup_safe ⟨hD, hM, hA, hB⟩ hF
  obtain ⟨t, hr, hv, hmem, htape⟩ := block_refines setup s hs
  refine ⟨t, by simpa [setupCode] using hr, ?_, hmem, htape⟩
  -- normalize abbreviations
  have hv' : ∀ r, CleanRAMDecode.regVal t r = calculate setup (RV s) r := by
    intro r
    have := congrFun hv r
    simpa [RV, CleanRAMDecode.regVal] using this
  have hT : CleanRAMDecode.regVal t rT = D * a / (a + 2 * b) := by
    simpa [setup, calculate, Arith.update, Arith.result, Arith.dst, natEval,
      rT, rS, rQ, rD, rRem, rDen, rTmp, rOne, rTwo, rA, rB, Function.update,
      RV, CleanRAMDecode.regVal, hD', hM', hA', hB', pow_two, two_mul, Nat.mul_assoc, Nat.add_assoc] using hv' rT
  have hS : CleanRAMDecode.regVal t rS = 0 := by
    simpa [setup, calculate, Arith.update, Arith.result, Arith.dst, natEval,
      rT, rS, rQ, rD, rRem, rDen, rTmp, rOne, rTwo, rA, rB, Function.update,
      RV, CleanRAMDecode.regVal, hD', hM', hA', hB'] using hv' rS
  have hQ : CleanRAMDecode.regVal t rQ = D * a ^ 2 / (a + 2 * b) ^ 2 := by
    simpa [setup, calculate, Arith.update, Arith.result, Arith.dst, natEval,
      rT, rS, rQ, rD, rRem, rDen, rTmp, rOne, rTwo, rA, rB, Function.update,
      RV, CleanRAMDecode.regVal, hD', hM', hA', hB', pow_two, two_mul, Nat.mul_assoc, Nat.add_assoc] using hv' rQ
  have hDv : CleanRAMDecode.regVal t rD = D := by
    have := hv' rD
    simpa [setup, calculate, Arith.update, Arith.result, Arith.dst, natEval,
      rT, rS, rQ, rD, rRem, rDen, rTmp, rOne, rTwo, rA, rB, Function.update,
      RV, CleanRAMDecode.regVal] using this.trans hD
  have hRem : CleanRAMDecode.regVal t rRem = M := by
    have := hv' rRem
    simpa [setup, calculate, Arith.update, Arith.result, Arith.dst, natEval,
      rT, rS, rQ, rD, rRem, rDen, rTmp, rOne, rTwo, rA, rB, Function.update,
      RV, CleanRAMDecode.regVal] using this.trans hM
  have hDen : CleanRAMDecode.regVal t rDen = 1 := by
    simpa [setup, calculate, Arith.update, Arith.result, Arith.dst, natEval,
      rT, rS, rQ, rD, rRem, rDen, rTmp, rOne, rTwo, rA, rB, Function.update,
      RV, CleanRAMDecode.regVal, hD', hM', hA', hB'] using hv' rDen
  have hOne : CleanRAMDecode.regVal t rOne = 1 := by
    simpa [setup, calculate, Arith.update, Arith.result, Arith.dst, natEval,
      rT, rS, rQ, rD, rRem, rDen, rTmp, rOne, rTwo, rA, rB, Function.update,
      RV, CleanRAMDecode.regVal, hD', hM', hA', hB'] using hv' rOne
  have hTwo : CleanRAMDecode.regVal t rTwo = 2 := by
    simpa [setup, calculate, Arith.update, Arith.result, Arith.dst, natEval,
      rT, rS, rQ, rD, rRem, rDen, rTmp, rOne, rTwo, rA, rB, Function.update,
      RV, CleanRAMDecode.regVal, hD', hM', hA', hB'] using hv' rTwo
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (t.get rT).val = _
    simpa [CleanRAMDecode.regVal, seriesPair] using hT
  · change (t.get rS).val = _
    simpa [CleanRAMDecode.regVal, seriesPair] using hS
  · change (t.get rQ).val = _
    simpa [CleanRAMDecode.regVal] using hQ
  · change (t.get rD).val = _
    simpa [CleanRAMDecode.regVal] using hDv
  · change (t.get rRem).val = _
    simpa [CleanRAMDecode.regVal] using hRem
  · change (t.get rDen).val = _
    simpa [CleanRAMDecode.regVal] using hDen
  · change (t.get rOne).val = _
    simpa [CleanRAMDecode.regVal] using hOne
  · change (t.get rTwo).val = _
    simpa [CleanRAMDecode.regVal] using hTwo

/-- The actual ratioFixed initialization followed by the verified
seriesPair loop computes `ratioFixed D M a b` in the `rS` register. -/
theorem ratioFixedCode_correct {w D M a b : ℕ} {s : State w}
    (hIn : InputInv D M a b s)
    (hF : RatioFits w D M a b)
    (hLoop : ∀ k < M,
      Fits w D (D * a / (a + 2 * b)) (D * a ^ 2 / (a + 2 * b) ^ 2) M k) :
    ∃ t, Runs ratioFixedCode s t (1 + (2 * setup.length + 1) + (16 * M + 1)) ∧
      RV t rS = ratioFixed D M a b ∧ t.mem = s.mem ∧ t.bits = s.bits := by
  obtain ⟨s1, hRun1, hInv1, _hMem1, _hBits1⟩ := setup_runs hIn hF
  obtain ⟨t, hRun2, _hT, hSres⟩ := seriesPairLoop_runs (s := s1) hInv1 hLoop
  have hseq : Runs ratioFixedCode s t (1 + (2 * setup.length + 1) + (16 * M + 1)) := by
    simpa [ratioFixedCode] using (Runs.seq hRun1 hRun2)
  refine ⟨t, hseq, ?_, ratioFixedCode_preserves hseq⟩
  change (t.get rS).val = _
  simpa [ratioFixed, seriesPair_spec, CleanLogLoopRAM.regVal, regVal] using hSres

/-- The actual ratioFixed scale factors are bounded by `D`. -/
theorem z_le_D (D a b : ℕ) : D * a / (a + 2 * b) ≤ D := by
  have h : D * a ≤ D * (a + 2 * b) := Nat.mul_le_mul_left D (by omega)
  exact Nat.div_le_of_le_mul (m := D * a) (k := a + 2 * b) (n := D)
    (by simpa [mul_comm] using h)

theorem q_le_D (D a b : ℕ) : D * a ^ 2 / (a + 2 * b) ^ 2 ≤ D := by
  have h : D * a ^ 2 ≤ D * (a + 2 * b) ^ 2 :=
    Nat.mul_le_mul_left D (Nat.pow_le_pow_left (by omega) 2)
  exact Nat.div_le_of_le_mul (m := D * a ^ 2) (k := (a + 2 * b) ^ 2) (n := D)
    (by simpa [mul_comm] using h)

/-- The series loop fits for the actual ratioFixed arguments once the
ratio-scale hypotheses hold; `z ≤ D` and `q ≤ D` are derived, not assumed. -/
theorem ratioFixed_fits {w D M a b : ℕ} (hF : RatioFits w D M a b) :
    ∀ k < M, Fits w D (D * a / (a + 2 * b)) (D * a ^ 2 / (a + 2 * b) ^ 2) M k := by
  intro k hk
  have hMw : M < 2 ^ w := by have := hF.M_lt; omega
  refine fits_of_width hk (z_le_D D a b) (q_le_D D a b) hF.twoD_lt hF.sum_lt ?_ (by omega) hF.M_lt
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (q_le_D D a b)) hF.DD_lt

theorem ratioFixed_fits_of_bounds {w D M a b : ℕ}
    (h2 : 2 < 2 ^ w)
    (hbb : b + b < 2 ^ w)
    (haden : a + 2 * b < 2 ^ w)
    (hda : D * a < 2 ^ w)
    (haa : a * a < 2 ^ w)
    (hden2 : (a + 2 * b) * (a + 2 * b) < 2 ^ w)
    (hdaa : D * (a * a) < 2 ^ w)
    (h2D : 2 * D < 2 ^ w)
    (hSum : 2 * D * M + 2 * D < 2 ^ w)
    (hDD : D * D < 2 ^ w)
    (hM : 2 * M + 1 < 2 ^ w) :
    RatioFits w D M a b ∧
      (∀ k < M, Fits w D (D * a / (a + 2 * b)) (D * a ^ 2 / (a + 2 * b) ^ 2) M k) := by
  have hF : RatioFits w D M a b := ⟨h2, hbb, haden, hda, haa, hden2, hdaa, h2D, hSum, hDD, hM⟩
  exact ⟨hF, ratioFixed_fits hF⟩

/-- End-to-end ratioFixed RAM theorem from explicit width bounds.
This is the composed operational refinement: initialization computes
`z,q,denominator,constants`, then the verified series loop computes the
actual `ratioFixed` result. -/
theorem ratioFixedCode_correct_of_bounds {w D M a b : ℕ} {s : State w}
    (hIn : InputInv D M a b s)
    (h2 : 2 < 2 ^ w)
    (hbb : b + b < 2 ^ w)
    (haden : a + 2 * b < 2 ^ w)
    (hda : D * a < 2 ^ w)
    (haa : a * a < 2 ^ w)
    (hden2 : (a + 2 * b) * (a + 2 * b) < 2 ^ w)
    (hdaa : D * (a * a) < 2 ^ w)
    (h2D : 2 * D < 2 ^ w)
    (hSum : 2 * D * M + 2 * D < 2 ^ w)
    (hDD : D * D < 2 ^ w)
    (hM : 2 * M + 1 < 2 ^ w) :
    ∃ t, Runs ratioFixedCode s t (1 + (2 * setup.length + 1) + (16 * M + 1)) ∧
      RV t rS = ratioFixed D M a b ∧ t.mem = s.mem ∧ t.bits = s.bits := by
  obtain ⟨hF, hLoop⟩ := ratioFixed_fits_of_bounds h2 hbb haden hda haa hden2 hdaa h2D hSum hDD hM
  exact ratioFixedCode_correct hIn hF hLoop

/-- Main width-form theorem: inputs plus `RatioFits` alone. -/
theorem ratioFixedCode_correct_width {w D M a b : ℕ} {s : State w}
    (hIn : InputInv D M a b s) (hF : RatioFits w D M a b) :
    ∃ t, Runs ratioFixedCode s t (1 + (2 * setup.length + 1) + (16 * M + 1)) ∧
      RV t rS = ratioFixed D M a b ∧ t.mem = s.mem ∧ t.bits = s.bits :=
  ratioFixedCode_correct hIn hF (ratioFixed_fits hF)


/-- Concrete satisfiability of `RatioFits`: if `D, M, a, b` fit in `t`
bits and the word is wider than `3*t+4`, every bounded-word hypothesis
holds. -/
theorem ratioFits_of_le_pow {w t D M a b : ℕ}
    (hD : D ≤ 2 ^ t) (hM : M ≤ 2 ^ t) (ha : a ≤ 2 ^ t) (hb : b ≤ 2 ^ t)
    (hw : 3 * t + 4 < w) : RatioFits w D M a b := by
  have ht : 0 < 2 ^ t := by positivity
  have hbig : 2 ^ (3 * t + 4) < 2 ^ w := Nat.pow_lt_pow_right (by decide) hw
  -- generic bound: anything at most 2^(3*t+4) is below 2^w
  have mono : ∀ e ≤ 3 * t + 4, 2 ^ e ≤ 2 ^ (3 * t + 4) := fun e he =>
    Nat.pow_le_pow_right (by decide) he
  have h2t : ∀ e, e ≤ 3 * t + 4 → (2:ℕ) ^ e < 2 ^ w := fun e he =>
    lt_of_le_of_lt (mono e he) hbig
  have hp1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
  have hp2 : 2 ^ (t + 2) = 4 * 2 ^ t := by rw [pow_add]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : 2 < 2 ^ (3 * t + 4) := by
      have := Nat.lt_two_pow_self (n := 3 * t + 4); omega
    exact lt_trans h hbig
  · have h : b + b ≤ 2 ^ (t + 1) := by rw [hp1]; nlinarith
    exact lt_of_le_of_lt (h.trans (mono _ (by omega))) hbig
  · have h3 : a + 2 * b ≤ 3 * 2 ^ t := by nlinarith
    have h : a + 2 * b < 2 ^ (t + 2) := by rw [hp2]; nlinarith
    exact lt_of_lt_of_le h (le_trans (mono _ (by omega)) (le_of_lt hbig))
  · have h : D * a ≤ 2 ^ (2 * t) := by
      rw [show 2 * t = t + t by ring, pow_add]
      exact Nat.mul_le_mul hD ha
    exact lt_of_le_of_lt (h.trans (mono _ (by omega))) hbig
  · have h : a * a ≤ 2 ^ (2 * t) := by
      rw [show 2 * t = t + t by ring, pow_add]
      exact Nat.mul_le_mul ha ha
    exact lt_of_le_of_lt (h.trans (mono _ (by omega))) hbig
  · have h : a + 2 * b < 2 ^ (t + 2) := by
      rw [hp2]
      nlinarith
    have hB : 0 < 2 ^ (t + 2) := by positivity
    have hsq : (a + 2 * b) * (a + 2 * b) < (2 ^ (t + 2)) * (2 ^ (t + 2)) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_of_lt h))
        (Nat.mul_lt_mul_of_pos_right h hB)
    have he : (2 ^ (t + 2)) * (2 ^ (t + 2)) = 2 ^ (2 * t + 4) := by
      rw [← pow_add]
      congr 1
      omega
    rw [he] at hsq
    exact lt_of_lt_of_le hsq (le_trans (mono _ (by omega)) (le_of_lt hbig))
  · have haa : a * a ≤ 2 ^ (2 * t) := by
      rw [show 2 * t = t + t by ring, pow_add]
      exact Nat.mul_le_mul ha ha
    have h : D * (a * a) ≤ 2 ^ (3 * t) := by
      calc D * (a * a) ≤ 2 ^ t * 2 ^ (2 * t) := Nat.mul_le_mul hD haa
        _ = 2 ^ (3 * t) := by rw [← pow_add]; congr 1; ring
    exact lt_of_le_of_lt (h.trans (mono _ (by omega))) hbig
  · have h : 2 * D ≤ 2 ^ (t + 1) := by rw [hp1]; nlinarith
    exact lt_of_le_of_lt (h.trans (mono _ (by omega))) hbig
  · have hDM : 2 * D * M ≤ 2 ^ (2 * t + 1) := by
      have h : D * M ≤ 2 ^ (2 * t) := by
        rw [show 2 * t = t + t by ring, pow_add]
        exact Nat.mul_le_mul hD hM
      have he : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by rw [pow_succ]; ring
      rw [he]
      nlinarith
    have h2D : 2 * D ≤ 2 ^ (t + 1) := by rw [hp1]; nlinarith
    have hsum : 2 * D * M + 2 * D ≤ 2 ^ (2 * t + 1) + 2 ^ (t + 1) :=
      add_le_add hDM h2D
    have hstep : 2 ^ (2 * t + 1) + 2 ^ (t + 1) ≤ 2 ^ (2 * t + 2) := by
      have hle : 2 ^ (t + 1) ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have he : 2 ^ (2 * t + 1) + 2 ^ (2 * t + 1) = 2 ^ (2 * t + 2) := by
        rw [show 2 * t + 2 = (2 * t + 1) + 1 by ring, pow_succ]
        ring
      omega
    exact lt_of_le_of_lt (hsum.trans (hstep.trans (mono _ (by omega)))) hbig
  · have h : D * D ≤ 2 ^ (2 * t) := by
      rw [show 2 * t = t + t by ring, pow_add]
      exact Nat.mul_le_mul hD hD
    exact lt_of_le_of_lt (h.trans (mono _ (by omega))) hbig
  · have h : 2 * M + 1 < 2 ^ (t + 2) := by
      rw [hp2]
      nlinarith
    exact lt_of_lt_of_le h (le_trans (mono _ (by omega)) (le_of_lt hbig))

#print axioms ratioFixedCode_correct
#print axioms ratioFixedCode_correct_of_bounds
#print axioms ratioFixedCode_correct_width
#print axioms ratioFixedCode_preserves
#print axioms ratioFits_of_le_pow

end AssemblyP1.CleanLogRatioRAM
