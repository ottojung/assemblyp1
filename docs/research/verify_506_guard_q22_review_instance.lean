import AssemblyP1.Noisy5BLGuardRAM12

/-!
# Kernel-checked instance for the q22 review (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Companion to `docs/research/lean-506-guard-q22-review-506.md`.  It builds
concrete states and inhabits every hypothesis of `linCmp_runs`,
`bsmallCode_runs` and `tauNumStage_runs`, so those hypotheses are not
vacuous:

* `(n, L) = (220000000, 2)` and `u = 7`; the outer gate
  `10^7 * 2 * (7 + 1 + 3) = 220000000 = n` is exactly saturated (as in the
  q21 review instance), and `width 220000000 2 = 576`;
* for `linCmp_runs` the state holds the four words `d = linD`,
  `L n = 440000000`, `t = linT` and `den = linDen` in the four registers of
  the q20 comparison block; each fits in a word because `smallFit` bounds
  it by a power of `Pw` and `Pw ^ a < 2 ^ width` for `a < 16`;
* for `tauNumStage_runs` the state holds the multiplicity `countSmall`,
  the constant `1`, the exponent `u` and the computed `Bsmall`;
* for `bsmallCode_runs` a small concrete state at word width `3` holds
  `c = 1` and `L = 2`, so `x = 4` and the whole stage is the numeral cost
  `10 * clog 2 4 + 19 = 39`.

No large `Finset` card and no `List.ofFn` is evaluated: `linD`, `linT`,
`linDen`, `countSmall` and `Bsmall` are kept symbolic in the register file
and only bounded, never unfolded.  This file is not imported by the
library; check it with `lake env lean <this file>`.
-/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option exponentiation.threshold 1000

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM12
open AssemblyP1.Noisy5BLGuardRAM7 (rD rN rT rDen rBit bndCmp)
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLGuardQ7
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.CleanScoreWidth
open AssemblyP1.CleanTableCost
open AssemblyP1.ResearchQuestions

namespace Q22Instance

/-- The concrete number of reads. -/
def N : ℕ := 220000000

/-- The concrete read length. -/
def LL : ℕ := 2

/-- The threshold exponent; the gate is exactly saturated at `u = 7`. -/
def U : ℕ := 7

/-- The candidate genome (all zero). -/
def G : DNARead LL := fun _ => 0

/-- A support word (all zero). -/
def Wm : Kmer LL := fun _ => 0

/-- The reads (all zero). -/
def R : Fin N → DNARead LL := fun _ _ => 0

theorem hL0 : 0 < LL := by unfold LL; norm_num

theorem hL2 : 2 ≤ LL := by unfold LL; norm_num

theorem hN : 0 < N := by unfold N; norm_num

theorem hU3 : 3 ≤ U := by unfold U; norm_num

theorem h17 : LL ≤ 17 := by unfold LL; norm_num

/-- The outer gate is exactly saturated at `(L, u, n) = (2, 7, 220000000)`. -/
theorem hgate : gate LL U N = true := by
  unfold gate ceilLog2 N LL U
  decide

/-- `width 220000000 2 = 576 = 16 * 36`. -/
theorem width_eq : width N LL = 576 := by
  unfold width W N LL wordBits
  decide

theorem gateFacts :
    35 ≤ W N LL ∧ 0 < N ∧ N ≤ Pw N LL ∧ LL ≤ Pw N LL ∧ N * LL ≤ Pw N LL ∧
      U ≤ Pw N LL ∧ (2 : ℕ) ^ 35 ≤ Pw N LL :=
  gate_facts hgate hL2 hU3

theorem W_one : 1 ≤ W N LL := by
  have h := gateFacts.1
  omega

/-- The word bound at exponent one. -/
theorem pw_lt_width : Pw N LL < 2 ^ width N LL := by
  simpa using pw_pow_lt_width (n := N) (L := LL) (a := 1) (by norm_num) W_one

/-- Any `x < 2^35` fits in a word (the gate gives `2^35 <= Pw`). -/
theorem lt_width_of_lt_35 {x : ℕ} (hx : x < 2 ^ 35) : x < 2 ^ width N LL := by
  have h35 : (2 : ℕ) ^ 35 ≤ Pw N LL := gateFacts.2.2.2.2.2.2
  exact lt_of_lt_of_le hx (le_of_lt (lt_of_le_of_lt h35 pw_lt_width))

/-! ## 1. `linCmp_runs`: the four prepared words -/

/-- The register file of the comparison instance. -/
def regWordCmp (k : ℕ) : ℕ :=
  if k = 0 then LL * N
  else if k = 1 then LL
  else if k = 4 then linD hN hL0 hL2 G Wm R
  else if k = 5 then linT hN hL0 U G Wm
  else if k = 6 then linDen hN hL0 hL2 G Wm R
  else 0

/-- The comparison state. -/
def stCmp : State (width N LL) :=
  { regs := fun q => encode (width N LL) (regWordCmp q.val)
    mem := fun _ => 0
    bits := [] }

theorem regVal_stCmp (r : Reg) (k : ℕ) (hk : r.val = k)
    (hb : regWordCmp k < 2 ^ width N LL) : regVal stCmp r = regWordCmp k := by
  show (encode (width N LL) (regWordCmp r.val)).val = regWordCmp k
  rw [hk]
  exact encode_exact _ _ hb

theorem linD_fits : linD hN hL0 hL2 G Wm R < 2 ^ width N LL :=
  lt_of_le_of_lt (smallFit hgate hL2 hU3 hN hL0 h17 G Wm R).1
    (by simpa using pw_pow_lt_width (n := N) (L := LL) (a := 6) (by norm_num) W_one)

theorem linT_fits : linT hN hL0 U G Wm < 2 ^ width N LL :=
  lt_of_le_of_lt (smallFit hgate hL2 hU3 hN hL0 h17 G Wm R).2.2.1
    (by simpa using pw_pow_lt_width (n := N) (L := LL) (a := 7) (by norm_num) W_one)

theorem linDen_fits : linDen hN hL0 hL2 G Wm R < 2 ^ width N LL :=
  lt_of_le_of_lt (smallFit hgate hL2 hU3 hN hL0 h17 G Wm R).2.1
    (by simpa using pw_pow_lt_width (n := N) (L := LL) (a := 4) (by norm_num) W_one)

theorem LN_fits : LL * N < 2 ^ width N LL := by
  have h : N * LL ≤ Pw N LL := gateFacts.2.2.2.2.1
  rw [Nat.mul_comm]
  exact lt_of_le_of_lt h pw_lt_width

theorem hD : regVal stCmp rD = linD hN hL0 hL2 G Wm R :=
  regVal_stCmp rD 4 rfl linD_fits

theorem hNr : regVal stCmp rN = LL * N :=
  regVal_stCmp rN 0 rfl LN_fits

theorem hTr : regVal stCmp rT = linT hN hL0 U G Wm :=
  regVal_stCmp rT 5 rfl linT_fits

theorem hDenr : regVal stCmp rDen = linDen hN hL0 hL2 G Wm R :=
  regVal_stCmp rDen 6 rfl linDen_fits

/-- Every hypothesis of `linCmp_runs` holds, so the comparison block runs in
`15` steps and leaves the `smallOK` bit. -/
theorem linCmp_conclusion :
    ∃ t, Runs (block bndCmp) stCmp t 15 ∧
      regVal t rBit = (if smallOK hN hL0 hL2 U G Wm R then 1 else 0) :=
  linCmp_runs stCmp hgate hL2 hU3 hN h17 G Wm R hD hNr hTr hDenr

/-! ## 2. `tauNumStage_runs`: the threshold numerator -/

/-- The register file of the threshold instance. -/
def regWordTau (k : ℕ) : ℕ :=
  if k = 2 then U
  else if k = 4 then 1
  else if k = 14 then Bsmall hL0 G Wm
  else if k = 23 then countSmall hL0 G Wm
  else 0

/-- The threshold state. -/
def stTau : State (width N LL) :=
  { regs := fun q => encode (width N LL) (regWordTau q.val)
    mem := fun _ => 0
    bits := [] }

theorem regVal_stTau (r : Reg) (k : ℕ) (hk : r.val = k)
    (hb : regWordTau k < 2 ^ width N LL) : regVal stTau r = regWordTau k := by
  show (encode (width N LL) (regWordTau r.val)).val = regWordTau k
  rw [hk]
  exact encode_exact _ _ hb

theorem Bsmall_fits : Bsmall hL0 G Wm < 2 ^ width N LL := by
  have h : Bsmall hL0 G Wm ≤ 3 * LL + 3 := Bsmall_le hL0 G Wm
  have h9 : 3 * LL + 3 = 9 := by unfold LL; norm_num
  rw [h9] at h
  exact lt_width_of_lt_35 (by omega)

theorem countSmall_fits : countSmall hL0 G Wm < 2 ^ width N LL := by
  have h : countSmall hL0 G Wm ≤ 2 :=
    le_trans (countSmall_le hL0 G Wm) (by unfold LL; norm_num)
  exact lt_width_of_lt_35 (by omega)

theorem hCnt : regVal stTau tCnt = countSmall hL0 G Wm :=
  regVal_stTau tCnt 23 rfl countSmall_fits

theorem hOne : regVal stTau tOne = 1 :=
  regVal_stTau tOne 4 rfl (by
    show (1 : ℕ) < 2 ^ width N LL
    exact lt_width_of_lt_35 (by norm_num))

theorem hU : regVal stTau tU = U :=
  regVal_stTau tU 2 rfl (by
    show U < 2 ^ width N LL
    exact lt_width_of_lt_35 (by unfold U; norm_num))

theorem hB : regVal stTau tB = Bsmall hL0 G Wm :=
  regVal_stTau tB 14 rfl Bsmall_fits

/-- Every hypothesis of `tauNumStage_runs` holds, so the numerator block
runs in `11` steps and leaves `tauLinSq.num`. -/
theorem tauNum_conclusion :
    ∃ t, Runs (block tauNumPrep) stTau t 11 ∧
      regVal t tT = (tauLinSq hN hL0 U G Wm).num :=
  tauNumStage_runs stTau hgate hL2 hU3 hN h17 G Wm hCnt hOne hU hB

/-! ## 3. `bsmallCode_runs`: a concrete small word -/

/-- The register file of the `B_w` instance at word width `3`: `L = 2` in
`bL` and `c = 1` in `bCnt`. -/
def regWordB (k : ℕ) : ℕ :=
  if k = 1 then 2 else if k = 23 then 1 else 0

/-- The `B_w` state at word width `3`. -/
def stB : State 3 :=
  { regs := fun q => encode 3 (regWordB q.val)
    mem := fun _ => 0
    bits := [] }

theorem regVal_stB (r : Reg) (k : ℕ) (hk : r.val = k) (hb : regWordB k < 2 ^ 3) :
    regVal stB r = regWordB k := by
  show (encode 3 (regWordB r.val)).val = regWordB k
  rw [hk]
  exact encode_exact _ _ hb

theorem hBL : regVal stB bL = 2 :=
  regVal_stB bL 1 rfl (by unfold regWordB; norm_num)

theorem hBCnt : regVal stB bCnt = 1 :=
  regVal_stB bCnt 23 rfl (by unfold regWordB; norm_num)

/-- Every hypothesis of `bsmallCode_runs` holds at `c = 1`, `L = 2`, so the
stage runs in `10 * clog 2 4 + 19 = 39` steps and leaves `B_w = 2`. -/
theorem bsmall_conclusion :
    ∃ t K, Runs bsmallCode stB t K ∧
      regVal t bC = Nat.clog 2 ((2 * 2 + 1 - 1) / 1) ∧
      K = 10 * Nat.clog 2 ((2 * 2 + 1 - 1) / 1) + 19 :=
  bsmallCode_runs stB (c := 1) (L := 2) (by norm_num) (by norm_num) hBCnt hBL
    (by norm_num) (by norm_num)

/-- The concrete value of the `B_w` instance: `x = 4`, `clog 2 4 = 2`, so
the stage costs `39` and leaves `2`. -/
theorem bsmall_cost : ∃ t, Runs bsmallCode stB t 39 ∧ regVal t bC = 2 := by
  obtain ⟨t, K, hrun, hC, hK⟩ := bsmall_conclusion
  have hclog : Nat.clog 2 ((2 * 2 + 1 - 1) / 1) = 2 := by decide
  refine ⟨t, ?_, ?_⟩
  · rw [hK, hclog] at hrun
    exact hrun
  · rw [hC, hclog]

end Q22Instance

open Q22Instance in
#print axioms Q22Instance.linCmp_conclusion
open Q22Instance in
#print axioms Q22Instance.tauNum_conclusion
open Q22Instance in
#print axioms Q22Instance.bsmall_conclusion
open Q22Instance in
#print axioms Q22Instance.bsmall_cost
