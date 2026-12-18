import AssemblyP1.Noisy5BLGuardRAM14

/-!
# Kernel-checked instance for the q24 review (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Companion to `docs/research/lean-506-guard-q24-review-506.md`.  It builds
one concrete state and inhabits every hypothesis of `fhatCntDStage_runs`,
the main composed `Runs` endpoint (counting, `fhatInt` and numerator), so
those hypotheses are not vacuous:

* `(n, L) = (220000000, 2)` and `u = 7`; the outer gate
  `10^7 * 2 * (7 + 1 + 3) = 220000000 = n` is exactly saturated (the same
  scale as the q21/q22/q23 review instances), and
  `width 220000000 2 = 576`;
* the reads and the candidate genome are the constant all-zero words, so
  the flat input regions hold with the zero memory `mem := fun _ => 0`;
* the register file holds `L = 2`, `1`, `2`, `58`, the genome base
  `gb = 0`, the read base `rb = 2`, the window start `p = 0`, `n`, and the
  prepared constant `B2 = 2 * 56^(L-1) = 112`.

No large `Finset` card and no `List.ofFn` is evaluated: `countSmall`,
`linD`, `nodeWindow` and the read function stay symbolic in the
conclusion, and only the small register words are unfolded.  This file is
not imported by the library; check it with `lake env lean <this file>`.
-/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option exponentiation.threshold 1000

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM14 (rB2 rdD rC cntCode dCode fhatCntDStage_runs)
open AssemblyP1.Noisy5BLGuardRAM13 (rC58 rRb rN rL rOne rTwo rGb rP WinIn fhatCode
  FhFits fhFits_of_gate)
open AssemblyP1.Noisy5BLGuardRAM12 (linD)
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardRAM (ReadsFlat)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardPsi (gate ceilLog2)
open AssemblyP1.Noisy5BLGuardQ7 (Kmer countSmall)
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.CleanScoreWidth
open AssemblyP1.CleanTableCost
open AssemblyP1.ResearchQuestions
open AssemblyP1.OrientedRigidity (nodeWindow)

namespace Q24Instance

/-- The concrete number of reads. -/
def N : ℕ := 220000000

/-- The concrete read length. -/
def LL : ℕ := 2

/-- The threshold exponent; the gate is exactly saturated at `u = 7`. -/
def U : ℕ := 7

/-- The candidate genome (all zero). -/
def G : DNARead LL := fun _ => 0

/-- The reads (all zero). -/
def R : Fin N → DNARead LL := fun _ _ => 0

/-- The prepared constant `B2 = 2 * 56^(L-1)` at `L = 2`. -/
def B2 : ℕ := 112

theorem hL0 : 0 < LL := by unfold LL; norm_num

theorem hL2 : 2 ≤ LL := by unfold LL; norm_num

theorem hN : 0 < N := by unfold N; norm_num

theorem hU3 : 3 ≤ U := by unfold U; norm_num

theorem h17 : LL ≤ 17 := by unfold LL; norm_num

/-- The outer gate is exactly saturated at `(L, u, n) = (2, 7, 220000000)`. -/
theorem hgate : gate LL U N = true := by
  unfold gate ceilLog2 N LL U
  decide

theorem gateFacts :
    35 ≤ W N LL ∧ 0 < N ∧ N ≤ Pw N LL ∧ LL ≤ Pw N LL ∧ N * LL ≤ Pw N LL ∧
      U ≤ Pw N LL ∧ (2 : ℕ) ^ 35 ≤ Pw N LL :=
  gate_facts hgate hL2 hU3

/-- `width 220000000 2 = 576 = 16 * 36`. -/
theorem width_eq : width N LL = 576 := by
  unfold width W N LL wordBits
  decide

/-- The word bound at exponent one. -/
theorem pw_lt_width : Pw N LL < 2 ^ width N LL := by
  simpa using pw_pow_lt_width (n := N) (L := LL) (a := 1) (by norm_num)
    (by have h := gateFacts.1; omega : 1 ≤ W N LL)

/-- Any `x < 2^35` fits in a word (the gate gives `2^35 <= Pw`). -/
theorem lt_width_of_lt_35 {x : ℕ} (hx : x < 2 ^ 35) : x < 2 ^ width N LL :=
  lt_of_lt_of_le hx (le_of_lt (lt_of_le_of_lt gateFacts.2.2.2.2.2.2 pw_lt_width))

/-- The word fits, derived from the gate exactly as the module does. -/
theorem fits : FhFits N LL := fhFits_of_gate hgate hL2 hU3 h17

/-- The concrete window start. -/
def P : ℕ := 0

theorem hp : P < LL := by unfold P LL; norm_num

/-- The candidate window at the start `p = 0`. -/
def Wv : Kmer LL := nodeWindow hL0 G ⟨P, hp⟩

/-- The register file: only the registers named in `WinIn`, `CntIn` and the
base facts are nonzero. -/
def regWord (k : ℕ) : ℕ :=
  if k = rL.val then LL
  else if k = rOne.val then 1
  else if k = rTwo.val then 2
  else if k = rC58.val then 58
  else if k = rGb.val then 0
  else if k = rP.val then P
  else if k = rN.val then N
  else if k = rRb.val then 2
  else if k = rB2.val then B2
  else 0

/-- The concrete state: the register file above and the zero memory (both
flat regions are all-zero). -/
def st : State (width N LL) :=
  { regs := fun q => encode (width N LL) (regWord q.val)
    mem := fun _ => 0
    bits := [] }

theorem regVal_st (r : Reg) (k : ℕ) (hk : r.val = k)
    (hb : regWord k < 2 ^ width N LL) : regVal st r = regWord k := by
  show (encode (width N LL) (regWord r.val)).val = regWord k
  rw [hk]
  exact encode_exact _ _ hb

theorem hLr : regVal st rL = LL :=
  regVal_st rL (rL.val) rfl (by
    show LL < 2 ^ width N LL
    exact lt_width_of_lt_35 (by unfold LL; norm_num))

theorem hOne : regVal st rOne = 1 :=
  regVal_st rOne (rOne.val) rfl (by
    show (1 : ℕ) < 2 ^ width N LL
    exact lt_width_of_lt_35 (by norm_num))

theorem hTwo : regVal st rTwo = 2 :=
  regVal_st rTwo (rTwo.val) rfl (by
    show (2 : ℕ) < 2 ^ width N LL
    exact lt_width_of_lt_35 (by norm_num))

theorem hC58 : regVal st rC58 = 58 :=
  regVal_st rC58 (rC58.val) rfl (by
    show (58 : ℕ) < 2 ^ width N LL
    exact lt_width_of_lt_35 (by norm_num))

theorem hGb : regVal st rGb = 0 :=
  regVal_st rGb (rGb.val) rfl (by
    show (0 : ℕ) < 2 ^ width N LL
    exact lt_width_of_lt_35 (by norm_num))

theorem hPr : regVal st rP = P :=
  regVal_st rP (rP.val) rfl (by
    show P < 2 ^ width N LL
    exact lt_width_of_lt_35 (by unfold P; norm_num))

theorem hNr : regVal st rN = N :=
  regVal_st rN (rN.val) rfl (lt_of_le_of_lt gateFacts.2.2.1 pw_lt_width)

theorem hRb : regVal st rRb = 2 :=
  regVal_st rRb (rRb.val) rfl (by
    show (2 : ℕ) < 2 ^ width N LL
    exact lt_width_of_lt_35 (by norm_num))

theorem hB2r : regVal st rB2 = B2 :=
  regVal_st rB2 (rB2.val) rfl (by
    show B2 < 2 ^ width N LL
    exact lt_width_of_lt_35 (by unfold B2; norm_num))

/-- The prepared constant is `2 * 56^(L-1)` at `L = 2`. -/
theorem hB2def : B2 = 2 * 56 ^ (LL - 1) := by
  unfold B2 LL
  norm_num

theorem hReads : ReadsFlat st 2 R := by
  intro i j
  show (0 : Word (width N LL)) = encode (width N LL) ((R i j).val)
  have h : R i j = 0 := rfl
  rw [h]
  rfl

theorem hGenome : GenomeFlat st 0 G := by
  intro j
  show (0 : Word (width N LL)) = encode (width N LL) (G j).val
  have h : G j = 0 := rfl
  rw [h]
  rfl

theorem hGenW : 0 + LL ≤ 2 ^ width N LL := by
  have h := fits.h4
  unfold LL at h ⊢
  omega

theorem hReadW : 2 + N * LL + LL < 2 ^ width N LL := by
  have h := fits.hacc
  unfold LL at h ⊢
  omega

/-- The static input facts. -/
theorem hCtx : WinIn st LL N G R 2 0 :=
  ⟨hLr, hOne, hTwo, hC58, hGb, hReads, hGenome⟩

/-- The hypotheses of `fhatCntDStage_runs` all hold at the concrete state. -/
theorem allHypotheses :
    2 ≤ LL ∧ 0 < N ∧ gate LL U N = true ∧ 3 ≤ U ∧ LL ≤ 17 ∧
      P < LL ∧ Wv = nodeWindow hL0 G ⟨P, hp⟩ ∧
      0 + LL ≤ 2 ^ width N LL ∧ 2 + N * LL + LL < 2 ^ width N LL ∧
      WinIn st LL N G R 2 0 ∧ regVal st rP = P ∧ regVal st rN = N ∧
      regVal st rRb = 2 ∧ regVal st rB2 = B2 ∧ B2 = 2 * 56 ^ (LL - 1) :=
  ⟨hL2, hN, hgate, hU3, h17, hp, (by
      show Wv = nodeWindow (by exact hL0 : 0 < LL) G ⟨P, hp⟩
      rfl), hGenW, hReadW, hCtx, hPr, hNr, hRb, hB2r, hB2def⟩

/-- The main composed endpoint applied at the concrete state: the composed
program runs in `24 L^2 + 4 L + 9 + (N (56 L + 22) + 11) + 19` steps and
leaves the multiplicity and the absolute numerator. -/
theorem fhatCntDStage_conclusion :
    ∃ t K, Runs (cntCode.seq (fhatCode.seq (block dCode))) st t K ∧
      K = (24 * LL * LL + 4 * LL + 9) + (N * (56 * LL + 22) + 11) + 17 + 2 ∧
      regVal t rC = countSmall hL0 G (nodeWindow hL0 G ⟨P, hp⟩) ∧
      regVal t rdD = linD hN hL0 hL2 G Wv R :=
  fhatCntDStage_runs st hL2 G R Wv 2 0 P hN hgate hU3 h17 hp (by
      show Wv = nodeWindow (by exact hL0 : 0 < LL) G ⟨P, hp⟩
      rfl) hGenW hReadW hCtx hPr hNr hRb B2 hB2r hB2def

end Q24Instance

open Q24Instance in
#print axioms Q24Instance.fhatCntDStage_conclusion
