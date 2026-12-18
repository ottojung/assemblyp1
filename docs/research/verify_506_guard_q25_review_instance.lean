import AssemblyP1.Noisy5BLGuardRAM15

/-!
# Kernel-checked instance for the q25 review (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Companion to `docs/research/lean-506-guard-q25-review-506.md`.  It builds
one concrete state and inhabits every hypothesis of `supQ24_runs`, the
reload-plus-q24 composed `Runs` endpoint, so those hypotheses are not
vacuous:

* `(n, L) = (220000000, 2)` and `u = 7`; the gate
  `10^7 * 2 * (7 + 1 + 3) = 220000000 = n` is exactly saturated (the same
  scale as the q21/q22/q23/q24 review instances), and
  `width 220000000 2 = 576`;
* the reads and the candidate genome are the constant all-zero words;
* the scratch memory holds `n, u, B2, rb, gb, ok` at the addresses
  `0..5` (`B2 = 2 * 56^(L-1) = 112`, `rb = gb = 8`, `ok = 1`), and every
  other address is zero, so the flat read and genome regions hold;
* the register file holds `L = 2`, `n = 220000000`, the window start
  `p = 0` and the prepared constant `B2 = 112`;
* the loop invariant is at `i = 0` with `ok = 1`: the accumulated bit is
  the (vacuous) conjunction over no starts, which is why `smallOK` is
  never evaluated here.

No large `Finset` card and no `List.ofFn` is evaluated: `countSmall`,
`linD`, `nodeWindow`, `smallOK` and the read function stay symbolic in
the conclusion, and only the small register words and the scratch cells
are unfolded.  This file is not imported by the library; check it with
`lake env lean <this file>`.
-/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option exponentiation.threshold 1000

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM15
open AssemblyP1.Noisy5BLGuardRAM (ReadsFlat)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardPsi (gate ceilLog2)
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.CleanScoreWidth
open AssemblyP1.CleanTableCost
open AssemblyP1.ResearchQuestions
open AssemblyP1.OrientedRigidity (nodeWindow)
open AssemblyP1.Noisy5BLGuardQ7 (countSmall)

namespace Q25Instance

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

/-- The read-region base. -/
def RB : ℕ := 8

/-- The genome-region base. -/
def GB : ℕ := 8

/-- The concrete window start. -/
def P : ℕ := 0

/-- The concrete accumulated `smallLinOK` bit. -/
def OK : ℕ := 1

theorem hL0 : 0 < LL := by unfold LL; norm_num

theorem hL2 : 2 ≤ LL := by unfold LL; norm_num

theorem hN : 0 < N := by unfold N; norm_num

theorem hU3 : 3 ≤ U := by unfold U; norm_num

theorem h17 : LL ≤ 17 := by unfold LL; norm_num

theorem hP : P < LL := by unfold P LL; norm_num

theorem hB2def : B2 = 2 * 56 ^ (LL - 1) := by unfold B2 LL; norm_num

/-- The gate is exactly saturated at `(L, u, n) = (2, 7, 220000000)`. -/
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

/-! ## The concrete state -/

/-- The scratch memory contents at the addresses `0..5`; every other
address is zero. -/
def scratch (k : ℕ) : ℕ :=
  if k = 0 then N
  else if k = 1 then U
  else if k = 2 then B2
  else if k = 3 then RB
  else if k = 4 then GB
  else if k = 5 then OK
  else 0

theorem scratch_lt_width (k : ℕ) : scratch k < 2 ^ width N LL := by
  unfold scratch
  split_ifs
  · exact lt_of_le_of_lt gateFacts.2.2.1 pw_lt_width
  · exact lt_of_le_of_lt gateFacts.2.2.2.2.2.1 pw_lt_width
  · exact lt_width_of_lt_35 (by unfold B2; norm_num)
  · exact lt_width_of_lt_35 (by unfold RB; norm_num)
  · exact lt_width_of_lt_35 (by unfold GB; norm_num)
  · exact lt_width_of_lt_35 (by unfold OK; norm_num)
  · exact lt_width_of_lt_35 (by norm_num)

/-- The register file: `L`, `n`, the window start and `B2`; all other
registers are zero. -/
def regWord (k : ℕ) : ℕ :=
  if k = sL.val then LL
  else if k = sN.val then N
  else if k = sP.val then P
  else if k = sB2.val then B2
  else 0

theorem regWord_lt_width (k : ℕ) : regWord k < 2 ^ width N LL := by
  unfold regWord
  split_ifs
  · exact lt_width_of_lt_35 (by unfold LL; norm_num)
  · exact lt_of_le_of_lt gateFacts.2.2.1 pw_lt_width
  · exact lt_width_of_lt_35 (by unfold P; norm_num)
  · exact lt_width_of_lt_35 (by unfold B2; norm_num)
  · exact lt_width_of_lt_35 (by norm_num)

/-- The concrete state: the register file above and the scratch memory
(the flat read and genome regions are all zero). -/
def st : State (width N LL) :=
  { regs := fun q => encode (width N LL) (regWord q.val)
    mem := fun x => encode (width N LL) (scratch x.val)
    bits := [] }

theorem regVal_st (r : Reg) : regVal st r = regWord r.val := by
  show (encode (width N LL) (regWord r.val)).val = regWord r.val
  exact encode_exact _ _ (regWord_lt_width _)

theorem hLr : regVal st sL = LL := by
  rw [regVal_st]
  simp [regWord]

theorem hNr : regVal st sN = N := by
  rw [regVal_st]
  simp [regWord]

theorem hPr : regVal st sP = P := by
  rw [regVal_st]
  simp [regWord]

theorem hB2r : regVal st sB2 = B2 := by
  rw [regVal_st]
  simp [regWord]

theorem memVal_st {a : ℕ} (ha : a < 2 ^ width N LL) : memVal st a = scratch a := by
  unfold memVal
  show (encode (width N LL) (scratch (encode (width N LL) a).val)).val = scratch a
  rw [show (encode (width N LL) a).val = a from encode_exact _ _ ha]
  exact encode_exact _ _ (scratch_lt_width a)

theorem hN0 : memVal st 0 = N := by
  rw [memVal_st (lt_width_of_lt_35 (by norm_num : (0 : ℕ) < 2 ^ 35))]
  rfl

theorem hU1 : memVal st 1 = U := by
  rw [memVal_st (lt_width_of_lt_35 (by norm_num : (1 : ℕ) < 2 ^ 35))]
  rfl

theorem hB22 : memVal st 2 = B2 := by
  rw [memVal_st (lt_width_of_lt_35 (by norm_num : (2 : ℕ) < 2 ^ 35))]
  rfl

theorem hRb3 : memVal st 3 = RB := by
  rw [memVal_st (lt_width_of_lt_35 (by norm_num : (3 : ℕ) < 2 ^ 35))]
  rfl

theorem hGb4 : memVal st 4 = GB := by
  rw [memVal_st (lt_width_of_lt_35 (by norm_num : (4 : ℕ) < 2 ^ 35))]
  rfl

theorem hOK5 : memVal st 5 = OK := by
  rw [memVal_st (lt_width_of_lt_35 (by norm_num : (5 : ℕ) < 2 ^ 35))]
  rfl

/-- The genome region fits: `gb + L <= 2^width`. -/
theorem hGenW : GB + LL ≤ 2 ^ width N LL := by
  have h : GB + LL < 2 ^ width N LL :=
    lt_width_of_lt_35 (by unfold GB LL; norm_num)
  omega

/-- The read region fits: `rb + n L + L < 2^width`. -/
theorem hReadW : RB + N * LL + LL < 2 ^ width N LL := by
  have h := (AssemblyP1.Noisy5BLGuardRAM13.fhFits_of_gate hgate hL2 hU3 h17).hacc
  unfold RB N LL at h ⊢
  omega

theorem hReads : ReadsFlat st RB R := by
  intro i j
  have haddr : RB + i.val * LL + j.val < 2 ^ width N LL := by
    have h := hReadW
    have hi : i.val < N := i.isLt
    have hj : j.val < LL := j.isLt
    have h1 : i.val * LL ≤ N * LL := Nat.mul_le_mul_right LL (Nat.le_of_lt hi)
    unfold RB at h ⊢
    omega
  show encode (width N LL) (scratch (encode (width N LL)
      (RB + i.val * LL + j.val)).val) = encode (width N LL) (R i j).val
  rw [show (encode (width N LL) (RB + i.val * LL + j.val)).val =
      RB + i.val * LL + j.val from encode_exact _ _ haddr]
  have hs : scratch (RB + i.val * LL + j.val) = 0 := by
    unfold scratch RB
    split_ifs <;> omega
  rw [hs]
  rfl

theorem hGenome : GenomeFlat st GB G := by
  intro j
  have haddr : GB + j.val < 2 ^ width N LL := by
    have h := hGenW
    have hj : j.val < LL := j.isLt
    omega
  show encode (width N LL) (scratch (encode (width N LL)
      (GB + j.val)).val) = encode (width N LL) (G j).val
  rw [show (encode (width N LL) (GB + j.val)).val = GB + j.val
      from encode_exact _ _ haddr]
  have hs : scratch (GB + j.val) = 0 := by
    unfold scratch GB
    split_ifs <;> omega
  rw [hs]
  rfl

/-- The static input facts. -/
theorem hIn : SupIn st LL N U B2 RB GB G R :=
  { hL := hLr
    h8r := by unfold RB; norm_num
    h8g := by unfold GB; norm_num
    hReads := hReads
    hGenome := hGenome
    hN := hN0
    hU := hU1
    hB2 := hB22
    hRb := hRb3
    hGb := hGb4 }

/-- The accumulated bit at `i = 0` says (vacuously) that every start below
`0` passes. -/
theorem hOKsem : OK = 1 ↔ ∀ j : Fin LL, j.val < P →
    AssemblyP1.Noisy5BLGuardExact.smallOK hN hL0 hL2 U G (nodeWindow hL0 G j) R = true := by
  unfold P OK
  constructor
  · intro _ j hj
    omega
  · intro _
    rfl

/-- The loop invariant at `i = 0`, `ok = 1`. -/
theorem hInv : SupInv hN hL0 hL2 st U B2 RB GB G R P OK :=
  { hin := hIn
    hi := by unfold P; norm_num
    hP := hPr
    hOK := hOK5
    hokle := by unfold OK; norm_num
    hOKsem := hOKsem }

/-- Every hypothesis of `supQ24_runs` at the concrete state. -/
theorem allHypotheses :
    0 < N ∧ 0 < LL ∧ 2 ≤ LL ∧ gate LL U N = true ∧ 3 ≤ U ∧ LL ≤ 17 ∧
      B2 = 2 * 56 ^ (LL - 1) ∧ GB + LL ≤ 2 ^ width N LL ∧
      RB + N * LL + LL < 2 ^ width N LL ∧
      SupInv hN hL0 hL2 st U B2 RB GB G R P OK ∧ P < LL :=
  ⟨hN, hL0, hL2, hgate, hU3, h17, hB2def, hGenW, hReadW, hInv, hP⟩

/-- The composed endpoint applied at the concrete state: the reload plus
q24 program runs in `24 L^2 + 4 L + N (56 L + 22) + 63` steps and leaves
the multiplicity and the absolute numerator. -/
theorem supQ24_conclusion :
    ∃ t, Runs (supReloadCode.seq (AssemblyP1.Noisy5BLGuardRAM14.cntCode.seq
          (AssemblyP1.Noisy5BLGuardRAM13.fhatCode.seq
            (block AssemblyP1.Noisy5BLGuardRAM14.dCode)))) st t
        (24 * LL * LL + 4 * LL + N * (56 * LL + 22) + 63) ∧
      regVal t sC = countSmall hL0 G (nodeWindow hL0 G ⟨P, hP⟩) ∧
      regVal t sD = AssemblyP1.Noisy5BLGuardRAM12.linD hN hL0 hL2 G
        (nodeWindow hL0 G ⟨P, hP⟩) R ∧
      memVal t 5 = OK := by
  obtain ⟨t, hrun, hC, hD, _hP, _hL, _hN, _hRb, _hGb, _hOne, _hTwo, _hB2,
      hOK, _hReads, _hGen, _hmem⟩ :=
    supQ24_runs hN hL0 hL2 st G R hgate hU3 h17 B2 RB GB hB2def hGenW hReadW hInv hP
  exact ⟨t, hrun, hC, hD, hOK⟩

end Q25Instance

open Q25Instance in
#print axioms Q25Instance.allHypotheses

open Q25Instance in
#print axioms Q25Instance.supQ24_conclusion
