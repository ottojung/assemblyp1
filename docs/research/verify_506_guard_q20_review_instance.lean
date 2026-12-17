import AssemblyP1.Noisy5BLGuardRAM10

/-!
# Kernel-checked instance for the q20 review (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Companion to `docs/research/lean-506-guard-q20-review-506.md`.  It builds a
concrete state and inhabits every hypothesis of `drvLoop_runs`, `drvStep`
and `bndStage_runs` (including the gate), so those hypotheses are not
vacuous:

* `(n, L, u) = (140000000, 2, 3)`, `base = 0`, the read region base
  `rb = 2 * GB 2 = 32`, the genome region base `gb = rb + n L = 280000032`,
  and the real word width `width 140000000 2 = 576`; the gate is exactly
  saturated: `10^7 * 2 * (3 + 1 + 3) = 140000000 = n`;
* the reads `r` and the candidate genome `g` are all-zero, so `ReadsFlat`
  and `GenomeFlat` hold for the constant-zero memory;
* the fifteen invariant registers are `n, L, 1, 0, 3481 L, 59 L, base, rb,
  gb, bT L u, bDen n L, u, 0, 0, GB L`;
* the driver invariant is at `i = 0`, so its table-prefix clause is
  vacuous; `drvFits_of_gate` turns the gate and the layout into `DrvFits`,
  `drvLoop_runs` runs the whole loop over `GB 2 = 16` coordinates and
  returns the invariant at `GB`, whose `DrvInv.btab` is `BTabMem`, and
  `bndStage_runs` builds and walks the table with the `(BND)` output bit.

No `xiSum`, `lagCount`, `bndConjOK` or `BTabMem` entry is evaluated; every
conclusion is symbolic.  This file is not imported by the library; check it
with `lake env lean <this file>`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1000
set_option maxRecDepth 8000

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM10
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLGuardRAM9
open AssemblyP1.Noisy5BLGuardRAM8
open AssemblyP1.Noisy5BLGuardRAM7 (GB bT bDen BTabMem)
open AssemblyP1.Noisy5BLGuardRAM (ReadsFlat)
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.CleanScoreWidth
open AssemblyP1.CleanTableCost
open AssemblyP1.ResearchQuestions

namespace Q20Instance

/-- The concrete input parameters. -/
def N : ℕ := 140000000

def LL : ℕ := 2

def U : ℕ := 3

/-- The table base address. -/
def BASE : ℕ := 0

/-- The read region base; `2 * GB 2 = 32`. -/
def RB : ℕ := 32

/-- The genome region base; `RB + N * LL = 280000032`. -/
def GBASE : ℕ := 280000032

/-- The reads (all zero). -/
def R : Fin N → DNARead LL := fun _ _ => 0

/-- The candidate genome (all zero). -/
def G : DNARead LL := fun _ => 0

/-- `0 < L` at the concrete `L`. -/
theorem hL0 : 0 < LL := by unfold LL; norm_num

/-- `2 <= L` at the concrete `L`. -/
theorem hL2 : 2 ≤ LL := by unfold LL; norm_num

/-- `0 < n` at the concrete `n`. -/
theorem hn : 0 < N := by unfold N; norm_num

/-- `3 <= u` at the concrete `u`. -/
theorem hu : 3 ≤ U := by unfold U; norm_num

/-- The gate is satisfied: `10^7 * 2 * (3 + ceilLog2 2 + 3) = 140000000 = n`. -/
theorem hgate : gate LL U N = true := by
  unfold gate ceilLog2 N LL U
  decide

/-- The register file: register `k` holds `regWord k`. -/
def regWord (k : ℕ) : ℕ :=
  if k = 0 then N else if k = 1 then LL else if k = 2 then 1
  else if k = 3 then 0 else if k = 8 then 3481 * LL else if k = 9 then 59 * LL
  else if k = 23 then BASE else if k = 24 then RB else if k = 25 then GBASE
  else if k = 26 then 0 else if k = 27 then GB LL else if k = 28 then 0
  else if k = 29 then bT LL U else if k = 30 then bDen N LL
  else if k = 31 then U else 0

/-- The concrete state: the register file, the constant zero memory and an
empty bit tape. -/
def st : State (width N LL) :=
  { regs := fun q => encode (width N LL) (regWord q.val)
    mem := fun _ => 0
    bits := [] }

/-! ## 1. The word width leaves room for the inputs -/

/-- The width is `576 = 16 * 36` at `(n, L) = (140000000, 2)`, since
`Nat.log 2 280000004 = 28` and `wordBits n L = 36`. -/
theorem width_eq : width N LL = 576 := by
  unfold width W N LL wordBits
  decide

/-- Every word value below `2^64` is a word. -/
theorem lt_width_64 (x : ℕ) (hx : x < 2 ^ 64) : x < 2 ^ width N LL := by
  rw [width_eq]
  exact lt_of_lt_of_le hx (by norm_num)

/-! ## 2. Register values of the concrete state -/

theorem regVal_of_val (r : Reg) (k : ℕ) (hk : r.val = k)
    (hb : regWord k < 2 ^ width N LL) : regVal st r = regWord k := by
  show (encode (width N LL) (regWord r.val)).val = regWord k
  rw [hk]
  exact encode_exact _ _ hb

theorem regVal_N : regVal st rN = N :=
  regVal_of_val rN 0 rfl (by rw [width_eq]; unfold regWord N; norm_num)

theorem regVal_L : regVal st rL = LL :=
  regVal_of_val rL 1 rfl (by rw [width_eq]; unfold regWord LL; norm_num)

theorem regVal_One : regVal st rOne = 1 :=
  regVal_of_val rOne 2 rfl (by rw [width_eq]; unfold regWord; norm_num)

theorem regVal_Zero : regVal st rZero = 0 :=
  regVal_of_val rZero 3 rfl (by rw [width_eq]; unfold regWord; norm_num)

theorem regVal_C0 : regVal st rC0 = 3481 * LL :=
  regVal_of_val rC0 8 rfl (by rw [width_eq]; unfold regWord LL; norm_num)

theorem regVal_L59 : regVal st rL59 = 59 * LL :=
  regVal_of_val rL59 9 rfl (by rw [width_eq]; unfold regWord LL; norm_num)

theorem regVal_Base : regVal st rBase = BASE :=
  regVal_of_val rBase 23 rfl (by rw [width_eq]; unfold regWord BASE; norm_num)

theorem regVal_Rb : regVal st rRb = RB :=
  regVal_of_val rRb 24 rfl (by rw [width_eq]; unfold regWord RB; norm_num)

theorem regVal_Gb : regVal st rGb = GBASE :=
  regVal_of_val rGb 25 rfl (by rw [width_eq]; unfold regWord GBASE; norm_num)

theorem regVal_Out : regVal st rOut = 0 :=
  regVal_of_val rOut 26 rfl (by rw [width_eq]; unfold regWord; norm_num)

theorem regVal_Rem : regVal st rRem = GB LL :=
  regVal_of_val rRem 27 rfl (by rw [width_eq]; unfold regWord GB LL; norm_num)

theorem regVal_S : regVal st rS = 0 :=
  regVal_of_val rS 28 rfl (by rw [width_eq]; unfold regWord; norm_num)

theorem regVal_Ai : regVal st rAi = bT LL U :=
  regVal_of_val rAi 29 rfl (by
    rw [width_eq]; unfold regWord bT LL U
    norm_num [AssemblyP1.Noisy5BLGuardPsi.ceilLog2])

theorem regVal_Bi : regVal st rBi = bDen N LL :=
  regVal_of_val rBi 30 rfl (by rw [width_eq]; unfold regWord bDen N LL; norm_num)

theorem regVal_Two : regVal st rTwo = U :=
  regVal_of_val rTwo 31 rfl (by rw [width_eq]; unfold regWord U; norm_num)

/-! ## 3. The flat read and genome regions -/

theorem encode_zero (w : ℕ) : encode w 0 = 0 := by
  unfold encode
  simp

theorem readsFlat : ReadsFlat st RB R := by
  intro i j
  show st.mem (encode (width N LL) (RB + i.val * LL + j.val)) =
    encode (width N LL) ((R i) j).val
  rw [show ((R i) j).val = 0 from rfl, encode_zero]
  rfl

theorem genomeFlat : GenomeFlat st GBASE G := by
  intro j
  show st.mem (encode (width N LL) (GBASE + j.val)) =
    encode (width N LL) (G j).val
  rw [show (G j).val = 0 from rfl, encode_zero]
  rfl

/-! ## 4. The layout word fits -/

theorem hRbW : RB + N * LL + LL < 2 ^ width N LL := by
  rw [width_eq]; unfold RB N LL; norm_num

theorem hGbW : GBASE + LL ≤ 2 ^ width N LL := by
  rw [width_eq]; unfold GBASE LL; norm_num

theorem hBaseW : BASE + 2 * GB LL < 2 ^ width N LL := by
  rw [width_eq]; unfold BASE GB LL; norm_num

theorem hDisjR : BASE + 2 * GB LL ≤ RB := by
  unfold RB GB LL BASE; norm_num

theorem hDisjG : RB + N * LL ≤ GBASE := by
  unfold RB GBASE N LL; norm_num

/-- `DrvFits` follows from the gate and the layout (this exercises
`drvFits_of_gate`, not a hand-built record). -/
theorem fits : DrvFits (w := width N LL) N LL U BASE RB GBASE hL0 G R :=
  drvFits_of_gate hgate hL2 hu G R hL0 hRbW hGbW hBaseW hDisjR hDisjG

/-! ## 5. The driver invariant at `i = 0` -/

theorem inv0 : DrvInv st N LL U BASE RB GBASE G R hL0 0 := by
  refine ⟨regVal_N, regVal_L, regVal_One, regVal_Zero, regVal_C0, regVal_L59,
    regVal_Base, regVal_Rb, regVal_Gb, regVal_Ai, regVal_Bi, regVal_Two,
    regVal_S, regVal_Out, regVal_Rem, by unfold GB; omega, readsFlat, genomeFlat, ?_⟩
  intro j hj
  omega

/-- The index bound `0 < GB 2 = 16` of `drvStep`. -/
theorem hi : 0 < GB LL := by unfold GB LL; norm_num

/-- Every hypothesis of `drvLoop_runs` holds at the concrete state. -/
theorem drvLoop_hypotheses :
    DrvFits (w := width N LL) N LL U BASE RB GBASE hL0 G R ∧
      DrvInv st N LL U BASE RB GBASE G R hL0 0 :=
  ⟨fits, inv0⟩

/-- `drvStep` applies at `i = 0`: the body runs in `42 n + 28 L + 65`
steps and re-establishes the invariant at `1`. -/
theorem drvStep_conclusion :
    ∃ t, Runs drvBody st t (42 * N + 28 * LL + 65) ∧
      DrvInv t N LL U BASE RB GBASE G R hL0 (0 + 1) :=
  drvStep st G R hL0 fits 0 hi inv0

/-- `drvLoop_runs` applies: the loop runs `(42 n + 28 L + 66) * 16 + 1`
steps and returns the invariant at `GB 2 = 16`. -/
theorem drvLoop_conclusion :
    ∃ t K, Runs drvLoop st t K ∧
      K = (42 * N + 28 * LL + 66) * (GB LL - 0) + 1 ∧
      DrvInv t N LL U BASE RB GBASE G R hL0 (GB LL) :=
  drvLoop_runs (n := N) (L := LL) (u := U) (base := BASE) (rb := RB) (gb := GBASE)
    st G R hL0 fits 0 inv0

/-- The table statement of the walk follows: the driver's output state
satisfies `BTabMem` (no table entry is evaluated). -/
theorem btab_conclusion :
    ∃ t : State (width N LL),
      DrvInv t N LL U BASE RB GBASE G R hL0 (GB LL) ∧ BTabMem t BASE hL0 G R := by
  obtain ⟨t, K, hR, hK, inv⟩ := drvLoop_conclusion
  exact ⟨t, inv, inv.btab rfl⟩

/-- Every hypothesis of `bndStage_runs` holds, so the assembled `(BND)`
stage applies: it runs in `(42 n + 28 L + 114) * GB + 25` steps and its
output bit is exactly `bndConjOK`. -/
theorem bndStage_conclusion :
    ∃ t K, Runs bndStage st t K ∧
      K = (42 * N + 28 * LL + 114) * GB LL + 25 ∧
      (regVal t wOK = 1 ↔ bndConjOK hn hL0 U G R = true) :=
  bndStage_runs (n := N) (L := LL) (u := U) (base := BASE) (rb := RB) (gb := GBASE)
    hgate hL2 hu hn hL0 G R st regVal_N regVal_L regVal_One regVal_Zero
    regVal_C0 regVal_L59 regVal_Base regVal_Rb regVal_Gb regVal_Ai regVal_Bi
    regVal_Two regVal_S regVal_Out regVal_Rem hRbW hGbW hBaseW hDisjR hDisjG
    readsFlat genomeFlat

end Q20Instance

open Q20Instance in
#print axioms Q20Instance.drvLoop_hypotheses
open Q20Instance in
#print axioms Q20Instance.drvStep_conclusion
open Q20Instance in
#print axioms Q20Instance.drvLoop_conclusion
open Q20Instance in
#print axioms Q20Instance.btab_conclusion
open Q20Instance in
#print axioms Q20Instance.bndStage_conclusion
