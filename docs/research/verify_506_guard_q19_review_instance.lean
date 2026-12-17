import AssemblyP1.Noisy5BLGuardRAM9

/-!
# Kernel-checked instance for the q19 review (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Companion to `docs/research/lean-506-guard-q19-review-506.md`. It builds a
concrete state and inhabits every hypothesis of `lagScan_runs`, so those
hypotheses are not vacuous:

* `(n, L) = (3, 2)`, the genome region base `gb = 0`, the lag `t = 1` (the
  smallest `t` with `t % L ≠ 0`, so the start register `q = t % L = 1` is
  the interesting one), the two letters `aa = bb = 0`, and the word width
  is the real `width n L = 176`;
* the candidate genome `g` is the all-zero read of length `L` and the
  memory is constant zero, so `GenomeFlat st 0 g` is immediate;
* the start registers are `L`, `gb`, the letters, `one`, `t`, `p = 0`,
  `q = t % L`, `j = L` and counter `0`;
* the side conditions `gb + L ≤ 2^width`, `4 ≤ 2^width`, `L < 2^width`,
  `2 L < 2^width` and `t ≤ L` are decided, not assumed.

Every hypothesis is collected in `lagScan_hypotheses`, and
`lagScan_conclusion` applies `lagScan_runs` to the concrete state (the
conclusion's counter is left symbolic; nothing large is evaluated). This
file is not imported by the library; check it with `lake env lean <this file>`.
-/

set_option autoImplicit false

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM9
open AssemblyP1.Noisy5BLGuardRAM8
open AssemblyP1.Noisy5BLGuardRAM7 (rT)
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.CleanScoreWidth
open AssemblyP1.CleanTableCost
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.ResearchQuestions

namespace Q19Instance

/-- The concrete input parameters. -/
def N : ℕ := 3

def LL : ℕ := 2

def U : ℕ := 3

/-- The genome region base address. -/
def GB : ℕ := 0

/-- The lag `t = s + 1`; here `t = 1`, so `t % L = 1`. -/
def T : ℕ := 1

/-- The two letters. -/
def A : DNA := 0
def B : DNA := 0

/-- The candidate genome: the all-zero read. -/
def G : DNARead LL := fun _ => 0

/-- `0 < L` at the concrete `L`. -/
theorem hL0 : 0 < LL := by unfold LL; norm_num

/-- `2 <= L` at the concrete `L`. -/
theorem hL2 : 2 ≤ LL := by unfold LL; norm_num

/-- `0 < n` at the concrete `n`. -/
theorem hn : 0 < N := by unfold N; norm_num

/-- `3 <= u` at the concrete `u` (the `u` of the guard; `lagScan_runs`
itself does not consume it). -/
theorem hu : 3 ≤ U := by unfold U; norm_num

/-- The register file: register `k` holds `regWord k`. -/
def regWord (k : ℕ) : ℕ :=
  if k = 1 then LL else if k = 2 then 1 else if k = 5 then T
  else if k = 10 then A.val else if k = 11 then B.val
  else if k = 19 then 0 else if k = 20 then T % LL
  else if k = 21 then LL else if k = 22 then 0
  else if k = 25 then GB else 0

/-- The concrete state: the register file, the constant zero memory and an
empty bit tape. -/
def st : State (width N LL) :=
  { regs := fun q => encode (width N LL) (regWord q.val)
    mem := fun _ => 0
    bits := [] }

/-! ## 1. The word width leaves room for the inputs -/

/-- The width is `176 = 16 * 11` at `(n, L) = (3, 2)`, since
`wordBits 3 2 = Nat.log 2 10 + 8 = 11`. -/
theorem width_eq : width N LL = 176 := by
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

theorem regVal_L : regVal st rL = LL :=
  regVal_of_val rL 1 rfl (by rw [width_eq]; unfold regWord LL; norm_num)

theorem regVal_One : regVal st rOne = 1 :=
  regVal_of_val rOne 2 rfl (by rw [width_eq]; unfold regWord; norm_num)

theorem regVal_T : regVal st rT = T :=
  regVal_of_val rT 5 rfl (by rw [width_eq]; unfold regWord T; norm_num)

theorem regVal_A : regVal st rA = A.val :=
  regVal_of_val rA 10 rfl (by rw [width_eq]; unfold regWord A; norm_num)

theorem regVal_B : regVal st rB = B.val :=
  regVal_of_val rB 11 rfl (by rw [width_eq]; unfold regWord B; norm_num)

theorem regVal_P : regVal st rP = 0 :=
  regVal_of_val rP 19 rfl (by rw [width_eq]; unfold regWord; norm_num)

theorem regVal_Q : regVal st rQ = T % LL :=
  regVal_of_val rQ 20 rfl (by rw [width_eq]; unfold regWord T LL; norm_num)

theorem regVal_J : regVal st rJ = LL :=
  regVal_of_val rJ 21 rfl (by rw [width_eq]; unfold regWord LL; norm_num)

theorem regVal_Cnt : regVal st rCnt = 0 :=
  regVal_of_val rCnt 22 rfl (by rw [width_eq]; unfold regWord; norm_num)

theorem regVal_Gb : regVal st rGb = GB :=
  regVal_of_val rGb 25 rfl (by rw [width_eq]; unfold regWord GB; norm_num)

/-! ## 3. The genome region -/

theorem encode_zero (w : ℕ) : encode w 0 = 0 := by
  unfold encode
  simp

theorem genomeFlat : GenomeFlat st GB G := by
  intro j
  show st.mem (encode (width N LL) (GB + j.val)) = encode (width N LL) (G j).val
  rw [show (G j).val = 0 from rfl, encode_zero]
  simp [st]

/-! ## 4. The `lagScan_runs` side conditions -/

theorem haddr : GB + LL ≤ 2 ^ width N LL := by
  rw [width_eq]
  unfold GB LL
  norm_num

theorem hw4 : 4 ≤ 2 ^ width N LL := by
  rw [width_eq]
  norm_num

theorem hLw : LL < 2 ^ width N LL := by
  rw [width_eq]
  unfold LL
  norm_num

theorem h2w : 2 * LL < 2 ^ width N LL := by
  rw [width_eq]
  unfold LL
  norm_num

theorem ht : T ≤ LL := by
  unfold T LL
  norm_num

/-- Every hypothesis of `lagScan_runs` holds at the concrete state. -/
theorem lagScan_hypotheses :
    0 < LL ∧ GB + LL ≤ 2 ^ width N LL ∧ 4 ≤ 2 ^ width N LL ∧
    LL < 2 ^ width N LL ∧ 2 * LL < 2 ^ width N LL ∧ T ≤ LL ∧
    regVal st rL = LL ∧ regVal st rGb = GB ∧ regVal st rA = A.val ∧
    regVal st rB = B.val ∧ regVal st rOne = 1 ∧ regVal st rT = T ∧
    regVal st rP = 0 ∧ regVal st rQ = T % LL ∧ regVal st rJ = LL ∧
    regVal st rCnt = 0 ∧ GenomeFlat st GB G :=
  ⟨hL0, haddr, hw4, hLw, h2w, ht, regVal_L, regVal_Gb, regVal_A, regVal_B,
    regVal_One, regVal_T, regVal_P, regVal_Q, regVal_J, regVal_Cnt, genomeFlat⟩

/-- `lagScan_runs` applies: the scan of the concrete state runs in
`28 * 2 + 1` steps and leaves `lagCount` in the counter (the counter is left
symbolic, so no large finset is evaluated). -/
theorem lagScan_conclusion :
    ∃ s K, Runs lagLoop st s K ∧ K = 28 * LL + 1 ∧
      regVal s rCnt = lagCount hL0 G T A B :=
  lagScan_runs st LL hL0 G GB A B T haddr hw4 hLw h2w ht
    regVal_L regVal_Gb regVal_A regVal_B regVal_One regVal_T
    regVal_P regVal_Q regVal_J regVal_Cnt genomeFlat

end Q19Instance

open Q19Instance in
#print axioms Q19Instance.lagScan_hypotheses
open Q19Instance in
#print axioms Q19Instance.lagScan_conclusion
