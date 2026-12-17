import AssemblyP1.Noisy5BLGuardRAM8

/-!
# Kernel-checked instance for the q18 review (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Companion to `docs/research/lean-506-guard-q18-review-506.md`. It builds a
concrete state and inhabits every hypothesis of `xiLoop_runs`, so those
hypotheses are not vacuous:

* `(n, L) = (3, 2)`, the read region base `rb = 0`, the two boundary
  letters `a = b = 0`, and `s : Fin (L - 1)` is `0`; the word width is the
  real `width n L = 16 * W n L`;
* the read family `R` is the constant all-zero reads and the memory is
  constant zero, so `ReadsFlat st 0 R` is immediate;
* the loop invariant is taken at `i = 0` (all reads processed), so the
  accumulator is `3481 L n + L * xiSum` as a natural number, with
  `xiSum` evaluated by the kernel on the three reads (a read of all zeros
  scores `59 * 59 = 3481` against `a = b = 0`, so the sum is `3 * 3481`);
* the side conditions `rb + nL + L < 2^width`, `4 <= 2^width`,
  `L < 2^width`, `59 L < 2^width`, `3481 L < 2^width` and
  `14000 n L < 2^width` are decided, not assumed.

Every hypothesis is collected in `xiLoop_hypotheses`. This file is not
imported by the library; check it with `lake env lean <this file>`.
-/

set_option autoImplicit false

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM8
open AssemblyP1.Noisy5BLGuardRAM (ReadsFlat)
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanScoreWidth
open AssemblyP1.CleanTableCost

namespace Q18Instance

/-- The concrete input parameters. -/
def N : ℕ := 3

def LL : ℕ := 2

def U : ℕ := 3

/-- The read region base address. -/
def RB : ℕ := 0

/-- The two boundary letters. -/
def A : DNA := 0
def B : DNA := 0

/-- The read family: every read is all zero. -/
def R : Fin N → DNARead LL := fun _ _ => 0

/-- The coordinate `s`, a `Fin (L - 1)`. -/
def sCoord : Fin (LL - 1) := ⟨0, by unfold LL; norm_num⟩

/-- `0 < L` at the concrete `L`. -/
theorem hL0 : 0 < LL := by unfold LL; norm_num

/-- `2 <= L` at the concrete `L`. -/
theorem hL2 : 2 ≤ LL := by unfold LL; norm_num

/-- `3 <= u` at the concrete `u` (the `u` of the guard; `xiLoop_runs` itself
does not consume it). -/
theorem hu : 3 ≤ U := by unfold U; norm_num

/-- `0 < n` at the concrete `n`. -/
theorem hn : 0 < N := by unfold N; norm_num

/-- The boundary sum over the read family. -/
def S : ℤ := xiLSum hL0 sCoord A B (List.ofFn R)

/-- The accumulator at `i = 0`: `3481 L n + L S`, as a natural number. -/
def accVal : ℕ := ((3481 : ℤ) * (LL : ℤ) * (N : ℤ) + (LL : ℤ) * S).toNat

/-- Each of the three all-zero reads scores `3481`. -/
theorem S_eq : S = 3 * 3481 := by
  unfold S xiLSum R
  decide

/-- The accumulator is `3481 * 2 * 3 + 2 * (3 * 3481) = 41772`. -/
theorem accVal_eq : accVal = 41772 := by
  unfold accVal
  rw [S_eq]
  decide

/-- The register file: register `k` holds `regWord k`. -/
def regWord (k : ℕ) : ℕ :=
  if k = 0 then N else if k = 1 then LL else if k = 2 then 1
  else if k = 3 then 0 else if k = 4 then RB + (N - 0) * LL
  else if k = 5 then 0 else if k = 6 then accVal
  else if k = 7 then LL - (sCoord.val + 1) else if k = 8 then 3481 * LL
  else if k = 9 then 59 * LL else if k = 10 then A.val else if k = 11 then B.val
  else 0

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

theorem n_lt_width : N < 2 ^ width N LL := by
  rw [width_eq]
  unfold N
  norm_num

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

theorem regVal_Ptr : regVal st rPtr = RB + (N - 0) * LL :=
  regVal_of_val rPtr 4 rfl (by rw [width_eq]; unfold regWord RB N LL; norm_num)

theorem regVal_I : regVal st rI = 0 :=
  regVal_of_val rI 5 rfl (by rw [width_eq]; unfold regWord; norm_num)

theorem regVal_Acc : regVal st rAcc = accVal :=
  regVal_of_val rAcc 6 rfl (by rw [width_eq]; unfold regWord; rw [accVal_eq]; norm_num)

theorem regVal_Off : regVal st rOff = LL - (sCoord.val + 1) :=
  regVal_of_val rOff 7 rfl (by rw [width_eq]; unfold regWord sCoord LL; norm_num)

theorem regVal_C0 : regVal st rC0 = 3481 * LL :=
  regVal_of_val rC0 8 rfl (by rw [width_eq]; unfold regWord LL; norm_num)

theorem regVal_L59 : regVal st rL59 = 59 * LL :=
  regVal_of_val rL59 9 rfl (by rw [width_eq]; unfold regWord LL; norm_num)

theorem regVal_A : regVal st rA = A.val :=
  regVal_of_val rA 10 rfl (by rw [width_eq]; unfold regWord A; norm_num)

theorem regVal_B : regVal st rB = B.val :=
  regVal_of_val rB 11 rfl (by rw [width_eq]; unfold regWord B; norm_num)

/-! ## 3. The read region -/

theorem encode_zero (w : ℕ) : encode w 0 = 0 := by
  unfold encode
  simp

theorem readsFlat : ReadsFlat st RB R := by
  intro i j
  show st.mem (encode (width N LL) (RB + i.val * LL + j.val)) = encode (width N LL) 0
  rw [encode_zero]
  simp [st]

/-! ## 4. The `xiLoop_runs` side conditions -/

theorem haddr : RB + N * LL + LL < 2 ^ width N LL := by
  rw [width_eq]
  unfold RB N LL
  norm_num

theorem hw4 : 4 ≤ 2 ^ width N LL := by
  rw [width_eq]
  norm_num

theorem hLw : LL < 2 ^ width N LL := by
  rw [width_eq]
  unfold LL
  norm_num

theorem hL59 : 59 * LL < 2 ^ width N LL := by
  rw [width_eq]
  unfold LL
  norm_num

theorem hC0w : 3481 * LL < 2 ^ width N LL := by
  rw [width_eq]
  unfold LL
  norm_num

theorem hbig : 14000 * N * LL < 2 ^ width N LL := by
  rw [width_eq]
  unfold N LL
  norm_num

/-! ## 5. The loop invariant at `i = 0` -/

theorem hAcc : (((regVal st rAcc : ℕ)) : ℤ) = 3481 * (LL : ℤ) * ((N - 0 : ℕ) : ℤ) +
    (LL : ℤ) * xiLSum hL0 sCoord A B ((List.ofFn R).take (N - 0)) := by
  rw [regVal_Acc, accVal_eq]
  show (41772 : ℤ) = 3481 * (LL : ℤ) * ((N - 0 : ℕ) : ℤ) +
    (LL : ℤ) * xiLSum hL0 sCoord A B ((List.ofFn R).take (N - 0))
  decide

theorem xiInv : XiInv st N LL hL0 R sCoord A B RB 0 :=
  { hi := Nat.zero_le N
    hN := regVal_N
    hLr := regVal_L
    hOne := regVal_One
    hZero := regVal_Zero
    hOff := regVal_Off
    hC0 := regVal_C0
    hL59 := regVal_L59
    hA := regVal_A
    hB := regVal_B
    hI := regVal_I
    hPtr := regVal_Ptr
    hAcc := hAcc
    hReads := readsFlat }

/-- Every hypothesis of `xiLoop_runs` holds at the concrete state. -/
theorem xiLoop_hypotheses :
    0 < LL ∧ RB + N * LL + LL < 2 ^ width N LL ∧ 4 ≤ 2 ^ width N LL ∧
    LL < 2 ^ width N LL ∧ 59 * LL < 2 ^ width N LL ∧ 3481 * LL < 2 ^ width N LL ∧
    14000 * N * LL < 2 ^ width N LL ∧ XiInv st N LL hL0 R sCoord A B RB 0 :=
  ⟨hL0, haddr, hw4, hLw, hL59, hC0w, hbig, xiInv⟩

end Q18Instance

open Q18Instance in
#print axioms Q18Instance.xiInv
