import AssemblyP1.Noisy5BLGuardRAM22

/-!
# Kernel-checked instance for the q31 review
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

Companion to `docs/research/lean-506-guard-q31-review-506.md`.  It builds a
concrete small state at `(n, L) = (1, 2)` whose memory holds the exponent
`u = 6` in cell `1` and the count-table base `cb = 123` in cell `SB`, and it
inhabits every hypothesis of `bumpU_spec` and `bumpU_runs`, so those
hypotheses are not vacuous:

* `width 1 2 = 160`, so all the words used below fit;
* the two addresses `1` and `SB` are distinct (`SB = 2 ^ 100`);
* `bumpU_spec` then gives the exponent `40 = 6 + 34` in cell `1` and
  register `2`, the count base `123` in register `17`, the preservation of
  registers `0`, `1`, and the frame for every other cell;
* `testL17_val` returns `1` when register `1` holds `L = 2` and `0` when it
  holds `18`, i.e. it reads the `L` cell and compares against `18`.

No `Finset.univ` card and no `List.ofFn` is evaluated: the state is a pair
of functions and every conclusion is symbolic.  This file is not imported
by the library; check it with `lake env lean <this file>`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1000
set_option maxRecDepth 8000

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.CleanScoreWidth (W)
open AssemblyP1.CleanTableCost (wordBits)
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal)
open AssemblyP1.Noisy5BLGuardRAM19 (SB SB_add_lt_width)
open AssemblyP1.Noisy5BLGuardRAM22 (bumpU bumpU_runs bumpU_spec testL17
  testL17_val rLt)

namespace Q31Instance

/-- The concrete number of reads. -/
def N : ℕ := 1

/-- The concrete read length. -/
def LL : ℕ := 2

/-- The concrete exponent. -/
def U : ℕ := 6

/-- The concrete count-table base value. -/
def CB : ℕ := 123

/-- The word width at `(n, L) = (1, 2)`: `16 * (log2 6 + 8) = 160`. -/
theorem width_eq : width N LL = 160 := by
  unfold width W N LL wordBits
  decide

/-- The memory of the concrete state: `U` at cell `1`, `CB` at cell `SB`,
zero elsewhere. -/
def memFn : Word (width N LL) → Word (width N LL) :=
  fun a =>
    if a = encode (width N LL) 1 then encode (width N LL) U
    else if a = encode (width N LL) SB then encode (width N LL) CB
    else 0

/-- The register file with `k` in register `1` and `0` elsewhere. -/
def regFn (k : ℕ) : Reg → Word (width N LL) :=
  fun r => if r.val = 1 then encode (width N LL) k else 0

/-- A concrete state at `(n, L) = (1, 2)`: register `1` holds `k`, the memory
is `memFn`, the bit tape is empty. -/
def stReg (k : ℕ) : State (width N LL) :=
  { regs := regFn k, mem := memFn, bits := [] }

/-- The concrete state with register `1` holding `L`. -/
def st : State (width N LL) := stReg LL

/-! ## 1. Register values -/

theorem regVal_stReg (k : ℕ) (hk : k < 2 ^ width N LL) :
    regVal (stReg k) 1 = k := by
  change (if (1 : Reg).val = 1 then encode (width N LL) k else (0 : Word _)).val = k
  rw [ite_eq_left (by decide : (1 : Reg).val = 1)]
  exact encode_exact _ _ hk

theorem regVal_one : regVal st 1 = LL :=
  regVal_stReg LL (by rw [width_eq]; unfold LL; norm_num)

/-! ## 2. Memory values -/

theorem encode_one_ne_SB : encode (width N LL) 1 ≠ encode (width N LL) SB :=
  AssemblyP1.Noisy5BLGuardRAM.encode_ne
    (by rw [width_eq]; norm_num)
    (SB_add_lt_width N LL 0 (by norm_num))
    (by unfold SB; norm_num)

theorem mem_one : memFn (encode (width N LL) 1) = encode (width N LL) U := by
  unfold memFn
  rw [ite_eq_left rfl]

theorem mem_SB : memFn (encode (width N LL) SB) = encode (width N LL) CB := by
  unfold memFn
  rw [ite_eq_right (fun h => encode_one_ne_SB h.symm), ite_eq_left rfl]

theorem hU : memVal st 1 = U := by
  change (memFn (encode (width N LL) 1)).val = U
  rw [mem_one]
  exact encode_exact _ _ (by rw [width_eq]; unfold U; norm_num)

theorem hCb : memVal st (SB + 0) = CB := by
  change (memFn (encode (width N LL) SB)).val = CB
  rw [mem_SB]
  exact encode_exact _ _ (by rw [width_eq]; unfold CB; norm_num)

/-! ## 3. The width leaves room for the bump -/

theorem hUw : U + 34 < 2 ^ width N LL := by
  rw [width_eq]; unfold U; norm_num

theorem hCbW : CB < 2 ^ width N LL := by
  rw [width_eq]; unfold CB; norm_num

/-! ## 4. The conclusions of `bumpU_runs` and `bumpU_spec` -/

theorem bumpU_runs_conclusion :
    Runs (block bumpU) st (execBlock bumpU st) 17 :=
  bumpU_runs st

theorem bumpU_spec_conclusion :
    memVal (execBlock bumpU st) 1 = U + 34 ∧
      regVal (execBlock bumpU st) 2 = U + 34 ∧
      regVal (execBlock bumpU st) 17 = CB ∧
      regVal (execBlock bumpU st) 1 = regVal st 1 ∧
      regVal (execBlock bumpU st) 0 = regVal st 0 ∧
      (∀ β, β < 2 ^ width N LL → β ≠ 1 →
        memVal (execBlock bumpU st) β = memVal st β) :=
  bumpU_spec st hU hUw hCb hCbW

/-! ## 5. The `L <= 17` test -/

theorem testL17_val_conclusion (k : ℕ) (hk : k < 2 ^ width N LL) :
    regVal (execBlock testL17 (stReg k)) rLt = (if k < 18 then 1 else 0) := by
  rw [testL17_val, regVal_stReg k hk]

theorem testL17_small : regVal (execBlock testL17 (stReg LL)) rLt = 1 := by
  rw [testL17_val_conclusion LL (by rw [width_eq]; unfold LL; norm_num)]
  unfold LL; norm_num

theorem testL17_large : regVal (execBlock testL17 (stReg 18)) rLt = 0 := by
  rw [testL17_val_conclusion 18 (by rw [width_eq]; norm_num)]
  norm_num

theorem testL17_at_st : regVal (execBlock testL17 st) rLt = 1 := by
  have h := testL17_val st
  rw [ite_eq_left (by rw [regVal_one]; unfold LL; norm_num)] at h
  exact h

end Q31Instance
