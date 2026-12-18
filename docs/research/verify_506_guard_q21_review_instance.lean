import AssemblyP1.Noisy5BLGuardRAM11

/-!
# Kernel-checked instance for the q21 review (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Companion to `docs/research/lean-506-guard-q21-review-506.md`.  It builds a
concrete state and inhabits every hypothesis of `gateSmallCode_runs` and
`umSmallStage_runs`, so those hypotheses are not vacuous:

* `(n, L) = (220000000, 2)`; the `(UM)` exponent is `u = 7` (so `6 <= u`),
  the gate `10^7 * 2 * (7 + 1 + 3) = 220000000 = n` is exactly saturated,
  and `width 220000000 2 = 576`;
* the reads and the candidate genome are all-zero, so the letter tables
  are the constant read counts, the `letterSum` and the `letterSqSum`;
* the register file holds `n`, `L`, `6` (the `(UM)` register `rV = u-1` and
  the q14 register `rU` used by the gate), `1`, the two accumulator bases
  `n L + 4` and `n L + 8`, `cb = 0` and `0`;
* `VumFits` is obtained from the gate through `vumFits_of_gate`, not
  restated;
* the memory holds exactly the four read counts at `cb = 0`, the four
  `letterSum` values at `n L + 4` and the four `letterSqSum` values at
  `n L + 8`; `CntMem` and `AccMem` are proved for it;
* `gateSmallCode_runs` at `u = 6` and `umSmallStage_runs` at `u = 7` are
  applied and their conclusions are stated.

No large `Finset` card and no `List.ofFn` is evaluated: the letter sums are
kept symbolic (`letterSum R a` is stored in memory, not computed), and the
only computations are small numeral arithmetic.  This file is not imported
by the library; check it with `lake env lean <this file>`.
-/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option exponentiation.threshold 1000

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM11
open AssemblyP1.Noisy5BLGuardRAM
open AssemblyP1.Noisy5BLGuardRAM2
open AssemblyP1.Noisy5BLGuardRAM4
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.CleanScoreWidth
open AssemblyP1.CleanTableCost
open AssemblyP1.ResearchQuestions
open AssemblyP1.Noisy5BLGuardCore (readCount)

namespace Q21Instance

/-- The concrete number of reads. -/
def N : ℕ := 220000000

/-- The concrete read length. -/
def LL : ℕ := 2

/-- The `(UM)` exponent; `6 <= UUM`. -/
def UUM : ℕ := 7

/-- The gate exponent used for `gateSmallCode_runs`. -/
def UGATE : ℕ := 6

/-- The counter base. -/
def CB : ℕ := 0

/-- The letter-sum base `n L + 4`. -/
def S : ℕ := N * LL + 4

/-- The squared-sum base `n L + 8`. -/
def Q : ℕ := N * LL + 8

/-- The reads (all zero). -/
def R : Fin N → DNARead LL := fun _ _ => 0

/-- The candidate genome (all zero). -/
def G : DNARead LL := fun _ => 0

theorem hL0 : 0 < LL := by unfold LL; norm_num

theorem hL2 : 2 ≤ LL := by unfold LL; norm_num

theorem hn : 0 < N := by unfold N; norm_num

theorem hn1 : 1 ≤ N := by unfold N; norm_num

theorem hu6 : 6 ≤ UUM := by unfold UUM; norm_num

theorem hu3 : 3 ≤ UUM := by unfold UUM; norm_num

theorem hS : S = 440000004 := by unfold S N LL; norm_num

theorem hQ : Q = 440000008 := by unfold Q N LL; norm_num

/-- The gate is exactly saturated at `(L, u, n) = (2, 7, 220000000)`. -/
theorem hgate : gate LL UUM N = true := by
  unfold gate ceilLog2 N LL UUM
  decide

/-! ## 1. The word width -/

/-- `width 220000000 2 = 576 = 16 * 36`, since
`Nat.log 2 440000004 = 28` and `wordBits 220000000 2 = 36`. -/
theorem width_eq : width N LL = 576 := by
  unfold width W N LL wordBits
  decide

theorem lt_width_of_lt_64 {x : ℕ} (hx : x < 2 ^ 64) : x < 2 ^ width N LL := by
  rw [width_eq]
  exact lt_of_lt_of_le hx (by norm_num)

/-! ## 2. The register file -/

/-- Register `k` holds `regWord k`: `rN = n`, `rL = L`, register `2` holds `6`
(the `(UM)` register `rV = u - 1` and the q14 register `rU`), `rOne = 1`, the
accumulator bases and the counter base. -/
def regWord (k : ℕ) : ℕ :=
  if k = 0 then N else if k = 1 then LL else if k = 2 then 6
  else if k = 10 then 1 else if k = 15 then S else if k = 16 then Q
  else if k = 17 then CB else 0

/-- The read counts at the four counter cells. -/
def cntVal (k : ℕ) : ℕ := readCount G ⟨k % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The letter sums at the four sum cells. -/
def sumVal (k : ℕ) : ℕ := letterSum R ⟨k % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The squared letter sums at the four square cells. -/
def sqVal (k : ℕ) : ℕ := letterSqSum R ⟨k % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The memory content at address `k`: read counts at `CB`, letter sums at
`S`, squared sums at `Q`, and zero elsewhere. -/
def memVal (k : ℕ) : ℕ :=
  if k < 4 then cntVal k
  else if k < S + 4 then sumVal (k - S)
  else if k < Q + 4 then sqVal (k - Q)
  else 0

/-- The concrete state: the register file, the piecewise memory and an
empty bit tape. -/
def st : State (width N LL) :=
  { regs := fun q => encode (width N LL) (regWord q.val)
    mem := fun addr => encode (width N LL) (memVal addr.val)
    bits := [] }

theorem regVal_of_val (r : Reg) (k : ℕ) (hk : r.val = k)
    (hb : regWord k < 2 ^ width N LL) : regVal st r = regWord k := by
  show (encode (width N LL) (regWord r.val)).val = regWord k
  rw [hk]
  exact encode_exact _ _ hb

theorem regVal_N : regVal st AssemblyP1.Noisy5BLGuardRAM4.rN = N :=
  regVal_of_val AssemblyP1.Noisy5BLGuardRAM4.rN 0 rfl
    (lt_width_of_lt_64 (by unfold regWord N; norm_num))

theorem regVal_L : regVal st AssemblyP1.Noisy5BLGuardRAM4.rL = LL :=
  regVal_of_val AssemblyP1.Noisy5BLGuardRAM4.rL 1 rfl
    (lt_width_of_lt_64 (by unfold regWord LL; norm_num))

/-- Register `2` holds `6`; it is both `Noisy5BLGuardRAM4.rU` and
`Noisy5BLGuardRAM2.rV`. -/
theorem regVal_two : regVal st ⟨2, by norm_num⟩ = 6 :=
  regVal_of_val ⟨2, by norm_num⟩ 2 rfl
    (lt_width_of_lt_64 (by unfold regWord; norm_num))

theorem regVal_V : regVal st uV = 6 := by
  have h : uV = ⟨2, by norm_num⟩ := rfl
  rw [h]; exact regVal_two

theorem regVal_One : regVal st uOne = 1 :=
  regVal_of_val uOne 10 rfl (lt_width_of_lt_64 (by unfold regWord; norm_num))

theorem regVal_SumB : regVal st uSumBase = S :=
  regVal_of_val uSumBase 15 rfl
    (lt_width_of_lt_64 (by unfold regWord S N LL; norm_num))

theorem regVal_SqB : regVal st uSqBase = Q :=
  regVal_of_val uSqBase 16 rfl
    (lt_width_of_lt_64 (by unfold regWord Q N LL; norm_num))

theorem regVal_CntG : regVal st uCntG = CB :=
  regVal_of_val uCntG 17 rfl
    (lt_width_of_lt_64 (by unfold regWord CB; norm_num))

/-! ## 3. The memory: `CntMem` and `AccMem` -/

theorem mem_encode (k : ℕ) (hk : k < 2 ^ width N LL) :
    st.mem (encode (width N LL) k) = encode (width N LL) (memVal k) := by
  show encode (width N LL) (memVal (encode (width N LL) k).val) = _
  rw [encode_exact _ _ hk]

theorem hCnt : CntMem st CB (fun a => readCount G a) := by
  intro a
  have hk : a.val < 2 ^ width N LL := lt_width_of_lt_64 (by
    have := a.isLt
    omega)
  have h0 : CB + a.val = a.val := by unfold CB; omega
  rw [h0, mem_encode a.val hk]
  have hm : memVal a.val = readCount G a := by
    have hlt : a.val < 4 := a.isLt
    have hfin : (⟨a.val % 4, Nat.mod_lt _ (by norm_num)⟩ : DNA) = a :=
      Fin.ext (by simp [Nat.mod_eq_of_lt hlt])
    unfold memVal
    rw [ite_eq_left hlt]
    unfold cntVal
    rw [hfin]
  rw [hm]

theorem hAcc : AccMem st S Q (letterSum R) (letterSqSum R) := by
  constructor
  · intro a
    have hk : S + a.val < 2 ^ width N LL := lt_width_of_lt_64 (by
      have := a.isLt
      rw [hS]
      omega)
    rw [mem_encode (S + a.val) hk]
    have hm : memVal (S + a.val) = letterSum R a := by
      have h1 : ¬ S + a.val < 4 := by rw [hS]; omega
      have h2 : S + a.val < S + 4 := by omega
      have hfin : (⟨(S + a.val - S) % 4, Nat.mod_lt _ (by norm_num)⟩ : DNA) = a :=
        Fin.ext (by simp [show S + a.val - S = a.val by omega, Nat.mod_eq_of_lt a.isLt])
      unfold memVal
      rw [ite_eq_right h1, ite_eq_left h2]
      unfold sumVal
      rw [hfin]
    rw [hm]
  · intro a
    have hk : Q + a.val < 2 ^ width N LL := lt_width_of_lt_64 (by
      have := a.isLt
      rw [hQ]
      omega)
    rw [mem_encode (Q + a.val) hk]
    have hm : memVal (Q + a.val) = letterSqSum R a := by
      have h1 : ¬ Q + a.val < 4 := by rw [hQ]; omega
      have h2 : ¬ Q + a.val < S + 4 := by rw [hQ, hS]; omega
      have h3 : Q + a.val < Q + 4 := by omega
      have hfin : (⟨(Q + a.val - Q) % 4, Nat.mod_lt _ (by norm_num)⟩ : DNA) = a :=
        Fin.ext (by simp [show Q + a.val - Q = a.val by omega, Nat.mod_eq_of_lt a.isLt])
      unfold memVal
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
      unfold sqVal
      rw [hfin]
    rw [hm]

theorem hcb4 : CB + 4 ≤ 2 ^ width N LL := by
  rw [width_eq]
  unfold CB
  norm_num

/-! ## 4. The two endpoints -/

/-- `VumFits` comes from the gate through `vumFits_of_gate`. -/
theorem fits : VumFits N LL UUM R G :=
  vumFits_of_gate hgate hL2 hu3 R G

/-- Every hypothesis of `gateSmallCode_runs` holds, so the gate stage runs
in `10 * Nat.clog 2 2 + 53` steps with the `gateSmall` output bit. -/
theorem gateSmall_conclusion :
    ∃ t K, Runs gateSmallCode st t K ∧
      regVal t AssemblyP1.Noisy5BLGuardRAM4.rOK =
        (if AssemblyP1.Noisy5BLGuardQ7.gateSmall LL UGATE N then 1 else 0) ∧
      K = 10 * Nat.clog 2 LL + 53 :=
  gateSmallCode_runs st hn1 hL2 regVal_N regVal_L regVal_two

/-- Every hypothesis of `umSmallStage_runs` holds (at `u = 7`), so the
`(S)` letter-mean stage runs in `519` steps with the `UMsmall` output bit. -/
theorem umSmall_conclusion :
    ∃ t, Runs (.seq (block vumPre) vumLoop) st t 519 ∧
      regVal t uOKU = (if umSmallConjOK hn hL0 UUM G R then 1 else 0) :=
  umSmallStage_runs st G R CB hn hL2 hu6 fits regVal_N regVal_L regVal_V
    regVal_One regVal_SumB regVal_SqB regVal_CntG hcb4 hCnt hAcc

end Q21Instance

open Q21Instance in
#print axioms Q21Instance.gateSmall_conclusion
open Q21Instance in
#print axioms Q21Instance.umSmall_conclusion
