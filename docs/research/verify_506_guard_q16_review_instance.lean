import AssemblyP1.Noisy5BLGuardRAM6

/-!
# Kernel-checked instance for the q16 review (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Companion to `docs/research/lean-506-guard-q16-review-506.md`. It builds a
concrete state and inhabits every hypothesis of `qCode_runs` (and hence of
`qCode_conj`), so those hypotheses are not vacuous:

* `(n, L, u, base) = (140000000, 2, 3, 1000)`, with the gate
  `10^7 * 2 * (3 + ceilLog2 2 + 3) = 140000000 <= 140000000` decidable;
* the read family `R` is the constant all-zero read;
* the memory is the per-group `(Q)` table `tab`, a finite sum of indicator
  terms: address `base + 9j + k` holds the `k`-th word of group `j`
  (cardinality, four letter sums, four squared letter sums of
  `qGroup N (GQ U) j`), zero outside the table;
* `QTabMem st BASE N LL U R` is proved by `Finset.sum_eq_single` (the table
  addresses are disjoint, by `omega`), and `BASE + 9 * GQ U = 1387 < 2^width`
  because `width = 16 * W` and `W > 0`.

Every hypothesis of `qCode_runs` is collected in `qCode_hypotheses`.

This file is not imported by the library; check it with
`lake env lean <this file>`.
-/

set_option autoImplicit false

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM5
open AssemblyP1.Noisy5BLGuardRAM6
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanScoreWidth
open scoped BigOperators

namespace Q16Instance

/-- The concrete input parameters. -/
def N : ℕ := 140000000

def LL : ℕ := 2

def U : ℕ := 3

def BASE : ℕ := 1000

/-- The read family: every read is all zero. -/
def R : Fin N → DNARead LL := fun _ _ => 0

/-- The table memory content, as a sum of indicator terms: the cardinalities,
the four letter sums (`+1+a`) and the four squared letter sums (`+5+a`)
of each group `j < G_Q`, at the nine words `BASE + 9j .. BASE + 9j + 8`. -/
def tab (x : ℕ) : ℕ :=
  (∑ j : Fin (GQ U),
      if x = BASE + 9 * j.val then (qGroup N (GQ U) j.val).card else 0)
  + (∑ j : Fin (GQ U), ∑ a : DNA,
      if x = BASE + 9 * j.val + 1 + a.val then
        groupLetterSum R (qGroup N (GQ U) j.val) a else 0)
  + (∑ j : Fin (GQ U), ∑ a : DNA,
      if x = BASE + 9 * j.val + 5 + a.val then
        groupLetterSqSum R (qGroup N (GQ U) j.val) a else 0)

/-- The concrete state: the four inputs in registers, the table in memory, an
empty bit tape. -/
def st : State (width N LL) :=
  { regs := fun q => encode (width N LL)
      (if q = rN then N else if q = rL then LL else if q = rU then U
        else if q = rBase then BASE else 0)
    mem := fun x => encode (width N LL) (tab x.val)
    bits := [] }

/-! ## 1. The word width leaves room for the inputs and the table -/

theorem n_lt_width : N < 2 ^ width N LL := by
  have h := nL_le_word N LL
  have hW : W N LL ≤ width N LL := by
    unfold width
    omega
  have h2 : 2 ^ W N LL ≤ 2 ^ width N LL := Nat.pow_le_pow_right (by norm_num) hW
  have hnle : N ≤ N * LL + LL + 2 := by
    have h1 : N ≤ N * LL := Nat.le_mul_of_pos_right N (by decide)
    omega
  omega

/-- Any number at most `N` fits the word width. -/
theorem lt_width (x : ℕ) (hx : x ≤ N) : x < 2 ^ width N LL :=
  lt_of_le_of_lt hx n_lt_width

theorem base_bound : BASE + 9 * GQ U < 2 ^ width N LL := by
  have hWpos : 0 < W N LL := by
    by_contra h
    have h0 : W N LL = 0 := by omega
    have h := nL_le_word N LL
    rw [h0] at h
    norm_num at h
  have h16 : 16 ≤ width N LL := by
    unfold width
    omega
  have h2 : 2 ^ 16 ≤ 2 ^ width N LL := Nat.pow_le_pow_right (by norm_num) h16
  have hsmall : BASE + 9 * GQ U < 2 ^ 16 := by
    unfold BASE U GQ
    norm_num
  omega

/-! ## 2. Register values of the concrete state -/

theorem regVal_N (h : N < 2 ^ width N LL) : regVal st rN = N := by
  show (encode (width N LL)
    (if rN = rN then N else if rN = rL then LL else if rN = rU then U
      else if rN = rBase then BASE else 0)).val = N
  rw [ite_eq_left rfl]
  exact encode_exact _ _ h

theorem regVal_L (h : LL < 2 ^ width N LL) : regVal st rL = LL := by
  show (encode (width N LL)
    (if rL = rN then N else if rL = rL then LL else if rL = rU then U
      else if rL = rBase then BASE else 0)).val = LL
  rw [show (if rL = rN then N else if rL = rL then LL else if rL = rU then U
      else if rL = rBase then BASE else 0) = LL from by
    simp only [rN, rL, rU, rBase]
    norm_num]
  exact encode_exact _ _ h

theorem regVal_U (h : U < 2 ^ width N LL) : regVal st rU = U := by
  show (encode (width N LL)
    (if rU = rN then N else if rU = rL then LL else if rU = rU then U
      else if rU = rBase then BASE else 0)).val = U
  rw [show (if rU = rN then N else if rU = rL then LL else if rU = rU then U
      else if rU = rBase then BASE else 0) = U from by
    simp only [rN, rL, rU, rBase]
    norm_num]
  exact encode_exact _ _ h

theorem regVal_Base (h : BASE < 2 ^ width N LL) : regVal st rBase = BASE := by
  show (encode (width N LL)
    (if rBase = rN then N else if rBase = rL then LL else if rBase = rU then U
      else if rBase = rBase then BASE else 0)).val = BASE
  rw [show (if rBase = rN then N else if rBase = rL then LL else if rBase = rU then U
      else if rBase = rBase then BASE else 0) = BASE from by
    simp only [rN, rL, rU, rBase]
    norm_num]
  exact encode_exact _ _ h

/-! ## 3. The table memory -/

theorem mem_eq (x : ℕ) (hx : x < 2 ^ width N LL) :
    st.mem (encode (width N LL) x) = encode (width N LL) (tab x) := by
  show encode (width N LL) (tab (encode (width N LL) x).val) = _
  rw [encode_exact _ _ hx]

theorem tab_card (j : Fin (GQ U)) :
    tab (BASE + 9 * j.val) = (qGroup N (GQ U) j.val).card := by
  have h2 : (∑ j' : Fin (GQ U), ∑ a : DNA,
      if BASE + 9 * j.val = BASE + 9 * j'.val + 1 + a.val then
        groupLetterSum R (qGroup N (GQ U) j'.val) a else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j' _
    apply Finset.sum_eq_zero
    intro a _
    rw [ite_eq_right]
    intro h
    have ha : a.val < 4 := a.isLt
    omega
  have h3 : (∑ j' : Fin (GQ U), ∑ a : DNA,
      if BASE + 9 * j.val = BASE + 9 * j'.val + 5 + a.val then
        groupLetterSqSum R (qGroup N (GQ U) j'.val) a else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j' _
    apply Finset.sum_eq_zero
    intro a _
    rw [ite_eq_right]
    intro h
    have ha : a.val < 4 := a.isLt
    omega
  have h1 : (∑ j' : Fin (GQ U),
      if BASE + 9 * j.val = BASE + 9 * j'.val then (qGroup N (GQ U) j'.val).card else 0)
      = (qGroup N (GQ U) j.val).card := by
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
    · intro j' _ hj'
      rw [ite_eq_right]
      intro h
      exact hj' (Fin.ext (by omega))
    · intro h
      exact absurd (Finset.mem_univ j) h
  unfold tab
  rw [h1, h2, h3]
  omega

theorem tab_sum (j : Fin (GQ U)) (a : DNA) :
    tab (BASE + 9 * j.val + 1 + a.val) = groupLetterSum R (qGroup N (GQ U) j.val) a := by
  have h1 : (∑ j' : Fin (GQ U),
      if BASE + 9 * j.val + 1 + a.val = BASE + 9 * j'.val then
        (qGroup N (GQ U) j'.val).card else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j' _
    rw [ite_eq_right]
    intro h
    have ha : a.val < 4 := a.isLt
    omega
  have h3 : (∑ j' : Fin (GQ U), ∑ a' : DNA,
      if BASE + 9 * j.val + 1 + a.val = BASE + 9 * j'.val + 5 + a'.val then
        groupLetterSqSum R (qGroup N (GQ U) j'.val) a' else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j' _
    apply Finset.sum_eq_zero
    intro a' _
    rw [ite_eq_right]
    intro h
    have ha : a.val < 4 := a.isLt
    have ha' : a'.val < 4 := a'.isLt
    omega
  have h2 : (∑ j' : Fin (GQ U), ∑ a' : DNA,
      if BASE + 9 * j.val + 1 + a.val = BASE + 9 * j'.val + 1 + a'.val then
        groupLetterSum R (qGroup N (GQ U) j'.val) a' else 0)
      = groupLetterSum R (qGroup N (GQ U) j.val) a := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single a]
      · rw [ite_eq_left rfl]
      · intro a' _ ha'
        rw [ite_eq_right]
        intro h
        exact ha' (Fin.ext (by omega))
      · intro h
        exact absurd (Finset.mem_univ a) h
    · intro j' _ hj'
      apply Finset.sum_eq_zero
      intro a' _
      rw [ite_eq_right]
      intro h
      have ha : a.val < 4 := a.isLt
      have ha' : a'.val < 4 := a'.isLt
      exact hj' (Fin.ext (by omega))
    · intro h
      exact absurd (Finset.mem_univ j) h
  unfold tab
  rw [h1, h2, h3]
  omega

theorem tab_sq (j : Fin (GQ U)) (a : DNA) :
    tab (BASE + 9 * j.val + 5 + a.val) = groupLetterSqSum R (qGroup N (GQ U) j.val) a := by
  have h1 : (∑ j' : Fin (GQ U),
      if BASE + 9 * j.val + 5 + a.val = BASE + 9 * j'.val then
        (qGroup N (GQ U) j'.val).card else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j' _
    rw [ite_eq_right]
    intro h
    have ha : a.val < 4 := a.isLt
    omega
  have h2 : (∑ j' : Fin (GQ U), ∑ a' : DNA,
      if BASE + 9 * j.val + 5 + a.val = BASE + 9 * j'.val + 1 + a'.val then
        groupLetterSum R (qGroup N (GQ U) j'.val) a' else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j' _
    apply Finset.sum_eq_zero
    intro a' _
    rw [ite_eq_right]
    intro h
    have ha : a.val < 4 := a.isLt
    have ha' : a'.val < 4 := a'.isLt
    omega
  have h3 : (∑ j' : Fin (GQ U), ∑ a' : DNA,
      if BASE + 9 * j.val + 5 + a.val = BASE + 9 * j'.val + 5 + a'.val then
        groupLetterSqSum R (qGroup N (GQ U) j'.val) a' else 0)
      = groupLetterSqSum R (qGroup N (GQ U) j.val) a := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single a]
      · rw [ite_eq_left rfl]
      · intro a' _ ha'
        rw [ite_eq_right]
        intro h
        exact ha' (Fin.ext (by omega))
      · intro h
        exact absurd (Finset.mem_univ a) h
    · intro j' _ hj'
      apply Finset.sum_eq_zero
      intro a' _
      rw [ite_eq_right]
      intro h
      have ha : a.val < 4 := a.isLt
      have ha' : a'.val < 4 := a'.isLt
      exact hj' (Fin.ext (by omega))
    · intro h
      exact absurd (Finset.mem_univ j) h
  unfold tab
  rw [h1, h2, h3]
  omega

theorem addr_bound (j k : ℕ) (hj : j < GQ U) (hk : k < 9) :
    BASE + 9 * j + k < 2 ^ width N LL := by
  have h1 : BASE + 9 * j + k < BASE + 9 * GQ U := by omega
  exact h1.trans base_bound

theorem qTabMem : QTabMem st BASE N LL U R := by
  intro j
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_eq _ (by simpa using addr_bound j.val 0 j.isLt (by norm_num)), tab_card]
  · intro a
    have h := addr_bound j.val (1 + a.val) j.isLt (by omega)
    rw [show BASE + 9 * j.val + (1 + a.val) = BASE + 9 * j.val + 1 + a.val from by omega] at h
    rw [mem_eq _ h, tab_sum]
  · intro a
    have h := addr_bound j.val (5 + a.val) j.isLt (by omega)
    rw [show BASE + 9 * j.val + (5 + a.val) = BASE + 9 * j.val + 5 + a.val from by omega] at h
    rw [mem_eq _ h, tab_sq]

/-! ## 4. The `qCode_runs` hypotheses -/

theorem hgate : gate LL U N = true := by
  rw [gate_eq_true_iff]
  have hc : ceilLog2 2 = 1 := by decide
  unfold LL U N
  rw [hc]
  norm_num

theorem hn : 0 < N := by unfold N; norm_num

theorem hL : 2 ≤ LL := by unfold LL; norm_num

theorem hu : 3 ≤ U := by unfold U; norm_num

theorem hN : regVal st rN = N := regVal_N n_lt_width

theorem hLr : regVal st rL = LL :=
  regVal_L (lt_width _ (by unfold LL N; norm_num))

theorem hU : regVal st rU = U :=
  regVal_U (lt_width _ (by unfold U N; norm_num))

theorem hBase : regVal st rBase = BASE :=
  regVal_Base (lt_width _ (by unfold BASE N; norm_num))

/-- Every hypothesis of `qCode_runs` holds at the concrete state. -/
theorem qCode_hypotheses :
    gate LL U N = true ∧ 2 ≤ LL ∧ 3 ≤ U ∧ 0 < N ∧
    regVal st rN = N ∧ regVal st rL = LL ∧ regVal st rU = U ∧
    regVal st rBase = BASE ∧ BASE + 9 * GQ U < 2 ^ width N LL ∧
    QTabMem st BASE N LL U R :=
  ⟨hgate, hL, hu, hn, hN, hLr, hU, hBase, base_bound, qTabMem⟩

end Q16Instance

open Q16Instance in
#print axioms Q16Instance.qCode_hypotheses
