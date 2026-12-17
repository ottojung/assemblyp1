import AssemblyP1.Noisy5BLGuardRAM7

/-!
# Kernel-checked instance for the q17 review (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Companion to `docs/research/lean-506-guard-q17-review-506.md`. It builds a
concrete state and inhabits every hypothesis of `bndLoop_runs` (and hence of
`bndLoop_conj`), so those hypotheses are not vacuous:

* `(n, L, u, base) = (140000000, 2, 3, 1000)`, with the gate
  `10^7 * 2 * (3 + ceilLog2 2 + 3) = 140000000 <= 140000000` decidable;
* the read family `R` and the genome `G` are the constant all-zero reads;
* the memory is the `(BND)` table `tab`, a finite sum of indicator terms:
  address `base + 2j` holds the offset numerator `bX n L (xiSum ...)` and
  address `base + 2j + 1` the lag count of coordinate `j`, zero elsewhere;
* `BTabMem st BASE hL0 G R` is proved by `Finset.sum_eq_single` (the table
  addresses are disjoint, by `omega`), and `BASE + 2 * GB LL = 1032 < 2^width`
  because `width = 16 * W` and `W > 0`;
* the invariant `BLoopInv st N LL U BASE G R hL0 0 1` holds: `i = 0`
  coordinates are done, `rem = GB LL`, `ptr = BASE`, `ok = 1`.

Every hypothesis of `bndLoop_runs` is collected in `bndLoop_hypotheses`.
No `xiSum` over the `140000000` reads is ever evaluated: the table entries stay
symbolic and only the indicator address is decided.

This file is not imported by the library; check it with
`lake env lean <this file>`.
-/

set_option autoImplicit false

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM7
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanScoreWidth
open scoped BigOperators

namespace Q17Instance

/-- The concrete input parameters. -/
def N : ℕ := 140000000

def LL : ℕ := 2

def U : ℕ := 3

def BASE : ℕ := 1000

/-- The read family: every read is all zero. -/
def R : Fin N → DNARead LL := fun _ _ => 0

/-- The genome: the constant all-zero read. -/
def G : DNARead LL := fun _ => 0

/-- `0 < L` at the concrete `L`. -/
theorem hL0 : 0 < LL := by unfold LL; norm_num

/-- The offset word stored at `BASE + 2j`. -/
def tabX (j : Fin (GB LL)) : ℕ :=
  bX N LL (xiSum hL0 R (coordAt LL j).1 (coordAt LL j).2.1 (coordAt LL j).2.2)

/-- The lag count stored at `BASE + 2j + 1`. -/
def tabLag (j : Fin (GB LL)) : ℕ :=
  lagCount hL0 G ((coordAt LL j).1.val + 1) (coordAt LL j).2.2 (coordAt LL j).2.1

/-- The table memory content, as a sum of indicator terms: the offset
numerators at the even addresses and the lag counts at the odd addresses. -/
def tab (x : ℕ) : ℕ :=
  (∑ j : Fin (GB LL), if x = BASE + 2 * j.val then tabX j else 0)
  + (∑ j : Fin (GB LL), if x = BASE + 2 * j.val + 1 then tabLag j else 0)

/-- The register file: register `k` holds `regWord k`. -/
def regWord (k : ℕ) : ℕ :=
  if k = 0 then N else if k = 1 then LL else if k = 2 then U
  else if k = 5 then bT LL U else if k = 6 then bDen N LL
  else if k = 15 then BASE else if k = 16 then GB LL
  else if k = 17 then 1 else if k = 20 then 1
  else if k = 21 then bOff N LL else 0

/-- The concrete state: the inputs and the persistent words in registers, the
table in memory, an empty bit tape. -/
def st : State (width N LL) :=
  { regs := fun q => encode (width N LL) (regWord q.val)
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
    have h1 : N ≤ N * LL := Nat.le_mul_of_pos_right N (by unfold LL; norm_num)
    omega
  omega

/-- The word width exponent is at least four, so `64 ≤ width`. -/
theorem W_ge_four : 4 ≤ W N LL := by
  have h := nL_le_word N LL
  have h8 : 8 ≤ N * LL + LL + 2 := by unfold N LL; norm_num
  have hlt : 8 < 2 ^ W N LL := lt_of_le_of_lt h8 h
  by_contra hc
  have h3 : W N LL ≤ 3 := by omega
  have hle : 2 ^ W N LL ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) h3
  norm_num at hle
  omega

theorem base_bound : BASE + 2 * GB LL < 2 ^ width N LL := by
  have h16 : 16 ≤ width N LL := by
    unfold width
    have := W_ge_four
    omega
  have h2 : 2 ^ 16 ≤ 2 ^ width N LL := Nat.pow_le_pow_right (by norm_num) h16
  have hsmall : BASE + 2 * GB LL < 2 ^ 16 := by
    unfold BASE LL GB
    norm_num
  omega

/-- Every word value used below is far below `2^64`, hence a word. -/
theorem lt_width_64 (x : ℕ) (hx : x < 2 ^ 64) : x < 2 ^ width N LL := by
  have h16 : 64 ≤ width N LL := by
    unfold width
    have := W_ge_four
    omega
  exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) h16)

/-! ## 2. Register values of the concrete state -/

theorem regVal_N : regVal st rN = N := by
  show (encode (width N LL) (regWord rN.val)).val = N
  rw [show rN.val = 0 from rfl, show regWord 0 = N from by simp [regWord]]
  exact encode_exact _ _ n_lt_width

theorem regVal_L : regVal st rL = LL := by
  show (encode (width N LL) (regWord rL.val)).val = LL
  rw [show rL.val = 1 from rfl, show regWord 1 = LL from by simp [regWord]]
  exact encode_exact _ _ (lt_width_64 _ (by unfold LL; norm_num))

theorem regVal_U : regVal st rU = U := by
  show (encode (width N LL) (regWord rU.val)).val = U
  rw [show rU.val = 2 from rfl, show regWord 2 = U from by simp [regWord]]
  exact encode_exact _ _ (lt_width_64 _ (by unfold U; norm_num))

theorem regVal_T : regVal st rT = bT LL U := by
  show (encode (width N LL) (regWord rT.val)).val = bT LL U
  rw [show rT.val = 5 from rfl, show regWord 5 = bT LL U from by simp [regWord]]
  exact encode_exact _ _ (lt_width_64 _ (by
    have h32 : ceilLog2 (16 * 2) = 5 := by decide
    unfold bT LL U
    rw [h32]
    norm_num))

theorem regVal_Den : regVal st rDen = bDen N LL := by
  show (encode (width N LL) (regWord rDen.val)).val = bDen N LL
  rw [show rDen.val = 6 from rfl, show regWord 6 = bDen N LL from by simp [regWord]]
  exact encode_exact _ _ (lt_width_64 _ (by unfold bDen N LL; norm_num))

theorem regVal_Ptr : regVal st rPtr = BASE := by
  show (encode (width N LL) (regWord rPtr.val)).val = BASE
  rw [show rPtr.val = 15 from rfl, show regWord 15 = BASE from by simp [regWord]]
  exact encode_exact _ _ (lt_width_64 _ (by unfold BASE; norm_num))

theorem regVal_Rem : regVal st rRem = GB LL := by
  show (encode (width N LL) (regWord rRem.val)).val = GB LL
  rw [show rRem.val = 16 from rfl, show regWord 16 = GB LL from by simp [regWord]]
  exact encode_exact _ _ (lt_width_64 _ (by unfold GB LL; norm_num))

theorem regVal_OK : regVal st rOK = 1 := by
  show (encode (width N LL) (regWord rOK.val)).val = 1
  rw [show rOK.val = 17 from rfl, show regWord 17 = 1 from by simp [regWord]]
  exact encode_exact _ _ (lt_width_64 _ (by norm_num))

theorem regVal_One : regVal st rOne = 1 := by
  show (encode (width N LL) (regWord rOne.val)).val = 1
  rw [show rOne.val = 20 from rfl, show regWord 20 = 1 from by simp [regWord]]
  exact encode_exact _ _ (lt_width_64 _ (by norm_num))

theorem regVal_C : regVal st rC = bOff N LL := by
  show (encode (width N LL) (regWord rC.val)).val = bOff N LL
  rw [show rC.val = 21 from rfl, show regWord 21 = bOff N LL from by simp [regWord]]
  exact encode_exact _ _ (lt_width_64 _ (by unfold bOff N LL; norm_num))

/-! ## 3. The table memory -/

theorem mem_eq (x : ℕ) (hx : x < 2 ^ width N LL) :
    st.mem (encode (width N LL) x) = encode (width N LL) (tab x) := by
  show encode (width N LL) (tab (encode (width N LL) x).val) = _
  rw [encode_exact _ _ hx]

theorem tab_even (j : Fin (GB LL)) : tab (BASE + 2 * j.val) = tabX j := by
  have h2 : (∑ j' : Fin (GB LL),
      if BASE + 2 * j.val = BASE + 2 * j'.val + 1 then tabLag j' else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j' _
    rw [ite_eq_right]
    omega
  have h1 : (∑ j' : Fin (GB LL),
      if BASE + 2 * j.val = BASE + 2 * j'.val then tabX j' else 0) = tabX j := by
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
    · intro j' _ hj'
      rw [ite_eq_right]
      intro h
      exact hj' (Fin.ext (by omega))
    · intro h
      exact absurd (Finset.mem_univ j) h
  unfold tab
  rw [h1, h2, Nat.add_zero]

theorem tab_odd (j : Fin (GB LL)) : tab (BASE + 2 * j.val + 1) = tabLag j := by
  have h1 : (∑ j' : Fin (GB LL),
      if BASE + 2 * j.val + 1 = BASE + 2 * j'.val then tabX j' else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j' _
    rw [ite_eq_right]
    omega
  have h2 : (∑ j' : Fin (GB LL),
      if BASE + 2 * j.val + 1 = BASE + 2 * j'.val + 1 then tabLag j' else 0) = tabLag j := by
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
    · intro j' _ hj'
      rw [ite_eq_right]
      intro h
      exact hj' (Fin.ext (by omega))
    · intro h
      exact absurd (Finset.mem_univ j) h
  unfold tab
  rw [h1, h2, Nat.zero_add]

theorem addr_bound (j k : ℕ) (hj : j < GB LL) (hk : k < 2) :
    BASE + 2 * j + k < 2 ^ width N LL := by
  have h1 : BASE + 2 * j + k < BASE + 2 * GB LL := by omega
  exact h1.trans base_bound

theorem bTabMem : BTabMem st BASE hL0 G R := by
  intro j
  constructor
  · rw [mem_eq _ (by simpa using addr_bound j.val 0 j.isLt (by norm_num)), tab_even]
    rfl
  · rw [show BASE + 2 * j.val + 1 = BASE + 2 * j.val + 1 from rfl,
      mem_eq _ (by simpa using addr_bound j.val 1 j.isLt (by norm_num)), tab_odd]
    rfl

/-! ## 4. The `bndLoop_runs` hypotheses -/

theorem hgate : gate LL U N = true := by
  rw [gate_eq_true_iff]
  have hc : ceilLog2 2 = 1 := by decide
  unfold LL U N
  rw [hc]
  norm_num

theorem hn : 0 < N := by unfold N; norm_num

theorem hL : 2 ≤ LL := by unfold LL; norm_num

theorem hu : 3 ≤ U := by unfold U; norm_num

theorem hPtr : regVal st rPtr = BASE + 2 * 0 := by
  rw [regVal_Ptr]
  ring

theorem hRem : regVal st rRem = GB LL - 0 := by
  rw [regVal_Rem]
  omega

theorem hOKeq : (1 : ℕ) =
    (if (∀ j : Fin (GB LL), j.val < 0 → coordOK hL0 U G R j = true) then 1 else 0) := by
  have h : (∀ j : Fin (GB LL), j.val < 0 → coordOK hL0 U G R j = true) := by
    intro j hj
    omega
  rw [ite_eq_left h]

theorem bLoopInv : BLoopInv st N LL U BASE G R hL0 0 1 :=
  { hN := regVal_N
    hLr := regVal_L
    hU := regVal_U
    hC := regVal_C
    hT := regVal_T
    hDen := regVal_Den
    hOne := regVal_One
    hPtr := hPtr
    hRem := hRem
    hOK := regVal_OK
    hOKeq := hOKeq
    htab := bTabMem
    hi := by unfold GB; norm_num }

/-- Every hypothesis of `bndLoop_runs` holds at the concrete state. -/
theorem bndLoop_hypotheses :
    gate LL U N = true ∧ 2 ≤ LL ∧ 3 ≤ U ∧ 0 < N ∧ 0 < LL ∧
    BASE + 2 * GB LL < 2 ^ width N LL ∧
    BLoopInv st N LL U BASE G R hL0 0 1 :=
  ⟨hgate, hL, hu, hn, hL0, base_bound, bLoopInv⟩

end Q17Instance

open Q17Instance in
#print axioms Q17Instance.bndLoop_hypotheses
