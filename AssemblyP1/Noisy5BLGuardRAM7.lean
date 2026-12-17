import AssemblyP1.Noisy5BLGuardRAM6

/-!
# Operational word-RAM refinement of the guard's `(BND)` stage, arithmetic core
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM6.lean` refined the `(Q)` stage.  This module
starts the `(BND)` stage, the boundary-score conjunction
`BNDconj u hL g r = ∀ s : Fin (L-1), ∀ a b : DNA, bndOK ...`.

The `(BND)` decision of one coordinate is the `Frac.absLeSqrt` test
`(bndDiff ...).sqLe (tauBSq ...)`, an integer comparison
`num^2 * t.den <= t.num * den^2` with a signed numerator
`num = L * xiSum - 3136 * n * lagCount`.  A word-RAM program cannot square a
signed word directly; the program therefore computes
`d = |L * xiSum - 3136 * n * lagCount|` (the saturated difference of the two
nonnegative sides, chosen by a comparison) and tests
`d^2 * n <= bT * bDen^2` in natural numbers.

This module proves that natural-number test equal to `bndOK`
(`bndOK_eq_bPass`), so a program only has to compute `d` and the two products.
It also proves the word-cost budget of the `(BND)` charge: the honest
accounting `64(nL) + 64L^2 + 64` is `O(nL)` under the gate
(`bndCharge_le`), using `L^2 <= nL` (`L_sq_le_nL_of_gate`).

This is a partial refinement of one named stage; no `Runs` derivation of a
`(BND)` program is given yet, so E43 stays OPEN.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM7

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  bin_lt_val bin_eq_val)
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanScoreWidth
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.Noisy5BLGuardPsi

/-! ## 1. The natural-number form of one `(BND)` coordinate -/

/-- `64 * (u + 4 + ceil(log2 (16L)))`, the numerator of `tau_B^2`. -/
def bT (L u : ℕ) : ℕ := 64 * (u + 4 + ceilLog2 (16 * L))

/-- `3136 * n * L`, the denominator of `xibar - lagRead`. -/
def bDen (n L : ℕ) : ℕ := 3136 * n * L

/-- The signed numerator `L * xiSum - 3136 * n * lagCount`. -/
def bNum (n L : ℕ) (xi : ℤ) (lag : ℕ) : ℤ :=
  (L : ℤ) * xi - 3136 * (n : ℤ) * (lag : ℤ)

/-- Its absolute value, as a word value. -/
def bD (n L : ℕ) (xi : ℤ) (lag : ℕ) : ℕ := (bNum n L xi lag).natAbs

/-- The word comparison: `d^2 * n <= bT * bDen^2`. -/
def bPass (n L u : ℕ) (xi : ℤ) (lag : ℕ) : Bool :=
  decide (bD n L xi lag ^ 2 * n ≤ bT L u * bDen n L ^ 2)

theorem bndDiff_num {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (g : DNARead L)
    (r : Fin n → DNARead L) (s : Fin (L - 1)) (a b : DNA) :
    (bndDiff hn hL g r s a b).num = bNum n L (xiSum hL r s a b) (lagCount hL g (s.val + 1) b a) :=
  rfl

theorem bndDiff_den {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (g : DNARead L)
    (r : Fin n → DNARead L) (s : Fin (L - 1)) (a b : DNA) :
    (bndDiff hn hL g r s a b).den = bDen n L :=
  rfl

theorem tauBSq_num {L n u : ℕ} (hn : 0 < n) :
    (tauBSq L n u hn).num = (bT L u : ℤ) :=
  rfl

theorem tauBSq_den {L n u : ℕ} (hn : 0 < n) :
    (tauBSq L n u hn).den = n :=
  rfl

/-- **The arithmetic bridge.**  The `Frac` decision `bndOK` of one coordinate
is the natural-number comparison `bPass` on `xiSum` and `lagCount`. -/
theorem bndOK_eq_bPass {L n u : ℕ} (hn : 0 < n) (hL : 0 < L) (g : DNARead L)
    (r : Fin n → DNARead L) (s : Fin (L - 1)) (a b : DNA) :
    bndOK hn hL u g r s a b = bPass n L u (xiSum hL r s a b) (lagCount hL g (s.val + 1) b a) := by
  unfold bndOK bPass Frac.absLeSqrt Frac.sqLe
  have hiff :
      ((bndDiff hn hL g r s a b).num ^ 2 * ((tauBSq L n u hn).den : ℤ) ≤
        (tauBSq L n u hn).num * ((bndDiff hn hL g r s a b).den : ℤ) ^ 2) ↔
      (bD n L (xiSum hL r s a b) (lagCount hL g (s.val + 1) b a) ^ 2 * n ≤
        bT L u * bDen n L ^ 2) := by
    have hnum : (bndDiff hn hL g r s a b).num ^ 2 =
        ((bD n L (xiSum hL r s a b)
          (lagCount hL g (s.val + 1) b a) : ℕ) : ℤ) ^ 2 := by
      rw [bndDiff_num hn hL g r s a b]
      exact (Int.natAbs_pow_two (bNum n L (xiSum hL r s a b) (lagCount hL g (s.val + 1) b a))).symm
    rw [hnum, tauBSq_den hn, tauBSq_num hn, bndDiff_den hn hL g r s a b]
    exact Int.ofNat_le
  by_cases h : bT L u * bDen n L ^ 2 ≥
      bD n L (xiSum hL r s a b) (lagCount hL g (s.val + 1) b a) ^ 2 * n
  · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
  · rw [decide_eq_false (fun hh => h (hiff.mp hh)), decide_eq_false h]

/-- The `(BND)` conjunction as the conjunction of the word tests. -/
theorem bndConjOK_eq {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) :
    bndConjOK hn hL u g r =
      decide (∀ s : Fin (L - 1), ∀ a b : DNA,
        bPass n L u (xiSum hL r s a b) (lagCount hL g (s.val + 1) b a) = true) := by
  unfold bndConjOK
  exact decide_eq_decide.mpr
    (forall_congr' (fun s => forall_congr' (fun a => forall_congr' (fun b =>
      by rw [bndOK_eq_bPass hn hL g r s a b]))))

/-! ## 2. The `(BND)` cost budget under the gate -/

/-- Under the gate, `L^2 <= nL`: the gate forces `L <= n`. -/
theorem L_sq_le_nL_of_gate {n L u : ℕ} (hgate : gate L u n = true)
    (_hL : 2 ≤ L) (hu : 3 ≤ u) : L ^ 2 ≤ n * L := by
  have hg : 10 ^ 7 * L * (u + ceilLog2 L + 3) ≤ n := (gate_eq_true_iff L u n).mp hgate
  have hLn : L ≤ n := by
    calc L = 1 * L := by ring
      _ ≤ 10 ^ 7 * L := Nat.mul_le_mul_right L (by norm_num)
      _ ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) :=
          Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ n := hg
  calc L ^ 2 = L * L := pow_two L
    _ ≤ n * L := Nat.mul_le_mul_right L hLn

/-- The `(BND)` accounting charge `64(nL) + 64L^2 + 64` is at most `129 nL`
under the gate. -/
theorem bndCharge_le {n L u : ℕ} (hgate : gate L u n = true)
    (hL : 2 ≤ L) (hu : 3 ≤ u) :
    64 * (n * L) + 64 * L ^ 2 + 64 ≤ 129 * (n * L) := by
  have hL2 : L ^ 2 ≤ n * L := L_sq_le_nL_of_gate hgate hL hu
  have hg : 10 ^ 7 * L * (u + ceilLog2 L + 3) ≤ n := (gate_eq_true_iff L u n).mp hgate
  have h3 : 3 ≤ u + ceilLog2 L + 3 := by omega
  have h6 : 6 * 10 ^ 7 ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) := by
    calc 6 * 10 ^ 7 = 10 ^ 7 * 2 * 3 := by norm_num
      _ ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) h3
  have hn : 6 * 10 ^ 7 ≤ n := h6.trans hg
  have hnL : 64 ≤ n * L := by
    have := Nat.mul_le_mul hn hL
    norm_num at this ⊢
    omega
  nlinarith

/-! ## 3. Registers of the `(BND)` table walk -/

/-- Input: number of reads. -/
def rN : Reg := 0
/-- Input: read length. -/
def rL : Reg := 1
/-- Input: confidence exponent. -/
def rU : Reg := 2
/-- Output: the pass bit of one coordinate. -/
def rBit : Reg := 3
/-- The absolute numerator `d`. -/
def rD : Reg := 4
/-- The threshold numerator `bT`. -/
def rT : Reg := 5
/-- The denominator `bDen`. -/
def rDen : Reg := 6
/-- Scratch. -/
def rTmp : Reg := 7
/-- Scratch. -/
def rTmp2 : Reg := 8
/-- Scratch. -/
def rA : Reg := 9
/-- Scratch. -/
def rB : Reg := 10
/-- The offset numerator `59 n L + L xi`. -/
def rX : Reg := 11
/-- Scratch. -/
def rY : Reg := 12
/-- Lags remaining / scratch. -/
def rLag : Reg := 14
/-- Current table pointer. -/
def rPtr : Reg := 15
/-- Coordinates remaining. -/
def rRem : Reg := 16
/-- Running conjunction. -/
def rOK : Reg := 17
/-- `G_Q / 2 + 1`-style threshold scratch. -/
def rHalf : Reg := 18
/-- Constant one. -/
def rOne : Reg := 20
/-- The offset `59 n L`. -/
def rC : Reg := 21
/-- Current cardinality / scratch. -/
def rCard : Reg := 22

attribute [local simp] rN rL rU rBit rD rT rDen rTmp rTmp2 rA rB rX rY rLag rPtr rRem rOK
  rHalf rOne rC rCard

/-! ## 4. The absolute-numerator block `Nat.dist xp (3136 n lag + C)` -/

/-- Compute `d = Nat.dist xp (3136*n*lag + C)` from `xp`, `lag`, `n` and the
precomputed offset `C`. -/
def bndAbs : List Instr :=
  [.imm rTmp 3136,
   .bin .mul rY rTmp rN,
   .bin .mul rY rY rLag,
   .bin .add rTmp2 rY rC,
   .bin .sub rA rX rTmp2,
   .bin .sub rB rTmp2 rX,
   .bin .add rD rA rB]

theorem bndAbs_length : bndAbs.length = 7 := rfl

theorem bndAbs_runs {w : ℕ} (s : State w) (xp lag n c : ℕ)
    (hX : regVal s rX = xp) (hLag : regVal s rLag = lag) (hN : regVal s rN = n)
    (hC : regVal s rC = c)
    (h3136 : 3136 < 2 ^ w) (h1 : 3136 * n < 2 ^ w)
    (h2 : 3136 * n * lag < 2 ^ w) (h3 : 3136 * n * lag + c < 2 ^ w)
    (h4 : xp < 2 ^ w) :
    ∃ t, Runs (block bndAbs) s t 15 ∧
      regVal t rD = Nat.dist xp (3136 * n * lag + c) := by
  let a0 := (Instr.imm rTmp 3136).exec s
  let a1 := (Instr.bin .mul rY rTmp rN).exec a0
  let a2 := (Instr.bin .mul rY rY rLag).exec a1
  let a3 := (Instr.bin .add rTmp2 rY rC).exec a2
  let a4 := (Instr.bin .sub rA rX rTmp2).exec a3
  let a5 := (Instr.bin .sub rB rTmp2 rX).exec a4
  let a6 := (Instr.bin .add rD rA rB).exec a5
  have hbody : Runs (block bndAbs) s a6 15 := by
    have h := block_runs bndAbs s
    have he : execBlock bndAbs s = a6 := rfl
    rw [he] at h
    rwa [bndAbs_length] at h
  have p0 : regVal a0 rTmp = 3136 := imm_val s rTmp 3136 h3136
  have p0N : regVal a0 rN = n := by simpa [a0, Instr.exec, at_put_other] using hN
  have p0Lag : regVal a0 rLag = lag := by simpa [a0, Instr.exec, at_put_other] using hLag
  have p0C : regVal a0 rC = c := by simpa [a0, Instr.exec, at_put_other] using hC
  have p0X : regVal a0 rX = xp := by simpa [a0, Instr.exec, at_put_other] using hX
  have p1 : regVal a1 rY = 3136 * n := bin_mul_val a0 rY rTmp rN 3136 n p0 p0N h1
  have p1Lag : regVal a1 rLag = lag := by simpa [a1, Instr.exec, at_put_other] using p0Lag
  have p1C : regVal a1 rC = c := by simpa [a1, Instr.exec, at_put_other] using p0C
  have p1X : regVal a1 rX = xp := by simpa [a1, Instr.exec, at_put_other] using p0X
  have p2 : regVal a2 rY = 3136 * n * lag := bin_mul_val a1 rY rY rLag _ _ p1 p1Lag h2
  have p2C : regVal a2 rC = c := by simpa [a2, Instr.exec, at_put_other] using p1C
  have p2X : regVal a2 rX = xp := by simpa [a2, Instr.exec, at_put_other] using p1X
  have p3 : regVal a3 rTmp2 = 3136 * n * lag + c :=
    bin_add_val a2 rTmp2 rY rC _ _ p2 p2C h3
  have p3X : regVal a3 rX = xp := by simpa [a3, Instr.exec, at_put_other] using p2X
  have p4 : regVal a4 rA = xp - (3136 * n * lag + c) :=
    bin_sub_val a3 rA rX rTmp2 xp _ p3X p3
  have p4X : regVal a4 rX = xp := by simpa [a4, Instr.exec, at_put_other] using p3X
  have p4T : regVal a4 rTmp2 = 3136 * n * lag + c := by
    simpa [a4, Instr.exec, at_put_other] using p3
  have p5 : regVal a5 rB = (3136 * n * lag + c) - xp :=
    bin_sub_val a4 rB rTmp2 rX _ xp p4T p4X
  have p5A : regVal a5 rA = xp - (3136 * n * lag + c) := by
    simpa [a5, Instr.exec, at_put_other] using p4
  refine ⟨a6, hbody, ?_⟩
  have hfit : (xp - (3136 * n * lag + c)) + ((3136 * n * lag + c) - xp) < 2 ^ w := by
    have hmax : max xp (3136 * n * lag + c) < 2 ^ w := max_lt h4 h3
    have hle : (xp - (3136 * n * lag + c)) + ((3136 * n * lag + c) - xp) ≤
        max xp (3136 * n * lag + c) := by
      rw [show (xp - (3136 * n * lag + c)) + ((3136 * n * lag + c) - xp) =
          Nat.dist xp (3136 * n * lag + c) from rfl, Nat.dist_eq_max_sub_min]
      exact Nat.sub_le _ _
    exact lt_of_le_of_lt hle hmax
  have p6 : regVal a6 rD = (xp - (3136 * n * lag + c)) + ((3136 * n * lag + c) - xp) :=
    bin_add_val a5 rD rA rB _ _ p5A p5 hfit
  rw [p6]
  rfl

/-! ## 5. The comparison block `d^2 n <= bT bDen^2` -/

/-- Decide `d^2 * n <= bT * bDen^2` by two bounded products and the
`lt`/`eq` pair (no subtraction of the two sides). -/
def bndCmp : List Instr :=
  [.bin .mul rA rD rD,
   .bin .mul rA rA rN,
   .bin .mul rB rT rDen,
   .bin .mul rB rB rDen,
   .bin .lt rTmp rA rB,
   .bin .eq rTmp2 rA rB,
   .bin .add rBit rTmp rTmp2]

theorem bndCmp_length : bndCmp.length = 7 := rfl

/-- **The comparison block.**  From `d`, `n`, `bT`, `bDen` and the word fits of
`bndFit`, the bit register becomes the indicator of `d^2 * n <= bT * bDen^2`. -/
theorem bndCmp_runs {w : ℕ} (s : State w) (d n t den : ℕ)
    (hD : regVal s rD = d) (hN : regVal s rN = n) (hT : regVal s rT = t)
    (hDen : regVal s rDen = den)
    (h1 : d * d < 2 ^ w) (h2 : d * d * n < 2 ^ w)
    (h3 : t * den < 2 ^ w) (h4 : t * den * den < 2 ^ w) (hw1 : 1 < 2 ^ w) :
    ∃ t', Runs (block bndCmp) s t' 15 ∧
      regVal t' rBit = (if d ^ 2 * n ≤ t * den ^ 2 then 1 else 0) := by
  let a0 := (Instr.bin .mul rA rD rD).exec s
  let a1 := (Instr.bin .mul rA rA rN).exec a0
  let a2 := (Instr.bin .mul rB rT rDen).exec a1
  let a3 := (Instr.bin .mul rB rB rDen).exec a2
  let a4 := (Instr.bin .lt rTmp rA rB).exec a3
  let a5 := (Instr.bin .eq rTmp2 rA rB).exec a4
  let a6 := (Instr.bin .add rBit rTmp rTmp2).exec a5
  have hbody : Runs (block bndCmp) s a6 15 := by
    have h := block_runs bndCmp s
    have he : execBlock bndCmp s = a6 := rfl
    rw [he] at h
    rwa [bndCmp_length] at h
  have p0 : regVal a0 rA = d * d := bin_mul_val s rA rD rD d d hD hD h1
  have p0N : regVal a0 rN = n := by simpa [a0, Instr.exec, at_put_other] using hN
  have p1 : regVal a1 rA = d * d * n := bin_mul_val a0 rA rA rN _ _ p0 p0N h2
  have p1T : regVal a1 rT = t := by simpa [a1, Instr.exec, at_put_other] using
    (by simpa [a0, Instr.exec, at_put_other] using hT)
  have p1Den : regVal a1 rDen = den := by simpa [a1, Instr.exec, at_put_other] using
    (by simpa [a0, Instr.exec, at_put_other] using hDen)
  have p2 : regVal a2 rB = t * den := bin_mul_val a1 rB rT rDen t den p1T p1Den h3
  have p2A : regVal a2 rA = d * d * n := by simpa [a2, Instr.exec, at_put_other] using p1
  have p2Den : regVal a2 rDen = den := by simpa [a2, Instr.exec, at_put_other] using p1Den
  have p3 : regVal a3 rB = t * den * den := bin_mul_val a2 rB rB rDen _ _ p2 p2Den h4
  have p3A : regVal a3 rA = d * d * n := by simpa [a3, Instr.exec, at_put_other] using p2A
  have p4 : regVal a4 rTmp = (if d * d * n < t * den * den then 1 else 0) :=
    bin_lt_val a3 rTmp rA rB _ _ p3A p3 hw1
  have p4A : regVal a4 rA = d * d * n := by simpa [a4, Instr.exec, at_put_other] using p3A
  have p4B : regVal a4 rB = t * den * den := by simpa [a4, Instr.exec, at_put_other] using p3
  have p5 : regVal a5 rTmp2 = (if d * d * n = t * den * den then 1 else 0) :=
    bin_eq_val a4 rTmp2 rA rB _ _ p4A p4B hw1
  have p5Tmp : regVal a5 rTmp = (if d * d * n < t * den * den then 1 else 0) := by
    simpa [a5, Instr.exec, at_put_other] using p4
  have hsum : (if d * d * n < t * den * den then 1 else 0) +
      (if d * d * n = t * den * den then 1 else 0) ≤ 1 := by
    by_cases h : d * d * n < t * den * den
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h]
      by_cases h2 : d * d * n = t * den * den
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]
        omega
  refine ⟨a6, hbody, ?_⟩
  have p6 : regVal a6 rBit =
      (if d * d * n < t * den * den then 1 else 0) +
        (if d * d * n = t * den * den then 1 else 0) :=
    bin_add_val a5 rBit rTmp rTmp2 _ _ p5Tmp p5 (by omega)
  have hbit : ∀ a b : ℕ, (if a < b then 1 else 0) + (if a = b then 1 else 0) =
      (if a ≤ b then 1 else 0) := by
    intro a b
    by_cases h : a < b
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left (le_of_lt h), Nat.add_zero]
    · by_cases h2 : a = b
      · rw [ite_eq_right h, ite_eq_left h2, ite_eq_left (le_of_eq h2), Nat.zero_add]
      · rw [ite_eq_right h, ite_eq_right h2, ite_eq_right (by omega), Nat.add_zero]
  rw [show t * den ^ 2 = t * den * den from by ring]
  rw [p6, show d ^ 2 = d * d from pow_two d, hbit]

/-! ## 6. From the signed numerator to two nonnegative table words -/

/-- The table offset `3481 n L`, which dominates `|L xi|`. -/
def bOff (n L : ℕ) : ℕ := 3481 * n * L

/-- The nonnegative word `3481 n L + L xi` stored for a coordinate. -/
def bX (n L : ℕ) (xi : ℤ) : ℕ := ((bOff n L : ℤ) + (L : ℤ) * xi).toNat

/-- The nonnegative word `3481 n L + 3136 n lag`. -/
def bY (n L lag : ℕ) : ℕ := bOff n L + 3136 * n * lag

theorem neg_natAbs_le (a : ℤ) : -((a.natAbs : ℕ) : ℤ) ≤ a := by
  rcases Int.natAbs_eq a with h | h
  · rw [h]
    simp
  · rw [h]
    simp

/-- The absolute value of an integer difference of two natural numbers is
their `Nat.dist`. -/
theorem natAbs_sub_eq_dist {x : ℤ} {a b : ℕ} (h : (a : ℤ) - b = x) : x.natAbs = Nat.dist a b := by
  subst h
  by_cases hab : a ≤ b
  · rw [Nat.dist_eq_sub_of_le hab]
    have he : (a : ℤ) - b = -(((b - a : ℕ)) : ℤ) := by
      rw [Nat.cast_sub hab]
      ring
    rw [he, Int.natAbs_neg, Int.natAbs_natCast]
  · have hba : b ≤ a := by omega
    rw [Nat.dist_eq_sub_of_le_right hba]
    have he : (a : ℤ) - b = (((a - b : ℕ)) : ℤ) := by
      rw [Nat.cast_sub hba]
    rw [he, Int.natAbs_natCast]

/-- **The table-word bridge.**  The signed numerator's absolute value is the
distance of the two stored nonnegative words. -/
theorem bD_eq_dist {L n : ℕ} (hL : 0 < L) (r : Fin n → DNARead L)
    (s : Fin (L - 1)) (a b : DNA) (lag : ℕ) :
    bD n L (xiSum hL r s a b) lag =
      Nat.dist (bX n L (xiSum hL r s a b)) (bY n L lag) := by
  set xi := xiSum hL r s a b with hxi
  clear_value xi
  have hxib : (xi.natAbs : ℤ) ≤ (3481 * n : ℕ) := by
    have h := xiSum_abs hL r s a b
    rw [← hxi] at h
    exact_mod_cast h
  have hxi_lo : -(3481 * (n : ℤ)) ≤ xi := by
    have h1 := neg_natAbs_le xi
    have h2 : ((3481 * n : ℕ) : ℤ) = 3481 * (n : ℤ) := by push_cast; ring
    linarith
  have hxi_hi : xi ≤ 3481 * (n : ℤ) := by
    have h1 := Int.le_natAbs (a := xi)
    have h2 : ((3481 * n : ℕ) : ℤ) = 3481 * (n : ℤ) := by push_cast; ring
    linarith
  have hoff : (bOff n L : ℤ) = 3481 * (n : ℤ) * (L : ℤ) := by
    simp [bOff]
  have hC : (0 : ℤ) ≤ (bOff n L : ℤ) + (L : ℤ) * xi := by
    have hLz : (0 : ℤ) ≤ (L : ℤ) := by positivity
    have hmul : (L : ℤ) * (-(3481 * (n : ℤ))) ≤ (L : ℤ) * xi :=
      mul_le_mul_of_nonneg_left hxi_lo hLz
    nlinarith
  have hA : ((bX n L xi : ℕ) : ℤ) = (bOff n L : ℤ) + (L : ℤ) * xi :=
    Int.toNat_of_nonneg hC
  have hB : ((bY n L lag : ℕ) : ℤ) = (bOff n L : ℤ) + 3136 * (n : ℤ) * (lag : ℤ) := by
    simp [bY]
  have hsub : ((bX n L xi : ℕ) : ℤ) - bY n L lag = bNum n L xi lag := by
    rw [hA, hB]
    unfold bNum
    ring
  have h := natAbs_sub_eq_dist (x := bNum n L xi lag) hsub
  unfold bD
  exact h

set_option maxHeartbeats 800000 in
/-- The offset word stays a two-word value. -/
theorem bX_lt {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (r : Fin n → DNARead L) (s : Fin (L - 1)) (a b : DNA) :
    bX n L (xiSum (by omega) r s a b) < 2 ^ width n L := by
  have hL0 : 0 < L := by omega
  obtain ⟨hW, -, -, -, hNLP, -, -⟩ := gate_facts hgate hL hu
  set xi := xiSum hL0 r s a b with hxi
  clear_value xi
  have hxib : (xi.natAbs : ℤ) ≤ (3481 * n : ℕ) := by
    have h := xiSum_abs hL0 r s a b
    rw [← hxi] at h
    exact_mod_cast h
  have hxi_hi : xi ≤ 3481 * (n : ℤ) := by
    have h1 := Int.le_natAbs (a := xi)
    have h2 : ((3481 * n : ℕ) : ℤ) = 3481 * (n : ℤ) := by push_cast; ring
    linarith
  have hxi_lo : -(3481 * (n : ℤ)) ≤ xi := by
    have h1 := neg_natAbs_le xi
    have h2 : ((3481 * n : ℕ) : ℤ) = 3481 * (n : ℤ) := by push_cast; ring
    linarith
  have hoff : (bOff n L : ℤ) = 3481 * (n : ℤ) * (L : ℤ) := by
    simp [bOff]
  have hLz : (0 : ℤ) ≤ (L : ℤ) := by positivity
  have hC : (0 : ℤ) ≤ (bOff n L : ℤ) + (L : ℤ) * xi := by
    have hmul : (L : ℤ) * (-(3481 * (n : ℤ))) ≤ (L : ℤ) * xi :=
      mul_le_mul_of_nonneg_left hxi_lo hLz
    nlinarith
  have hA : ((bX n L xi : ℕ) : ℤ) = (bOff n L : ℤ) + (L : ℤ) * xi :=
    Int.toNat_of_nonneg hC
  have hle : ((bX n L xi : ℕ) : ℤ) ≤ ((6962 * n * L : ℕ) : ℤ) := by
    rw [hA]
    push_cast
    nlinarith
  have hbX : bX n L xi ≤ 6962 * n * L := by exact_mod_cast hle
  have hconst : (2 : ℕ) ^ 35 ≤ Pw n L := by
    have h := const_le_pw (c := 2 ^ 35) (by norm_num) hW
    rwa [pow_one] at h
  calc bX n L xi ≤ 6962 * n * L := hbX
    _ = 6962 * (n * L) := by ring
    _ ≤ (2 ^ 35) * Pw n L := Nat.mul_le_mul (by norm_num) hNLP
    _ ≤ Pw n L * Pw n L := Nat.mul_le_mul hconst le_rfl
    _ = Pw n L ^ 2 := by ring
    _ < 2 ^ width n L := pw_pow_lt_width (by norm_num) (by omega)

set_option maxHeartbeats 800000 in
/-- The target word stays a two-word value. -/
theorem bY_lt {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (lag : ℕ) (hlag : lag ≤ L) :
    bY n L lag < 2 ^ width n L := by
  obtain ⟨hW, -, -, -, hNLP, -, -⟩ := gate_facts hgate hL hu
  have hbY : bY n L lag ≤ 6617 * n * L := by
    unfold bY bOff
    nlinarith [Nat.mul_le_mul_left n hlag]
  have hconst : (2 : ℕ) ^ 35 ≤ Pw n L := by
    have h := const_le_pw (c := 2 ^ 35) (by norm_num) hW
    rwa [pow_one] at h
  calc bY n L lag ≤ 6617 * n * L := hbY
    _ = 6617 * (n * L) := by ring
    _ ≤ (2 ^ 35) * Pw n L := Nat.mul_le_mul (by norm_num) hNLP
    _ ≤ Pw n L * Pw n L := Nat.mul_le_mul hconst le_rfl
    _ = Pw n L ^ 2 := by ring
    _ < 2 ^ width n L := pw_pow_lt_width (by norm_num) (by omega)

end AssemblyP1.Noisy5BLGuardRAM7
