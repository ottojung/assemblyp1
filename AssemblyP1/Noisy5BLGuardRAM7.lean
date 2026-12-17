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

This is a partial refinement of one named stage: the table walk is refined
(`bndBody_runs`, `bndLoop_runs`), but the table build (the `xiSum` and
`lagCount` words from the reads and the genome), the `(S)` branch and the
short-circuit assembly of `psiOK` are not, so E43 stays OPEN.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM7

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  bin_lt_val bin_eq_val AgreeExcept regVal_execBlock_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM5 (regVal_carry')
open AssemblyP1.Noisy5BLGuardRAM6 (agree_trans)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (regVal_of_preserves)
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
/-- The offset numerator `3481 n L + L xi`. -/
def rX : Reg := 11
/-- Scratch. -/
def rY : Reg := 12
/-- Base address of the `(BND)` table. -/
def rBase : Reg := 13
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
/-- The offset `3481 n L`. -/
def rC : Reg := 21
/-- Current cardinality / scratch. -/
def rCard : Reg := 22

attribute [local simp] rN rL rU rBit rD rT rDen rTmp rTmp2 rA rB rX rY rBase rLag rPtr rRem
  rOK rHalf rOne rC rCard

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

theorem bndAbs_preserves {r : Reg} (h : r ∉ [rTmp, rY, rTmp2, rA, rB, rD]) :
    preserves r (block bndAbs) := by
  apply preserves_block
  intro i hi
  simp only [bndAbs, List.mem_cons, List.mem_nil_iff, or_false] at hi
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [preservesInstr] <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

theorem bndAbs_runs {w : ℕ} (s : State w) (xp lag n c : ℕ)
    (hX : regVal s rX = xp) (hLag : regVal s rLag = lag) (hN : regVal s rN = n)
    (hC : regVal s rC = c)
    (h3136 : 3136 < 2 ^ w) (h1 : 3136 * n < 2 ^ w)
    (h2 : 3136 * n * lag < 2 ^ w) (h3 : 3136 * n * lag + c < 2 ^ w)
    (h4 : xp < 2 ^ w) :
    ∃ t, Runs (block bndAbs) s t 15 ∧
      regVal t rD = Nat.dist xp (3136 * n * lag + c) ∧
      AgreeExcept s t [rTmp, rY, rTmp2, rA, rB, rD] := by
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
  refine ⟨a6, hbody, ?_, fun rr hr => regVal_of_preserves hbody (bndAbs_preserves hr)⟩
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
theorem bndCmp_preserves {r : Reg} (h : r ∉ [rA, rB, rTmp, rTmp2, rBit]) :
    preserves r (block bndCmp) := by
  apply preserves_block
  intro i hi
  simp only [bndCmp, List.mem_cons, List.mem_nil_iff, or_false] at hi
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [preservesInstr] <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

theorem bndCmp_runs {w : ℕ} (s : State w) (d n t den : ℕ)
    (hD : regVal s rD = d) (hN : regVal s rN = n) (hT : regVal s rT = t)
    (hDen : regVal s rDen = den)
    (h1 : d * d < 2 ^ w) (h2 : d * d * n < 2 ^ w)
    (h3 : t * den < 2 ^ w) (h4 : t * den * den < 2 ^ w) (hw1 : 1 < 2 ^ w) :
    ∃ t', Runs (block bndCmp) s t' 15 ∧
      regVal t' rBit = (if d ^ 2 * n ≤ t * den ^ 2 then 1 else 0) ∧
      AgreeExcept s t' [rA, rB, rTmp, rTmp2, rBit] := by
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
  refine ⟨a6, hbody, ?_, fun rr hr => regVal_of_preserves hbody (bndCmp_preserves hr)⟩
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
/-- Number of `(BND)` coordinates: `16 (L-1)` pairs `(s, a, b)`. -/
def GB (L : ℕ) : ℕ := 16 * (L - 1)

/-- The coordinate of a flat table index: `j = 16 s + 4 a + b`. -/
def coordAt (L : ℕ) (j : Fin (GB L)) : Fin (L - 1) × DNA × DNA :=
  (⟨j.val / 16, by
      have hj := j.isLt
      unfold GB at hj
      exact Nat.div_lt_of_lt_mul hj⟩,
   ⟨(j.val % 16) / 4, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by norm_num))⟩,
   ⟨j.val % 4, Nat.mod_lt _ (by norm_num)⟩)

/-- The flat index of a coordinate. -/
def coordIdx {L : ℕ} (s : Fin (L - 1)) (a b : DNA) : ℕ := s.val * 16 + a.val * 4 + b.val

theorem coordIdx_coordAt (L : ℕ) (j : Fin (GB L)) :
    coordIdx (coordAt L j).1 (coordAt L j).2.1 (coordAt L j).2.2 = j.val := by
  have h1 : 16 * (j.val / 16) + j.val % 16 = j.val := Nat.div_add_mod ..
  have h2 : 4 * (j.val % 16 / 4) + (j.val % 16) % 4 = j.val % 16 := Nat.div_add_mod ..
  have h3 : (j.val % 16) % 4 = j.val % 4 := by
    rw [show (16 : ℕ) = 4 * 4 from rfl, Nat.mod_mul_right_mod]
  have h1' : j.val / 16 * 16 + j.val % 16 = j.val := by rw [Nat.mul_comm]; exact h1
  have h2' : j.val % 16 / 4 * 4 + (j.val % 16) % 4 = j.val % 16 := by
    rw [Nat.mul_comm]; exact h2
  unfold coordIdx coordAt
  show j.val / 16 * 16 + j.val % 16 / 4 * 4 + j.val % 4 = j.val
  omega

theorem coordIdx_lt {L : ℕ} (s : Fin (L - 1)) (a b : DNA) : coordIdx s a b < GB L := by
  have h1 := s.isLt
  have h2 := a.isLt
  have h3 := b.isLt
  unfold coordIdx GB
  omega

theorem coordAt_coordIdx {L : ℕ} (s : Fin (L - 1)) (a b : DNA) :
    coordAt L ⟨coordIdx s a b, coordIdx_lt s a b⟩ = (s, a, b) := by
  have hj : coordIdx s a b = s.val * 16 + (a.val * 4 + b.val) := by
    unfold coordIdx
    ring
  have hlt : a.val * 4 + b.val < 16 := by
    have h1 := a.isLt
    have h2 := b.isLt
    omega
  have ha := a.isLt
  have hb := b.isLt
  simp only [coordAt]
  apply Prod.ext
  · apply Fin.ext
    show coordIdx s a b / 16 = s.val
    omega
  · apply Prod.ext
    · apply Fin.ext
      show coordIdx s a b % 16 / 4 = a.val
      omega
    · apply Fin.ext
      show coordIdx s a b % 4 = b.val
      omega

/-- The table of the `(BND)` stage: two words per coordinate, the offset
numerator `bX` and the lag count. -/
def BTabMem {w : ℕ} (st : State w) (base : ℕ) {L n : ℕ} (hL : 0 < L)
    (g : DNARead L) (r : Fin n → DNARead L) : Prop :=
  ∀ j : Fin (GB L),
    st.mem (encode w (base + 2 * j.val)) =
      encode w (bX n L (xiSum hL r (coordAt L j).1 (coordAt L j).2.1 (coordAt L j).2.2)) ∧
    st.mem (encode w (base + 2 * j.val + 1)) =
      encode w (lagCount hL g ((coordAt L j).1.val + 1) (coordAt L j).2.2 (coordAt L j).2.1)

/-- The pass bit of coordinate `j`. -/
def coordOK {L n : ℕ} (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (j : Fin (GB L)) : Bool :=
  bPass n L u (xiSum hL r (coordAt L j).1 (coordAt L j).2.1 (coordAt L j).2.2)
    (lagCount hL g ((coordAt L j).1.val + 1) (coordAt L j).2.2 (coordAt L j).2.1)

theorem coordOK_eq {L n : ℕ} (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (s : Fin (L - 1)) (a b : DNA) :
    coordOK hL u g r ⟨coordIdx s a b, coordIdx_lt s a b⟩ =
      bPass n L u (xiSum hL r s a b) (lagCount hL g (s.val + 1) b a) := by
  unfold coordOK
  rw [coordAt_coordIdx]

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

/-! ## 7. The load block and the whole coordinate body -/

/-- Load the two table words of the current coordinate and advance the
pointer by two. -/
def bndLoad : List Instr :=
  [.load rX rPtr, .bin .add rPtr rPtr rOne, .load rLag rPtr, .bin .add rPtr rPtr rOne]

theorem bndLoad_length : bndLoad.length = 4 := rfl

theorem bndLoad_preserves {r : Reg} (h : r ∉ [rX, rPtr, rLag]) : preserves r (block bndLoad) := by
  apply preserves_block
  intro i hi
  simp only [bndLoad, List.mem_cons, List.mem_nil_iff, or_false] at hi
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
  obtain ⟨h1, h2, h3⟩ := h
  rcases hi with rfl | rfl | rfl | rfl <;> simp only [preservesInstr] <;>
    first | exact h1 | exact h2 | exact h3

theorem bndLoad_runs {w : ℕ} (s : State w) (p xp lag : ℕ)
    (hPtr : regVal s rPtr = p) (hOne : regVal s rOne = 1)
    (hM0 : s.mem (encode w p) = encode w xp)
    (hM1 : s.mem (encode w (p + 1)) = encode w lag)
    (hp : p + 2 < 2 ^ w) (hxp : xp < 2 ^ w) (hlag : lag < 2 ^ w) :
    ∃ t, Runs (block bndLoad) s t 9 ∧
      regVal t rX = xp ∧ regVal t rLag = lag ∧ regVal t rPtr = p + 2 ∧
      AgreeExcept s t [rX, rPtr, rLag] := by
  let a0 := (Instr.load rX rPtr).exec s
  let a1 := (Instr.bin .add rPtr rPtr rOne).exec a0
  let a2 := (Instr.load rLag rPtr).exec a1
  let a3 := (Instr.bin .add rPtr rPtr rOne).exec a2
  have hbody : Runs (block bndLoad) s a3 9 := by
    have h := block_runs bndLoad s
    have he : execBlock bndLoad s = a3 := rfl
    rw [he] at h
    rwa [bndLoad_length] at h
  have p0 : regVal a0 rX = xp := load_val s rX rPtr p xp hPtr hM0 hxp
  have p0Ptr : regVal a0 rPtr = p := by simpa [a0, Instr.exec, at_put_other] using hPtr
  have p0One : regVal a0 rOne = 1 := by simpa [a0, Instr.exec, at_put_other] using hOne
  have p1 : regVal a1 rPtr = p + 1 := bin_add_val a0 rPtr rPtr rOne p 1 p0Ptr p0One (by omega)
  have p2 : regVal a2 rLag = lag := load_val a1 rLag rPtr (p + 1) lag p1 hM1 hlag
  have p2Ptr : regVal a2 rPtr = p + 1 := by simpa [a2, Instr.exec, at_put_other] using p1
  have p2One : regVal a2 rOne = 1 := by
    simpa [a2, a1, a0, Instr.exec, at_put_other] using hOne
  have p3 : regVal a3 rPtr = p + 2 :=
    bin_add_val a2 rPtr rPtr rOne (p + 1) 1 p2Ptr p2One (by omega)
  refine ⟨a3, hbody, ?_, ?_, p3, fun rr hr => regVal_of_preserves hbody (bndLoad_preserves hr)⟩
  · exact regVal_carry' bndLoad s (j := 0) (k := 4) (by decide) p0 (by decide)
  · exact regVal_carry' bndLoad s (j := 2) (k := 4) (by decide) p2 (by decide)

/-- The accumulator update `ok := ok * bit` and the remaining-count decrement. -/
def bndMul : List Instr := [.bin .mul rOK rOK rBit, .bin .sub rRem rRem rOne]

/-- The whole per-coordinate body: load, absolute numerator, comparison and
accumulator update. -/
def bndCoord : Code :=
  .seq (block bndLoad) (.seq (block bndAbs) (.seq (block bndCmp) (block bndMul)))

/-- **The coordinate body.**  From a state holding the two table words of one
coordinate, `d = Nat.dist xp (3136 n lag + c)`, the threshold numerator `t`,
the denominator `den` and the fits, the body runs in `47` steps, leaves the
pointer advanced by two, the comparison bit in `rBit`, and preserves the
persistent registers. -/
theorem bndBody_runs {w : ℕ} (s : State w) (p xp lag n t den c ok L u : ℕ)
    (hN : regVal s rN = n) (hLr : regVal s rL = L) (hU : regVal s rU = u)
    (hT : regVal s rT = t) (hDen : regVal s rDen = den)
    (hC : regVal s rC = c) (hOne : regVal s rOne = 1) (hOK : regVal s rOK = ok)
    (hPtr : regVal s rPtr = p)
    (hM0 : s.mem (encode w p) = encode w xp)
    (hM1 : s.mem (encode w (p + 1)) = encode w lag)
    (hp2 : p + 2 < 2 ^ w) (hw1 : 1 < 2 ^ w) (hxp : xp < 2 ^ w) (hlag : lag < 2 ^ w)
    (h3136 : 3136 < 2 ^ w) (h3136n : 3136 * n < 2 ^ w)
    (h3136nl : 3136 * n * lag < 2 ^ w) (hct : 3136 * n * lag + c < 2 ^ w)
    (hd2 : Nat.dist xp (3136 * n * lag + c) * Nat.dist xp (3136 * n * lag + c) < 2 ^ w)
    (hd2n : Nat.dist xp (3136 * n * lag + c) ^ 2 * n < 2 ^ w)
    (htd : t * den < 2 ^ w) (htdd : t * den * den < 2 ^ w)
    (hokmul : ok * (if Nat.dist xp (3136 * n * lag + c) ^ 2 * n ≤ t * den ^ 2 then 1 else 0)
      < 2 ^ w) :
    ∃ t', Runs bndCoord s t' 47 ∧
      regVal t' rPtr = p + 2 ∧
      regVal t' rBit =
        (if Nat.dist xp (3136 * n * lag + c) ^ 2 * n ≤ t * den ^ 2 then 1 else 0) ∧
      regVal t' rOK =
        ok * (if Nat.dist xp (3136 * n * lag + c) ^ 2 * n ≤ t * den ^ 2 then 1 else 0) ∧
      regVal t' rN = n ∧ regVal t' rL = L ∧ regVal t' rU = u ∧
      regVal t' rC = c ∧ regVal t' rT = t ∧ regVal t' rDen = den ∧
      regVal t' rOne = 1 ∧ regVal t' rRem = regVal s rRem - 1 := by
  obtain ⟨s1, hR1, hX1, hLag1, hPtr1, hA1⟩ :=
    bndLoad_runs s p xp lag hPtr hOne hM0 hM1 hp2 hxp hlag
  obtain ⟨s2, hR2, hD2, hA2⟩ :=
    bndAbs_runs s1 xp lag n c hX1 hLag1
      (hA1 rN (by decide) |>.trans hN) (hA1 rC (by decide) |>.trans hC)
      h3136 h3136n h3136nl hct hxp
  obtain ⟨s3, hR3, hBit3, hA3⟩ :=
    bndCmp_runs s2 (Nat.dist xp (3136 * n * lag + c)) n t den
      hD2 (hA2 rN (by decide) |>.trans (hA1 rN (by decide) |>.trans hN))
      (hA2 rT (by decide) |>.trans (hA1 rT (by decide) |>.trans hT))
      (hA2 rDen (by decide) |>.trans (hA1 rDen (by decide) |>.trans hDen))
      hd2 (by simpa [pow_two] using hd2n) htd htdd hw1
  have hAgr3 := agree_trans hA1 (agree_trans hA2 hA3)
  let m := (Instr.bin .mul rOK rOK rBit).exec s3
  let s4 := (Instr.bin .sub rRem rRem rOne).exec m
  have hR4 : Runs (block bndMul) s3 s4 5 := by
    have h := block_runs bndMul s3
    have he : execBlock bndMul s3 = s4 := rfl
    rw [he] at h
    rwa [show bndMul.length = 2 from rfl] at h
  have hOK3 : regVal s3 rOK = ok :=
    (hA3 rOK (by decide)).trans ((hA2 rOK (by decide)).trans ((hA1 rOK (by decide)).trans hOK))
  have hRBit3 : regVal s3 rBit =
      (if Nat.dist xp (3136 * n * lag + c) ^ 2 * n ≤ t * den ^ 2 then 1 else 0) := hBit3
  have hmOK : regVal m rOK =
      ok * (if Nat.dist xp (3136 * n * lag + c) ^ 2 * n ≤ t * den ^ 2 then 1 else 0) :=
    bin_mul_val s3 rOK rOK rBit ok _ hOK3 hRBit3 hokmul
  have hmRem : regVal m rRem = regVal s rRem := by
    have h := hAgr3 rRem (by decide)
    simpa [m, Instr.exec, at_put_other] using h
  have hmOne : regVal m rOne = 1 := by
    have h := (hAgr3 rOne (by decide)).trans hOne
    simpa [m, Instr.exec, at_put_other] using h
  have hOK4 : regVal s4 rOK =
      ok * (if Nat.dist xp (3136 * n * lag + c) ^ 2 * n ≤ t * den ^ 2 then 1 else 0) := by
    simpa [s4, m, Instr.exec, at_put_other] using hmOK
  have hRem4 : regVal s4 rRem = regVal s rRem - 1 := by
    have h := bin_sub_val m rRem rRem rOne (regVal s rRem) 1 hmRem hmOne
    simpa [s4] using h
  have hA4 : AgreeExcept s3 s4 [rOK, rRem] := by
    intro rr hr
    exact regVal_execBlock_of_preserves bndMul s3 rr (by
      intro i hi
      simp only [bndMul, List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl
      · simp only [preservesInstr]
        exact fun h => hr (by simp [h])
      · simp only [preservesInstr]
        exact fun h => hr (by simp [h]))
  have hAgr := agree_trans hA1 (agree_trans hA2 (agree_trans hA3 hA4))
  have hPtr3 : regVal s3 rPtr = p + 2 :=
    (hA3 rPtr (by decide)).trans ((hA2 rPtr (by decide)).trans hPtr1)
  refine ⟨s4, Runs.seq hR1 (Runs.seq hR2 (Runs.seq hR3 hR4)), hPtr3, ?_, hOK4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpres : regVal s4 rBit = regVal s3 rBit :=
      regVal_execBlock_of_preserves bndMul s3 rBit (fun i hi => by
        simp only [bndMul, List.mem_cons, List.mem_nil_iff, or_false] at hi
        rcases hi with rfl | rfl <;>
          simp only [preservesInstr] <;> decide)
    exact hpres.trans hRBit3
  · exact (hAgr rN (by decide)).trans hN
  · exact (hAgr rL (by decide)).trans hLr
  · exact (hAgr rU (by decide)).trans hU
  · exact (hAgr rC (by decide)).trans hC
  · exact (hAgr rT (by decide)).trans hT
  · exact (hAgr rDen (by decide)).trans hDen
  · exact (hAgr rOne (by decide)).trans hOne
  · exact hRem4

/-! ## 8. The word fits of one coordinate -/

/-- The offset numerator word of coordinate `j`. -/
def coordXp {L n : ℕ} (hL : 0 < L) (r : Fin n → DNARead L) (j : Fin (GB L)) : ℕ :=
  bX n L (xiSum hL r (coordAt L j).1 (coordAt L j).2.1 (coordAt L j).2.2)

/-- The lag-count word of coordinate `j`. -/
def coordLag {L : ℕ} (hL : 0 < L) (g : DNARead L) (j : Fin (GB L)) : ℕ :=
  lagCount hL g ((coordAt L j).1.val + 1) (coordAt L j).2.2 (coordAt L j).2.1

/-- The absolute numerator word of coordinate `j`. -/
def coordD {L n : ℕ} (hL : 0 < L) (g : DNARead L) (r : Fin n → DNARead L)
    (j : Fin (GB L)) : ℕ :=
  Nat.dist (coordXp hL r j) (3136 * n * coordLag hL g j + bOff n L)

set_option maxHeartbeats 800000 in
/-- Every word fit the coordinate body needs, under the gate. -/
theorem bndCoordFits {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hn : 0 < n) (hL0 : 0 < L) (g : DNARead L) (r : Fin n → DNARead L) (j : Fin (GB L)) :
    coordD hL0 g r j * coordD hL0 g r j < 2 ^ width n L ∧
    coordD hL0 g r j ^ 2 * n < 2 ^ width n L ∧
    bT L u * bDen n L < 2 ^ width n L ∧ bT L u * bDen n L * bDen n L < 2 ^ width n L ∧
    3136 < 2 ^ width n L ∧ 3136 * n < 2 ^ width n L ∧
    3136 * n * coordLag hL0 g j < 2 ^ width n L ∧
    3136 * n * coordLag hL0 g j + bOff n L < 2 ^ width n L ∧
    coordXp hL0 r j < 2 ^ width n L ∧ coordLag hL0 g j < 2 ^ width n L ∧
    1 < 2 ^ width n L := by
  unfold coordXp coordLag coordD
  obtain ⟨hW, hn0, hnP, hLP, hNLP, -, -⟩ := gate_facts hgate hL hu
  set s := (coordAt L j).1 with hs
  set a := (coordAt L j).2.1 with ha
  set b := (coordAt L j).2.2 with hb
  set xi := xiSum hL0 r s a b with hxi
  set lag := lagCount hL0 g (s.val + 1) b a with hlag
  have hd : Nat.dist (bX n L xi) (3136 * n * lag + bOff n L) = bD n L xi lag := by
    have h := bD_eq_dist hL0 r s a b lag
    unfold bY at h
    rw [Nat.add_comm]
    exact h.symm
  have had := bndFit hgate hL hu hn hL0 g r s a b
  obtain ⟨hc1, hc2⟩ := had.2.2.2.2
  have hd2n : Nat.dist (bX n L xi) (3136 * n * lag + bOff n L) ^ 2 * n < 2 ^ width n L := by
    rw [hd]
    rwa [bndDiff_num hn hL0 g r s a b, tauBSq_den hn] at hc1
  have htdd : bT L u * bDen n L * bDen n L < 2 ^ width n L := by
    have h := hc2
    rw [tauBSq_num hn, bndDiff_den hn hL0 g r s a b] at h
    rw [Int.natAbs_natCast] at h
    calc bT L u * bDen n L * bDen n L = bT L u * bDen n L ^ 2 := by ring
      _ < 2 ^ width n L := h
  have hden1 : 1 ≤ bDen n L := by
    unfold bDen
    calc 1 ≤ n * L := Nat.succ_le_of_lt (Nat.mul_pos hn0 (by omega))
      _ ≤ 3136 * (n * L) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 3136 * n * L := by ring
  have hd2 : Nat.dist (bX n L xi) (3136 * n * lag + bOff n L) *
      Nat.dist (bX n L xi) (3136 * n * lag + bOff n L) < 2 ^ width n L := by
    have h1 : Nat.dist (bX n L xi) (3136 * n * lag + bOff n L) ^ 2 ≤
        Nat.dist (bX n L xi) (3136 * n * lag + bOff n L) ^ 2 * n := by
      calc Nat.dist (bX n L xi) (3136 * n * lag + bOff n L) ^ 2 =
          Nat.dist (bX n L xi) (3136 * n * lag + bOff n L) ^ 2 * 1 := by ring
        _ ≤ Nat.dist (bX n L xi) (3136 * n * lag + bOff n L) ^ 2 * n :=
            Nat.mul_le_mul_left _ (by omega)
    calc Nat.dist (bX n L xi) (3136 * n * lag + bOff n L) *
          Nat.dist (bX n L xi) (3136 * n * lag + bOff n L)
        = Nat.dist (bX n L xi) (3136 * n * lag + bOff n L) ^ 2 := by ring
      _ ≤ Nat.dist (bX n L xi) (3136 * n * lag + bOff n L) ^ 2 * n := h1
      _ < 2 ^ width n L := hd2n
  have htd : bT L u * bDen n L < 2 ^ width n L := by
    have h1 : bT L u * bDen n L ≤ bT L u * bDen n L * bDen n L := by
      calc bT L u * bDen n L = bT L u * bDen n L * 1 := by ring
        _ ≤ bT L u * bDen n L * bDen n L := Nat.mul_le_mul_left _ hden1
    exact lt_of_le_of_lt h1 htdd
  have h3136P : 3136 ≤ Pw n L := by
    have h := const_le_pw (c := 3136) (by norm_num) hW
    rwa [pow_one] at h
  have h3136 : 3136 < 2 ^ width n L := by
    have h2 : Pw n L ^ 1 < 2 ^ width n L := pw_pow_lt_width (by norm_num) (by omega)
    rw [pow_one] at h2
    exact lt_of_le_of_lt h3136P h2
  have h3136n : 3136 * n < 2 ^ width n L := by
    have h1 : 3136 * n ≤ Pw n L * Pw n L :=
      Nat.mul_le_mul h3136P hnP
    have h2 : Pw n L * Pw n L < 2 ^ width n L := by
      have h := pw_pow_lt_width (n := n) (L := L) (a := 2) (by norm_num) (by omega)
      rw [pow_two] at h
      exact h
    exact lt_of_le_of_lt h1 h2
  have hlagL : lag ≤ L := lagCount_le hL0 g _ b a
  have hlagP : lag ≤ Pw n L := hlagL.trans hLP
  have hlag : lag < 2 ^ width n L := by
    have h2 : Pw n L ^ 1 < 2 ^ width n L := pw_pow_lt_width (by norm_num) (by omega)
    rw [pow_one] at h2
    exact lt_of_le_of_lt hlagP h2
  have h3136nl : 3136 * n * lag < 2 ^ width n L := by
    have h1 : 3136 * n * lag ≤ Pw n L ^ 2 * Pw n L :=
      Nat.mul_le_mul (by
        calc 3136 * n ≤ Pw n L * Pw n L := Nat.mul_le_mul h3136P hnP
          _ = Pw n L ^ 2 := by ring) hlagP
    have h2 : Pw n L ^ 2 * Pw n L < 2 ^ width n L := by
      have h := pw_pow_lt_width (n := n) (L := L) (a := 3) (by norm_num) (by omega)
      rw [show Pw n L ^ 3 = Pw n L ^ 2 * Pw n L from by ring] at h
      exact h
    exact lt_of_le_of_lt h1 h2
  have hxp : bX n L xi < 2 ^ width n L := bX_lt hgate hL hu r s a b
  have hct : 3136 * n * lag + bOff n L < 2 ^ width n L := by
    have h := bY_lt hgate hL hu lag hlagL
    rw [show bY n L lag = 3136 * n * lag + bOff n L from by unfold bY; ring] at h
    exact h
  have hw1 : 1 < 2 ^ width n L := by
    have h := pw_pow_lt_width (n := n) (L := L) (a := 0) (by norm_num) (by omega)
    rw [pow_zero] at h
    exact h
  exact ⟨hd2, hd2n, htd, htdd, h3136, h3136n, h3136nl, hct, hxp, hlag, hw1⟩

/-! ## 9. The loop over the table -/

/-- The loop invariant: `i` coordinates are done, `rem = GB - i`, the pointer
is `base + 2i`, and the accumulator is the conjunction of the first `i`. -/
structure BLoopInv {w : ℕ} (st : State w) (n L u base : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (hL0 : 0 < L) (i ok : ℕ) : Prop where
  hN : regVal st rN = n
  hLr : regVal st rL = L
  hU : regVal st rU = u
  hC : regVal st rC = bOff n L
  hT : regVal st rT = bT L u
  hDen : regVal st rDen = bDen n L
  hOne : regVal st rOne = 1
  hPtr : regVal st rPtr = base + 2 * i
  hRem : regVal st rRem = GB L - i
  hOK : regVal st rOK = ok
  hOKeq : ok = if (∀ j : Fin (GB L), j.val < i → coordOK hL0 u g r j = true) then 1 else 0
  htab : BTabMem st base hL0 g r
  hi : i ≤ GB L

/-- The `(BND)` table loop. -/
def bndLoop : Code := .loop rRem bndCoord

theorem mul_indicator (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then 1 else 0) * (if Q then 1 else 0) = (if P ∧ Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem forall_lt_succ {G : ℕ} (P : Fin G → Bool) (i : ℕ) (hi : i < G) :
    ((∀ j : Fin G, j.val < i → P j = true) ∧ P ⟨i, hi⟩ = true) ↔
      (∀ j : Fin G, j.val < i + 1 → P j = true) := by
  constructor
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact h1 j h
    · have e : j = ⟨i, hi⟩ := Fin.ext h
      rw [e]
      exact h2
  · intro h
    exact ⟨fun j hj => h j (by omega), h ⟨i, hi⟩ (Nat.lt_succ_self i)⟩

set_option maxHeartbeats 800000 in
/-- One loop step: from the invariant at `j` the body runs in `47` steps and
re-establishes the invariant at `j+1` with the accumulator multiplied by the
coordinate's pass bit. -/
theorem bndStep {n L u base : ℕ} (st : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hn : 0 < n) (hL0 : 0 < L) (hbase : base + 2 * GB L < 2 ^ width n L)
    (j : Fin (GB L)) (ok : ℕ) (inv : BLoopInv st n L u base g r hL0 j.val ok) :
    ∃ t, Runs bndCoord st t 47 ∧
      BLoopInv t n L u base g r hL0 (j.val + 1)
        (ok * (if coordOK hL0 u g r j = true then 1 else 0)) := by
  obtain ⟨hd2, hd2n, htd, htdd, h3136, h3136n, h3136nl, hct, hxp, hlag, hw1⟩ :=
    bndCoordFits hgate hL hu hn hL0 g r j
  have hp2 : base + 2 * j.val + 2 < 2 ^ width n L := by
    have := j.isLt
    omega
  have hok1 : ok ≤ 1 := by
    rw [inv.hOKeq]
    split <;> omega
  have hbit1 : (if Nat.dist (coordXp hL0 r j) (3136 * n * coordLag hL0 g j + bOff n L) ^ 2 * n ≤
      bT L u * bDen n L ^ 2 then 1 else 0) ≤ 1 := by
    split <;> omega
  have hokmul : ok * (if Nat.dist (coordXp hL0 r j) (3136 * n * coordLag hL0 g j + bOff n L) ^ 2 * n ≤
      bT L u * bDen n L ^ 2 then 1 else 0) < 2 ^ width n L := by
    have h2 : ok * (if Nat.dist (coordXp hL0 r j) (3136 * n * coordLag hL0 g j + bOff n L) ^ 2 * n ≤
        bT L u * bDen n L ^ 2 then 1 else 0) ≤ 1 := by
      calc ok * (if Nat.dist (coordXp hL0 r j) (3136 * n * coordLag hL0 g j + bOff n L) ^ 2 * n ≤
          bT L u * bDen n L ^ 2 then 1 else 0) ≤ 1 * 1 := Nat.mul_le_mul hok1 hbit1
        _ = 1 := by ring
    omega
  obtain ⟨t, hbody, hPtr, hBit, hOK, hN, hLr, hU, hC, hT, hDen, hOne, hRem⟩ :=
    bndBody_runs st (base + 2 * j.val) (coordXp hL0 r j) (coordLag hL0 g j) n
      (bT L u) (bDen n L) (bOff n L) ok L u
      inv.hN inv.hLr inv.hU inv.hT inv.hDen inv.hC inv.hOne inv.hOK inv.hPtr
      (inv.htab j).1 (inv.htab j).2 hp2 hw1 hxp hlag h3136 h3136n h3136nl hct hd2 hd2n htd htdd
      hokmul
  have hb : (if Nat.dist (coordXp hL0 r j) (3136 * n * coordLag hL0 g j + bOff n L) ^ 2 * n ≤
      bT L u * bDen n L ^ 2 then 1 else 0) =
      (if coordOK hL0 u g r j = true then 1 else 0) := by
    have hd : Nat.dist (coordXp hL0 r j) (3136 * n * coordLag hL0 g j + bOff n L) =
        bD n L (xiSum hL0 r (coordAt L j).1 (coordAt L j).2.1 (coordAt L j).2.2)
          (lagCount hL0 g ((coordAt L j).1.val + 1) (coordAt L j).2.2 (coordAt L j).2.1) := by
      have h := bD_eq_dist hL0 r (coordAt L j).1 (coordAt L j).2.1 (coordAt L j).2.2
        (lagCount hL0 g ((coordAt L j).1.val + 1) (coordAt L j).2.2 (coordAt L j).2.1)
      unfold bY at h
      unfold coordXp coordLag
      rw [Nat.add_comm]
      exact h.symm
    rw [hd]
    unfold coordOK bPass
    by_cases h : bD n L (xiSum hL0 r (coordAt L j).1 (coordAt L j).2.1 (coordAt L j).2.2)
        (lagCount hL0 g ((coordAt L j).1.val + 1) (coordAt L j).2.2 (coordAt L j).2.1) ^ 2 * n ≤
        bT L u * bDen n L ^ 2
    · rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]
    · rw [ite_eq_right h, ite_eq_right (fun hh => h (of_decide_eq_true hh))]
  have hOKeq : ok * (if coordOK hL0 u g r j = true then 1 else 0) =
      if (∀ j' : Fin (GB L), j'.val < j.val + 1 → coordOK hL0 u g r j' = true) then 1 else 0 := by
    have hC : (∀ j' : Fin (GB L), j'.val < j.val + 1 → coordOK hL0 u g r j' = true) ↔
        (∀ j' : Fin (GB L), j'.val < j.val → coordOK hL0 u g r j' = true) ∧
          coordOK hL0 u g r j = true := by
      constructor
      · intro h
        exact ⟨fun j' hj => h j' (by omega), h j (by omega)⟩
      · rintro ⟨h1, h2⟩ j' hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact h1 j' h
        · have e : j' = j := Fin.ext h
          rw [e]
          exact h2
    by_cases hA : (∀ j', j'.val < j.val → coordOK hL0 u g r j' = true)
    · have hok : ok = 1 := by rw [inv.hOKeq, ite_eq_left hA]
      rw [hok, one_mul]
      by_cases hB : coordOK hL0 u g r j = true
      · rw [ite_eq_left hB, ite_eq_left (hC.mpr ⟨hA, hB⟩)]
      · rw [ite_eq_right hB, ite_eq_right (fun h => hB (hC.mp h).2)]
    · have hok : ok = 0 := by rw [inv.hOKeq, ite_eq_right hA]
      rw [hok, zero_mul, ite_eq_right (fun h => hA (hC.mp h).1)]
  have hOK' : regVal t rOK = ok * (if coordOK hL0 u g r j = true then 1 else 0) := by
    rw [hOK, hb]
  refine ⟨t, hbody, ?_⟩
  refine ⟨hN, hLr, hU, hC, hT, hDen, hOne, ?_, ?_, hOK', hOKeq, ?_, ?_⟩
  · rw [hPtr]
    ring
  · rw [hRem, inv.hRem]
    omega
  · intro j'
    have hm : t.mem = st.mem := AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hbody
      ⟨AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide),
        AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide),
        AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide),
        AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide)⟩
    rw [hm]
    exact inv.htab j'
  · exact Nat.succ_le_of_lt j.isLt

set_option maxHeartbeats 800000 in
/-- **The `(BND)` loop.**  From the invariant at `i` it runs `GB - i`
coordinates at `48` steps each plus the final test, leaving `rem = 0`, the
pointer at `base + 2 GB` and the accumulator equal to the conjunction of all
coordinates. -/
theorem bndLoop_runs {n L u base : ℕ} (st : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hn : 0 < n) (hL0 : 0 < L) (hbase : base + 2 * GB L < 2 ^ width n L)
    (i ok : ℕ) (inv : BLoopInv st n L u base g r hL0 i ok) :
    ∃ t K, Runs bndLoop st t K ∧ K = 48 * (GB L - i) + 1 ∧
      regVal t rOK =
        (if (∀ j : Fin (GB L), coordOK hL0 u g r j = true) then 1 else 0) ∧
      regVal t rRem = 0 ∧ regVal t rPtr = base + 2 * GB L := by
  have aux : ∀ k, ∀ (s : State (width n L)) (ii cc : ℕ), ii + k = GB L →
      BLoopInv s n L u base g r hL0 ii cc →
      ∃ t K, Runs bndLoop s t K ∧ K = 48 * k + 1 ∧
        regVal t rOK =
          (if (∀ j : Fin (GB L), coordOK hL0 u g r j = true) then 1 else 0) ∧
        regVal t rRem = 0 ∧ regVal t rPtr = base + 2 * GB L := by
    intro k
    induction k with
    | zero =>
        intro s ii cc hk inv
        have hii : ii = GB L := by omega
        have hrem : regVal s rRem = 0 := by rw [inv.hRem, hii]; omega
        refine ⟨s, 1, Runs.done hrem, by omega, ?_, hrem, ?_⟩
        · have key : (∀ j : Fin (GB L), j.val < ii → coordOK hL0 u g r j = true) ↔
              (∀ j : Fin (GB L), coordOK hL0 u g r j = true) := by
            constructor
            · intro h j
              exact h j (by omega)
            · intro h j _
              exact h j
          rw [inv.hOK]
          by_cases hh : (∀ j : Fin (GB L), coordOK hL0 u g r j = true)
          · have h1 : cc = 1 := by rw [inv.hOKeq, ite_eq_left (key.mpr hh)]
            rw [h1, ite_eq_left hh]
          · have h1 : cc = 0 := by rw [inv.hOKeq, ite_eq_right (fun hc => hh (key.mp hc))]
            rw [h1, ite_eq_right hh]
        · rw [inv.hPtr, hii]
    | succ k ih =>
        intro s ii cc hk inv
        have hi : ii < GB L := by omega
        have hremne : regVal s rRem ≠ 0 := by rw [inv.hRem]; omega
        obtain ⟨t, hbody, inv'⟩ := bndStep s g r hgate hL hu hn hL0 hbase ⟨ii, hi⟩ cc inv
        obtain ⟨t', K', hrest, hK', hOK', hrem', hptr'⟩ := ih t (ii + 1) _ (by omega) inv'
        refine ⟨t', 1 + 47 + K', Runs.more hremne hbody hrest, ?_, hOK', hrem', hptr'⟩
        rw [hK']
        ring
  have hi := inv.hi
  exact aux (GB L - i) st i ok (by omega) inv

/-! ## 10. The output bit is the `(BND)` predicate -/

/-- **The semantic bridge.**  The conjunction of the table coordinates is
`bndConjOK`. -/
theorem bndConjOK_eq_coordOK {n L u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (g : DNARead L)
    (r : Fin n → DNARead L) :
    bndConjOK hn hL0 u g r =
      decide (∀ j : Fin (GB L), coordOK hL0 u g r j = true) := by
  rw [bndConjOK_eq hn hL0 u g r]
  apply decide_eq_decide.mpr
  constructor
  · intro h j
    have e : j = ⟨coordIdx (coordAt L j).1 (coordAt L j).2.1 (coordAt L j).2.2,
        coordIdx_lt _ _ _⟩ := Fin.ext (coordIdx_coordAt L j).symm
    rw [e, coordOK_eq hL0]
    exact h _ _ _
  · intro h s a b
    have h1 := h ⟨coordIdx s a b, coordIdx_lt s a b⟩
    rw [coordOK_eq hL0] at h1
    exact h1

/-- **The `(BND)` stage decision.**  The loop's output bit is one exactly when
`bndConjOK` holds. -/
theorem bndLoop_conj {n L u base : ℕ} (st : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hn : 0 < n) (hL0 : 0 < L) (hbase : base + 2 * GB L < 2 ^ width n L)
    (i ok : ℕ) (inv : BLoopInv st n L u base g r hL0 i ok) :
    ∃ t K, Runs bndLoop st t K ∧ K = 48 * (GB L - i) + 1 ∧
      (regVal t rOK = 1 ↔ bndConjOK hn hL0 u g r = true) ∧
      regVal t rRem = 0 ∧ regVal t rPtr = base + 2 * GB L := by
  obtain ⟨t, K, hrun, hK, hOK, hrem, hptr⟩ := bndLoop_runs st g r hgate hL hu hn hL0 hbase i ok inv
  refine ⟨t, K, hrun, hK, ?_, hrem, hptr⟩
  rw [hOK, bndConjOK_eq_coordOK hn hL0 g r]
  by_cases h : (∀ j : Fin (GB L), coordOK hL0 u g r j = true)
  · rw [ite_eq_left h, decide_eq_true h]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [ite_eq_right h, decide_eq_false h]
    exact ⟨fun h1 => absurd h1 (by decide), fun h1 => absurd h1 (by decide)⟩

end AssemblyP1.Noisy5BLGuardRAM7
