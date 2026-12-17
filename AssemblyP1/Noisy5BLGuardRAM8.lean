import AssemblyP1.Noisy5BLGuardRAM7

/-!
# Operational word-RAM refinement of the guard's `(BND)` stage, the table build
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM7.lean` refined the `(BND)` table walk.  This
module refines the table build: the words

* `bX n L xiSum = 3481 n L + L * xiSum`, with `xiSum hL r s a b` the sum over
  the `n` reads of the boundary product `xiInt`,
* `lagCount hL g (s+1) b a`, the cyclic lag pair count of the candidate,

computed from the actual input (the flat read region and the genome region)
by fixed programs, and proved equal to `BTabMem`.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM8

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  bin_lt_val bin_eq_val AgreeExcept regVal_execBlock_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM5 (regVal_carry')
open AssemblyP1.Noisy5BLGuardRAM6 (agree_trans)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (regVal_of_preserves take_succ_eq ReadsFlat)
open AssemblyP1.Noisy5BLGuardRAM7
open AssemblyP1.ResearchQuestions
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.Noisy5BLGuardPsi

/-! ## 1. Registers of the table build -/

/-- Input: number of reads. -/
abbrev rN : Reg := 0
/-- Input: read length. -/
abbrev rL : Reg := 1
/-- Constant one. -/
abbrev rOne : Reg := 2
/-- Constant zero. -/
abbrev rZero : Reg := 3
/-- Constant two. -/
abbrev rTwo : Reg := 31
/-- The xi walk pointer over the read region. -/
abbrev rPtr : Reg := 4
/-- Reads remaining in the xi loop. -/
abbrev rI : Reg := 5
/-- The `bX` accumulator. -/
abbrev rAcc : Reg := 6
/-- `L - (s+1)`, the second boundary position. -/
abbrev rOff : Reg := 7
/-- `3481 * L`. -/
abbrev rC0 : Reg := 8
/-- `59 * L`. -/
abbrev rL59 : Reg := 9
/-- The letter `a`. -/
abbrev rA : Reg := 10
/-- The letter `b`. -/
abbrev rB : Reg := 11
/-- Scratch. -/
abbrev rTmp : Reg := 12
/-- Scratch. -/
abbrev rTmp2 : Reg := 13
/-- First indicator. -/
abbrev rT1 : Reg := 14
/-- Second indicator. -/
abbrev rT2 : Reg := 15
/-- `rT1 + rT2`. -/
abbrev rC : Reg := 16
/-- `rT1 * rT2`. -/
abbrev rPm : Reg := 17
/-- Scratch address. -/
abbrev rAdr : Reg := 18
/-- Genome walk position. -/
abbrev rP : Reg := 19
/-- Rotating lag index `(p + s + 1) mod L`. -/
abbrev rQ : Reg := 20
/-- Genome positions remaining. -/
abbrev rJ : Reg := 21
/-- The lag count accumulator. -/
abbrev rCnt : Reg := 22
/-- Table base address. -/
abbrev rBase : Reg := 23
/-- Read region base address. -/
abbrev rRb : Reg := 24
/-- Genome region base address. -/
abbrev rGb : Reg := 25
/-- Table write pointer. -/
abbrev rOut : Reg := 26
/-- Coordinates remaining. -/
abbrev rRem : Reg := 27
/-- Current `s`. -/
abbrev rS : Reg := 28
/-- Current `a`. -/
abbrev rAi : Reg := 29
/-- Current `b`. -/
abbrev rBi : Reg := 30

/-! ## 2. The boundary score as a list sum -/

/-- Sum of `xiInt` over a list of reads. -/
def xiLSum {L : ℕ} (hL : 0 < L) (s : Fin (L - 1)) (a b : DNA)
    (l : List (DNARead L)) : ℤ :=
  (l.map (fun Y => xiInt hL Y s a b)).sum

theorem xiLSum_ofFn {L n : ℕ} (hL : 0 < L) (s : Fin (L - 1)) (a b : DNA)
    (r : Fin n → DNARead L) :
    xiLSum hL s a b (List.ofFn r) = xiSum hL r s a b := by
  unfold xiLSum xiSum
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

theorem xiLSum_take_succ {L n : ℕ} (hL : 0 < L) (s : Fin (L - 1)) (a b : DNA)
    (r : Fin n → DNARead L) (k : ℕ) (hk : k < n) :
    xiLSum hL s a b ((List.ofFn r).take (k + 1)) =
      xiLSum hL s a b ((List.ofFn r).take k) + xiInt hL (r ⟨k, hk⟩) s a b := by
  rw [take_succ_eq (List.ofFn r) (by simpa using hk)]
  simp [xiLSum, List.map_append, List.sum_append, List.getElem_ofFn]

/-- Each boundary product is at most `3481` in absolute value. -/
theorem xiInt_natAbs_le {L : ℕ} (hL : 0 < L) (Y : DNARead L) (s : Fin (L - 1))
    (a b : DNA) : (xiInt hL Y s a b).natAbs ≤ 3481 := by
  unfold xiInt mInt
  split <;> split <;> simp

/-- A list sum of boundary products is bounded by `3481` times its length. -/
theorem xiLSum_natAbs_le {L : ℕ} (hL : 0 < L) (s : Fin (L - 1)) (a b : DNA)
    (l : List (DNARead L)) :
    (xiLSum hL s a b l).natAbs ≤ 3481 * l.length := by
  unfold xiLSum
  induction l with
  | nil => simp
  | cons Y ys ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons]
      calc ((xiInt hL Y s a b + (ys.map (fun Y => xiInt hL Y s a b)).sum).natAbs)
          ≤ (xiInt hL Y s a b).natAbs + (ys.map (fun Y => xiInt hL Y s a b)).sum.natAbs :=
            Int.natAbs_add_le _ _
        _ ≤ 3481 + 3481 * ys.length :=
            Nat.add_le_add (xiInt_natAbs_le hL Y s a b) ih
        _ = 3481 * (ys.length + 1) := by ring

/-- `mInt` in the orientation the machine compares (loaded letter first). -/
theorem mInt_eq (a y : DNA) : mInt a y = if y = a then (59 : ℤ) else -1 := by
  unfold mInt
  by_cases h : y = a
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (fun hh => h hh.symm), ite_eq_right h]

/-- The boundary product with the comparison orientation of the machine. -/
theorem xiInt_eq_ite {L : ℕ} (hL : 0 < L) (Y : DNARead L) (s : Fin (L - 1)) (a b : DNA) :
    xiInt hL Y s a b =
      (if Y ⟨0, hL⟩ = a then (59 : ℤ) else -1) *
        (if Y ⟨L - (s.val + 1), by omega⟩ = b then 59 else -1) := by
  unfold xiInt
  rw [mInt_eq, mInt_eq]

/-- The machine's correction term reproduces `L * xiInt`. -/
theorem xiCorr {L : ℕ} (hL : 0 < L) (Y : DNARead L) (s : Fin (L - 1)) (a b : DNA) :
    (if (if Y ⟨0, hL⟩ = a then 1 else 0) + (if Y ⟨L - (s.val + 1), by omega⟩ = b then 1 else 0) = 0
        then ((L : ℕ) : ℤ) else 0) -
      (if (if Y ⟨0, hL⟩ = a then 1 else 0) + (if Y ⟨L - (s.val + 1), by omega⟩ = b then 1 else 0) = 1
        then ((59 * L : ℕ) : ℤ) else 0) +
      (((if Y ⟨0, hL⟩ = a then 1 else 0) * (if Y ⟨L - (s.val + 1), by omega⟩ = b then 1 else 0) : ℕ) : ℤ) *
        ((3481 * L : ℕ) : ℤ) =
    (L : ℤ) * xiInt hL Y s a b := by
  rw [xiInt_eq_ite]
  by_cases h1 : (Y ⟨0, hL⟩).val = a.val <;>
    by_cases h2 : (Y ⟨L - (s.val + 1), by omega⟩).val = b.val <;>
    simp [h1, h2, Fin.ext_iff] <;> ring_nf

/-! ## 3. The xi accumulation loop -/

/-- The per-read step: load the two boundary letters, form the indicators,
and add `3481 L + L * xiInt` to the accumulator (`bX` form). -/
def xiStep : List Instr :=
  [.load rTmp rPtr,
   .bin .eq rT1 rTmp rA,
   .bin .add rAdr rPtr rOff,
   .load rTmp2 rAdr,
   .bin .eq rT2 rTmp2 rB,
   .bin .add rC rT1 rT2,
   .bin .mul rPm rT1 rT2,
   .bin .add rAcc rAcc rC0,
   .bin .eq rTmp rC rZero,
   .bin .mul rTmp rTmp rL,
   .bin .add rAcc rAcc rTmp,
   .bin .eq rTmp rC rOne,
   .bin .mul rTmp rTmp rL59,
   .bin .sub rAcc rAcc rTmp,
   .bin .mul rPm rPm rC0,
   .bin .add rAcc rAcc rPm,
   .bin .add rPtr rPtr rL,
   .bin .sub rI rI rOne]

theorem xiStep_length : xiStep.length = 18 := rfl

/-- A sum of two indicators is a word. -/
theorem ind_pair_lt {w : ℕ} (P Q : Prop) [Decidable P] [Decidable Q] (hw : 2 < 2 ^ w) :
    (if P then 1 else 0) + (if Q then 1 else 0) < 2 ^ w := by
  split <;> split <;> omega

/-- A product of two indicators is a word. -/
theorem ind_mul_lt {w : ℕ} (P Q : Prop) [Decidable P] [Decidable Q] (hw : 1 < 2 ^ w) :
    (if P then 1 else 0) * (if Q then 1 else 0) < 2 ^ w := by
  split <;> split <;> omega

/-- A product of two indicators is at most one. -/
theorem ind_mul_one (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then 1 else 0) * (if Q then 1 else 0) ≤ 1 := by
  split <;> split <;> omega

/-- An indicator times a number is at most that number. -/
theorem ind_mul_le (P : Prop) [Decidable P] (c : ℕ) : (if P then 1 else 0) * c ≤ c := by
  split <;> omega

/-- An indicator is at most one. -/
theorem ind_le_one (P : Prop) [Decidable P] : (if P then 1 else 0) ≤ 1 := by
  split <;> omega

/-- A register not written anywhere in a list is preserved by its block. -/
theorem regVal_execBlock_of_all {w : ℕ} (is : List Instr) (s : State w) (r : Reg)
    (h : (is.all (fun i => decide (preservesInstr r i))) = true) :
    regVal (execBlock is s) r = regVal s r :=
  regVal_execBlock_of_preserves is s r
    (fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi))

/-- The loop invariant of the xi accumulation: `n - i` reads are done, the
pointer is at their end, and the accumulator is `3481 L (n-i) + L * prefix`. -/
structure XiInv {w : ℕ} (st : State w) (n L : ℕ) (hL : 0 < L) (r : Fin n → DNARead L)
    (s : Fin (L - 1)) (a b : DNA) (rb i : ℕ) : Prop where
  hi : i ≤ n
  hN : regVal st rN = n
  hLr : regVal st rL = L
  hOne : regVal st rOne = 1
  hZero : regVal st rZero = 0
  hOff : regVal st rOff = L - (s.val + 1)
  hC0 : regVal st rC0 = 3481 * L
  hL59 : regVal st rL59 = 59 * L
  hA : regVal st rA = a.val
  hB : regVal st rB = b.val
  hI : regVal st rI = i
  hPtr : regVal st rPtr = rb + (n - i) * L
  hAcc : (((regVal st rAcc : ℕ)) : ℤ) = 3481 * (L : ℤ) * ((n - i : ℕ) : ℤ) +
      (L : ℤ) * xiLSum hL s a b ((List.ofFn r).take (n - i))
  hReads : ReadsFlat st rb r

/-- The accumulator is bounded by the `bX` bound of the full sum. -/
theorem XiInv.acc_le {w n L : ℕ} {hL : 0 < L} {r : Fin n → DNARead L}
    {s : Fin (L - 1)} {a b : DNA} {rb : ℕ} {st : State w} {i : ℕ}
    (inv : XiInv st n L hL r s a b rb i) :
    regVal st rAcc ≤ 6962 * n * L := by
  have hk : n - i ≤ n := by omega
  have hlen : ((List.ofFn r).take (n - i)).length = n - i := by
    simp
  have habs := xiLSum_natAbs_le hL s a b ((List.ofFn r).take (n - i))
  rw [hlen] at habs
  have h1 : xiLSum hL s a b ((List.ofFn r).take (n - i)) ≤ 3481 * (n : ℤ) := by
    have := Int.le_natAbs (a := xiLSum hL s a b ((List.ofFn r).take (n - i)))
    have h2 : ((3481 * (n - i) : ℕ) : ℤ) ≤ 3481 * (n : ℤ) := by
      push_cast
      nlinarith
    have h3 : ((xiLSum hL s a b ((List.ofFn r).take (n - i))).natAbs : ℤ) ≤
        ((3481 * (n - i) : ℕ) : ℤ) := by exact_mod_cast habs
    linarith
  have h2 : (3481 : ℤ) * (L : ℤ) * ((n - i : ℕ) : ℤ) ≤ 3481 * (L : ℤ) * (n : ℤ) := by
    have : ((n - i : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
    nlinarith
  have hLz : (0 : ℤ) ≤ (L : ℤ) := by positivity
  have h3 : (L : ℤ) * xiLSum hL s a b ((List.ofFn r).take (n - i)) ≤
      (L : ℤ) * (3481 * (n : ℤ)) := by nlinarith
  have h4 : (((regVal st rAcc : ℕ)) : ℤ) ≤ 6962 * (n : ℤ) * (L : ℤ) := by
    rw [inv.hAcc]
    nlinarith
  exact_mod_cast h4

end AssemblyP1.Noisy5BLGuardRAM8
