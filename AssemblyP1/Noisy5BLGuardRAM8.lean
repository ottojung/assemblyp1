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

/-- `mInt` in word-value form. -/
theorem mInt_eq_val (a y : DNA) : mInt a y = if y.val = a.val then (59 : ℤ) else -1 := by
  rw [mInt_eq]
  by_cases h : y = a
  · rw [ite_eq_left h, ite_eq_left (by rw [h])]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (Fin.ext hh))]

/-- The boundary product with the comparison orientation of the machine. -/
theorem xiInt_eq_ite {L : ℕ} (hL : 0 < L) (Y : DNARead L) (s : Fin (L - 1)) (a b : DNA) :
    xiInt hL Y s a b =
      (if (Y ⟨0, hL⟩).val = a.val then (59 : ℤ) else -1) *
        (if (Y ⟨L - (s.val + 1), by omega⟩).val = b.val then 59 else -1) := by
  unfold xiInt
  rw [mInt_eq_val, mInt_eq_val]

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

/-- The indicator prefix: load the two boundary letters and form the two
indicators, their sum and their product. -/
def xiInd : List Instr :=
  [.load rTmp rPtr,
   .bin .eq rT1 rTmp rA,
   .bin .add rAdr rPtr rOff,
   .load rTmp2 rAdr,
   .bin .eq rT2 rTmp2 rB,
   .bin .add rC rT1 rT2,
   .bin .mul rPm rT1 rT2]

/-- The accumulator block: add `3481 L` and the correction
`(c = 0 ? L : 0) - (c = 1 ? 59L : 0) + pm (3481L)`, where `c` is the indicator
sum and `pm` their product. -/
def xiAcc : List Instr :=
  [.bin .add rAcc rAcc rC0,
   .bin .eq rTmp rC rZero,
   .bin .mul rTmp rTmp rL,
   .bin .add rAcc rAcc rTmp,
   .bin .eq rTmp rC rOne,
   .bin .mul rTmp rTmp rL59,
   .bin .sub rAcc rAcc rTmp,
   .bin .mul rPm rPm rC0,
   .bin .add rAcc rAcc rPm]

/-- The tail: advance the read pointer and decrement the remaining count. -/
def xiTail : List Instr := [.bin .add rPtr rPtr rL, .bin .sub rI rI rOne]

/-- The per-read body as a code tree. -/
def xiCoord : Code := .seq (block xiInd) (.seq (block xiAcc) (block xiTail))

/-- The loop over the reads. -/
def xiLoop : Code := .loop rI xiCoord

/-- The loop invariant of the xi accumulation: `i` reads remain, the pointer
is past the `n-i` processed reads, and the accumulator is
`3481 L (n-i) + L *` (the boundary sum over the processed prefix). -/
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

/-- Register carry between two prefixes of a straight-line block. -/
theorem carry {w : ℕ} {is : List Instr} {s : State w} {r : Reg} {j k x : ℕ}
    (h : regVal (execBlock (is.take j) s) r = x) (hjk : j ≤ k)
    (hpres : ((is.take k).drop j).all (fun i => decide (preservesInstr r i)) = true) :
    regVal (execBlock (is.take k) s) r = x := by
  rw [← AssemblyP1.Noisy5BLGuardRAM2.execBlock_take_drop (is.take k) j s, List.take_take,
    min_eq_left hjk,
    regVal_execBlock_of_preserves _ _ _ (AssemblyP1.Noisy5BLGuardRAM2.preserves_of_all hpres), h]

/-- A sum of two indicators is a word. -/
theorem ind_pair_lt {w : ℕ} (P Q : Prop) [Decidable P] [Decidable Q] (hw : 2 < 2 ^ w) :
    (if P then 1 else 0) + (if Q then 1 else 0) < 2 ^ w := by
  split <;> split <;> omega

/-- A sum of two indicators is at most two. -/
theorem ind_pair_le (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then 1 else 0) + (if Q then 1 else 0) ≤ 2 := by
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

/-- A block preserves every register outside its written list. -/
theorem agreeExcept_block {w : ℕ} {is : List Instr} {s : State w} {l : List Reg}
    (h : ∀ i ∈ is, ∀ r, r ∉ l → preservesInstr r i) : AgreeExcept s (execBlock is s) l := by
  intro r hr
  exact regVal_execBlock_of_preserves is s r (fun i hi => h i hi r hr)

set_option maxHeartbeats 400000 in
/-- **The indicator prefix.**  From the read region and the two boundary
positions, the seven-instruction block leaves the two indicators, their sum
and their product. -/
theorem xiInd_runs {w L n : ℕ} (st : State w) (r : Fin n → DNARead L) (rb k : ℕ) (hk : k < n)
    (haddr : rb + n * L + L < 2 ^ w) (hw4 : 4 ≤ 2 ^ w)
    (a b : DNA) (hL : 0 < L) (p1 : Fin L) (hPtr : regVal st rPtr = rb + k * L)
    (hA : regVal st rA = a.val) (hB : regVal st rB = b.val)
    (hOff : regVal st rOff = p1.val) (hReads : ReadsFlat st rb r) :
    Runs (block xiInd) st (execBlock xiInd st) 15 ∧
      regVal (execBlock xiInd st) rT1 = (if (r ⟨k, hk⟩ ⟨0, hL⟩).val = a.val then 1 else 0) ∧
      regVal (execBlock xiInd st) rT2 = (if (r ⟨k, hk⟩ p1).val = b.val then 1 else 0) ∧
      regVal (execBlock xiInd st) rC = (if (r ⟨k, hk⟩ ⟨0, hL⟩).val = a.val then 1 else 0) +
        (if (r ⟨k, hk⟩ p1).val = b.val then 1 else 0) ∧
      regVal (execBlock xiInd st) rPm = (if (r ⟨k, hk⟩ ⟨0, hL⟩).val = a.val then 1 else 0) *
        (if (r ⟨k, hk⟩ p1).val = b.val then 1 else 0) := by
  have hletter0 : (r ⟨k, hk⟩ ⟨0, hL⟩).val < 2 ^ w := by
    have := (r ⟨k, hk⟩ ⟨0, hL⟩).isLt; omega
  have hletter1 : (r ⟨k, hk⟩ p1).val < 2 ^ w := by have := (r ⟨k, hk⟩ p1).isLt; omega
  have hm0 : st.mem (encode w (rb + k * L)) = encode w (r ⟨k, hk⟩ ⟨0, hL⟩).val := by
    simpa using hReads ⟨k, hk⟩ ⟨0, hL⟩
  have hm1 : st.mem (encode w (rb + k * L + p1.val)) = encode w (r ⟨k, hk⟩ p1).val :=
    hReads ⟨k, hk⟩ p1
  let a0 := st
  let a1 := (Instr.load rTmp rPtr).exec a0
  let a2 := (Instr.bin .eq rT1 rTmp rA).exec a1
  let a3 := (Instr.bin .add rAdr rPtr rOff).exec a2
  let a4 := (Instr.load rTmp2 rAdr).exec a3
  let a5 := (Instr.bin .eq rT2 rTmp2 rB).exec a4
  let a6 := (Instr.bin .add rC rT1 rT2).exec a5
  let a7 := (Instr.bin .mul rPm rT1 rT2).exec a6
  have hrun : Runs (block xiInd) st a7 15 := by
    have h := block_runs xiInd st
    have he : execBlock xiInd st = a7 := rfl
    rw [he] at h
    rwa [show xiInd.length = 7 from rfl] at h
  have p0Ptr : regVal a0 rPtr = rb + k * L := hPtr
  have p0A : regVal a0 rA = a.val := hA
  have p0B : regVal a0 rB = b.val := hB
  have p0Off : regVal a0 rOff = p1.val := hOff
  have p1Tmp : regVal a1 rTmp = (r ⟨k, hk⟩ ⟨0, hL⟩).val :=
    load_val a0 rTmp rPtr _ _ p0Ptr hm0 hletter0
  have p1A : regVal a1 rA = a.val := carry (is := xiInd) (j := 0) (k := 1) p0A (by omega) (by decide)
  have p2T1 : regVal a2 rT1 =
      (if (r ⟨k, hk⟩ ⟨0, hL⟩).val = a.val then 1 else 0) :=
    bin_eq_val a1 rT1 rTmp rA _ _ p1Tmp p1A (by omega)
  have p2Ptr : regVal a2 rPtr = rb + k * L :=
    carry (is := xiInd) (j := 0) (k := 2) p0Ptr (by omega) (by decide)
  have p2Off : regVal a2 rOff = p1.val := carry (is := xiInd) (j := 0) (k := 2) p0Off (by omega) (by decide)
  have hfit : rb + k * L + p1.val < 2 ^ w := by
    have h1 := Nat.mul_le_mul_right L (Nat.le_of_lt hk)
    have h2 := p1.isLt
    omega
  have p3Adr : regVal a3 rAdr = rb + k * L + p1.val :=
    bin_add_val a2 rAdr rPtr rOff _ _ p2Ptr p2Off hfit
  have p4Tmp2 : regVal a4 rTmp2 = (r ⟨k, hk⟩ p1).val :=
    load_val a3 rTmp2 rAdr _ _ p3Adr hm1 hletter1
  have p4B : regVal a4 rB = b.val := carry (is := xiInd) (j := 0) (k := 4) hB (by omega) (by decide)
  have p5T2 : regVal a5 rT2 =
      (if (r ⟨k, hk⟩ p1).val = b.val then 1 else 0) :=
    bin_eq_val a4 rT2 rTmp2 rB _ _ p4Tmp2 p4B (by omega)
  have p5T1 : regVal a5 rT1 =
      (if (r ⟨k, hk⟩ ⟨0, hL⟩).val = a.val then 1 else 0) :=
    carry (is := xiInd) (j := 2) (k := 5) p2T1 (by omega) (by decide)
  have p6C : regVal a6 rC = (if (r ⟨k, hk⟩ ⟨0, hL⟩).val = a.val then 1 else 0) +
      (if (r ⟨k, hk⟩ p1).val = b.val then 1 else 0) :=
    bin_add_val a5 rC rT1 rT2 _ _ p5T1 p5T2 (ind_pair_lt _ _ (by omega))
  have p6T1 : regVal a6 rT1 = (if (r ⟨k, hk⟩ ⟨0, hL⟩).val = a.val then 1 else 0) :=
    carry (is := xiInd) (j := 2) (k := 6) p2T1 (by omega) (by decide)
  have p6T2 : regVal a6 rT2 = (if (r ⟨k, hk⟩ p1).val = b.val then 1 else 0) :=
    carry (is := xiInd) (j := 5) (k := 6) p5T2 (by omega) (by decide)
  have p7Pm : regVal a7 rPm = (if (r ⟨k, hk⟩ ⟨0, hL⟩).val = a.val then 1 else 0) *
      (if (r ⟨k, hk⟩ p1).val = b.val then 1 else 0) :=
    bin_mul_val a6 rPm rT1 rT2 _ _ p6T1 p6T2 (ind_mul_lt _ _ (by omega))
  exact ⟨hrun, p2T1, p5T2, p6C, p7Pm⟩

set_option maxHeartbeats 400000 in
/-- **The accumulator block.**  From the indicator sum `c <= 2` and product
`pm <= 1`, the nine-instruction block adds `3481 L` and the correction
`(c = 0 ? L : 0) - (c = 1 ? 59L : 0) + pm (3481L)` to the accumulator. -/
theorem xiAcc_runs {w : ℕ} (st : State w) (L c pm acc : ℕ)
    (hL : regVal st rL = L) (hL59 : regVal st rL59 = 59 * L)
    (hC0 : regVal st rC0 = 3481 * L) (hZero : regVal st rZero = 0)
    (hOne : regVal st rOne = 1) (hC : regVal st rC = c) (hPm : regVal st rPm = pm)
    (hAcc : regVal st rAcc = acc) (_hc : c ≤ 2) (hpm : pm ≤ 1)
    (_hL59w : 59 * L < 2 ^ w) (hC0w : 3481 * L < 2 ^ w) (hw1 : 1 < 2 ^ w)
    (hbig : acc + 3481 * L + L + 3481 * L < 2 ^ w) :
    Runs (block xiAcc) st (execBlock xiAcc st) 19 ∧
      regVal (execBlock xiAcc st) rAcc =
        acc + 3481 * L + (if c = 0 then 1 else 0) * L -
          (if c = 1 then 1 else 0) * (59 * L) + pm * (3481 * L) := by
  let b0 := st
  let b1 := (Instr.bin .add rAcc rAcc rC0).exec b0
  let b2 := (Instr.bin .eq rTmp rC rZero).exec b1
  let b3 := (Instr.bin .mul rTmp rTmp rL).exec b2
  let b4 := (Instr.bin .add rAcc rAcc rTmp).exec b3
  let b5 := (Instr.bin .eq rTmp rC rOne).exec b4
  let b6 := (Instr.bin .mul rTmp rTmp rL59).exec b5
  let b7 := (Instr.bin .sub rAcc rAcc rTmp).exec b6
  let b8 := (Instr.bin .mul rPm rPm rC0).exec b7
  let b9 := (Instr.bin .add rAcc rAcc rPm).exec b8
  have hrun : Runs (block xiAcc) st b9 19 := by
    have h := block_runs xiAcc st
    have he : execBlock xiAcc st = b9 := rfl
    rw [he] at h
    rwa [show xiAcc.length = 9 from rfl] at h
  have hAcc1 : regVal b1 rAcc = acc + 3481 * L :=
    bin_add_val b0 rAcc rAcc rC0 _ _ hAcc hC0 (by omega)
  have hC1 : regVal b1 rC = c := carry (is := xiAcc) (j := 0) (k := 1) hC (by omega) (by decide)
  have hZ1 : regVal b1 rZero = 0 := carry (is := xiAcc) (j := 0) (k := 1) hZero (by omega) (by decide)
  have hT2 : regVal b2 rTmp = (if c = 0 then 1 else 0) :=
    bin_eq_val b1 rTmp rC rZero _ _ hC1 hZ1 (by omega)
  have hT3 : regVal b3 rTmp = (if c = 0 then 1 else 0) * L :=
    bin_mul_val b2 rTmp rTmp rL _ _ hT2 hL (by
      have := ind_mul_le (c = 0) L; omega)
  have hAcc3 : regVal b3 rAcc = acc + 3481 * L :=
    carry (is := xiAcc) (j := 1) (k := 3) hAcc1 (by omega) (by decide)
  have hAcc4 : regVal b4 rAcc = acc + 3481 * L + (if c = 0 then 1 else 0) * L :=
    bin_add_val b3 rAcc rAcc rTmp _ _ hAcc3 hT3 (by
      have := ind_mul_le (c = 0) L; omega)
  have hC4 : regVal b4 rC = c := carry (is := xiAcc) (j := 1) (k := 4) hC1 (by omega) (by decide)
  have hO4 : regVal b4 rOne = 1 := carry (is := xiAcc) (j := 0) (k := 4) hOne (by omega) (by decide)
  have hT5 : regVal b5 rTmp = (if c = 1 then 1 else 0) :=
    bin_eq_val b4 rTmp rC rOne _ _ hC4 hO4 (by omega)
  have hT6 : regVal b6 rTmp = (if c = 1 then 1 else 0) * (59 * L) :=
    bin_mul_val b5 rTmp rTmp rL59 _ _ hT5 hL59 (by
      have := ind_mul_le (c = 1) (59 * L); omega)
  have hAcc6 : regVal b6 rAcc = acc + 3481 * L + (if c = 0 then 1 else 0) * L :=
    carry (is := xiAcc) (j := 4) (k := 6) hAcc4 (by omega) (by decide)
  have hAcc7 : regVal b7 rAcc = acc + 3481 * L + (if c = 0 then 1 else 0) * L -
      (if c = 1 then 1 else 0) * (59 * L) :=
    bin_sub_val b6 rAcc rAcc rTmp _ _ hAcc6 hT6
  have hPm7 : regVal b7 rPm = pm := carry (is := xiAcc) (j := 0) (k := 7) hPm (by omega) (by decide)
  have hC08 : regVal b8 rC0 = 3481 * L := carry (is := xiAcc) (j := 0) (k := 8) hC0 (by omega) (by decide)
  have hPm8 : regVal b8 rPm = pm * (3481 * L) :=
    bin_mul_val b7 rPm rPm rC0 _ _ hPm7 hC08 (by nlinarith)
  have hAcc8 : regVal b8 rAcc = acc + 3481 * L + (if c = 0 then 1 else 0) * L -
      (if c = 1 then 1 else 0) * (59 * L) :=
    carry (is := xiAcc) (j := 7) (k := 8) hAcc7 (by omega) (by decide)
  have hAcc9 : regVal b9 rAcc = regVal b8 rAcc + regVal b8 rPm :=
    bin_add_val b8 rAcc rAcc rPm _ _ rfl rfl (by
      have h1 : (if c = 0 then 1 else 0) * L ≤ L := ind_mul_le _ _
      have h2 : (if c = 1 then 1 else 0) * (59 * L) ≤ 59 * L := ind_mul_le _ _
      have h3 : pm * (3481 * L) ≤ 3481 * L := by
        have := Nat.mul_le_mul_right (3481 * L) hpm
        simpa using this
      omega)
  refine ⟨hrun, ?_⟩
  change regVal b9 rAcc = _
  rw [hAcc9, hAcc8, hPm8]

/-- **The tail.**  Advance the read pointer and decrement the remaining
count in five steps. -/
theorem xiTail_runs {w : ℕ} (st : State w) (L i : ℕ)
    (hL : regVal st rL = L) (hI : regVal st rI = i) (hOne : regVal st rOne = 1)
    (hfit : regVal st rPtr + L < 2 ^ w) :
    Runs (block xiTail) st (execBlock xiTail st) 5 ∧
      regVal (execBlock xiTail st) rPtr = regVal st rPtr + L ∧
      regVal (execBlock xiTail st) rI = i - 1 := by
  let t0 := st
  let t1 := (Instr.bin .add rPtr rPtr rL).exec t0
  let t2 := (Instr.bin .sub rI rI rOne).exec t1
  have hrun : Runs (block xiTail) st t2 5 := by
    have h := block_runs xiTail st
    have he : execBlock xiTail st = t2 := rfl
    rw [he] at h
    rwa [show xiTail.length = 2 from rfl] at h
  have hOne1 : regVal t1 rOne = 1 := by
    simp (config := { decide := true }) [t1, t0, Instr.exec, at_put_other]
    exact hOne
  have hPtr1 : regVal t1 rPtr = regVal st rPtr + L :=
    bin_add_val t0 rPtr rPtr rL _ _ rfl hL hfit
  have hI1 : regVal t1 rI = i := by
    simp (config := { decide := true }) [t1, t0, Instr.exec, at_put_other]
    exact hI
  have hI2 : regVal t2 rI = i - 1 := bin_sub_val t1 rI rI rOne i 1 hI1 hOne1
  have hPtr2 : regVal t2 rPtr = regVal st rPtr + L := by
    simp (config := { decide := true }) [t2, Instr.exec, at_put_other]
    exact hPtr1
  exact ⟨hrun, hPtr2, hI2⟩

/-- The indicator prefix only writes its seven work registers. -/
theorem xiInd_agree {w : ℕ} (st : State w) :
    AgreeExcept st (execBlock xiInd st) [rTmp, rT1, rAdr, rTmp2, rT2, rC, rPm] :=
  agreeExcept_block (by
    intro ii hii rr hrr
    simp only [xiInd, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro h; subst h; exact absurd (by decide) hrr))

/-- The accumulator block only writes three registers. -/
theorem xiAcc_agree {w : ℕ} (st : State w) :
    AgreeExcept st (execBlock xiAcc st) [rAcc, rTmp, rPm] :=
  agreeExcept_block (by
    intro ii hii rr hrr
    simp only [xiAcc, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro h; subst h; exact absurd (by decide) hrr))

/-- The tail only writes two registers. -/
theorem xiTail_agree {w : ℕ} (st : State w) :
    AgreeExcept st (execBlock xiTail st) [rPtr, rI] :=
  agreeExcept_block (by
    intro ii hii rr hrr
    simp only [xiTail, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl <;>
      (intro h; subst h; exact absurd (by decide) hrr))

/-- An indicator cast and multiplied: `(p ? 1 : 0) * x = p ? x : 0`. -/
theorem ind_cast_mul (p : Prop) [Decidable p] (x : ℕ) :
    (((if p then 1 else 0) * x : ℕ) : ℤ) = if p then (x : ℤ) else 0 := by
  split <;> push_cast <;> ring

/-- The correction identity: with indicator sum `c = i0 + i1` and product
`pm = i0 i1`, the three correction terms are `L` times the boundary product. -/
theorem corr_L (L : ℕ) (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if (if P then 1 else 0) + (if Q then 1 else 0) = 0 then 1 else 0 : ℕ) : ℤ) * (L : ℤ) -
      ((if (if P then 1 else 0) + (if Q then 1 else 0) = 1 then 1 else 0 : ℕ) : ℤ) *
        ((59 * L : ℕ) : ℤ) +
      (((if P then 1 else 0 : ℕ)) : ℤ) * (((if Q then 1 else 0 : ℕ)) : ℤ) * ((3481 * L : ℕ) : ℤ) =
    (L : ℤ) * ((if P then (59 : ℤ) else -1) * (if Q then 59 else -1)) := by
  by_cases h : P <;> by_cases h' : Q <;> simp [h, h'] <;> ring

set_option maxHeartbeats 1600000 in
/-- **One xi step.**  From the invariant at `i > 0` the body runs in `41`
steps and re-establishes it at `i - 1`. -/
theorem xiBody_runs {w : ℕ} (st : State w) (n L : ℕ) (hL : 0 < L) (r : Fin n → DNARead L)
    (s : Fin (L - 1)) (a b : DNA) (rb i : ℕ)
    (hI0 : 0 < i) (haddr : rb + n * L + L < 2 ^ w) (hw4 : 4 ≤ 2 ^ w)
    (_hLw : L < 2 ^ w) (hL59 : 59 * L < 2 ^ w) (hC0w : 3481 * L < 2 ^ w)
    (hbig : 14000 * n * L < 2 ^ w)
    (inv : XiInv st n L hL r s a b rb i) :
    ∃ t, Runs xiCoord st t 41 ∧ XiInv t n L hL r s a b rb (i - 1) := by
  have haccb := XiInv.acc_le inv
  obtain ⟨hi, hN, hLr, hOne, hZero, hOff, hC0, hL59v, hA, hB, hI, hPtr, hAcc, hReads⟩ := inv
  have hklt : n - i < n := by omega
  have hoffLt : L - (s.val + 1) < L := by have := s.isLt; omega
  have hw1 : 1 < 2 ^ w := by omega
  have hAgr1 : AgreeExcept st (execBlock xiInd st) [rTmp, rT1, rAdr, rTmp2, rT2, rC, rPm] :=
    xiInd_agree st
  have hAgr2 : AgreeExcept (execBlock xiInd st) (execBlock xiAcc (execBlock xiInd st))
      [rAcc, rTmp, rPm] := xiAcc_agree _
  have hAgr3 : AgreeExcept (execBlock xiAcc (execBlock xiInd st))
      (execBlock xiTail (execBlock xiAcc (execBlock xiInd st))) [rPtr, rI] := xiTail_agree _
  -- the indicator prefix
  obtain ⟨hR1, hT1, hT2, hC1, hPm1⟩ := xiInd_runs st r rb (n - i) hklt haddr hw4 a b hL
    ⟨L - (s.val + 1), hoffLt⟩ hPtr hA hB hOff hReads
  -- the accumulator block
  have hAcc1 : regVal (execBlock xiInd st) rAcc = regVal st rAcc := hAgr1 rAcc (by decide)
  have hbig1 : regVal st rAcc + 3481 * L + L + 3481 * L < 2 ^ w := by
    have : 6962 * n * L + 3481 * L + L + 3481 * L ≤ 14000 * n * L := by
      have hn1 : 1 ≤ n := by omega
      nlinarith
    omega
  obtain ⟨hR2, hAcc2⟩ := xiAcc_runs (execBlock xiInd st) L
    (regVal (execBlock xiInd st) rC) (regVal (execBlock xiInd st) rPm) (regVal st rAcc)
    (hAgr1 rL (by decide) |>.trans hLr)
    (hAgr1 rL59 (by decide) |>.trans hL59v)
    (hAgr1 rC0 (by decide) |>.trans hC0)
    (hAgr1 rZero (by decide) |>.trans hZero)
    (hAgr1 rOne (by decide) |>.trans hOne)
    rfl rfl hAcc1
    (by rw [hC1]; exact ind_pair_le _ _)
    (by rw [hPm1]; exact ind_mul_one _ _)
    hL59 hC0w hw1 hbig1
  -- the tail
  have hPtr2 : regVal (execBlock xiAcc (execBlock xiInd st)) rPtr = rb + (n - i) * L := by
    rw [hAgr2 rPtr (by decide), hAgr1 rPtr (by decide)]
    exact hPtr
  have hI2 : regVal (execBlock xiAcc (execBlock xiInd st)) rI = i := by
    rw [hAgr2 rI (by decide), hAgr1 rI (by decide)]
    exact hI
  have hOne2 : regVal (execBlock xiAcc (execBlock xiInd st)) rOne = 1 := by
    rw [hAgr2 rOne (by decide), hAgr1 rOne (by decide)]
    exact hOne
  have hL2 : regVal (execBlock xiAcc (execBlock xiInd st)) rL = L := by
    rw [hAgr2 rL (by decide), hAgr1 rL (by decide)]
    exact hLr
  obtain ⟨hR3, hPtr3, hI3⟩ := xiTail_runs (execBlock xiAcc (execBlock xiInd st)) L i hL2 hI2 hOne2
    (by rw [hPtr2]; have := Nat.mul_le_mul_right L (by omega : n - i ≤ n); omega)
  -- the composed run
  have hRun : Runs xiCoord st (execBlock xiTail (execBlock xiAcc (execBlock xiInd st))) 41 :=
    Runs.seq hR1 (Runs.seq hR2 hR3)
  have hAgr := agree_trans hAgr1 (agree_trans hAgr2 hAgr3)
  -- the final accumulator arithmetic
  have hAccF : regVal (execBlock xiTail (execBlock xiAcc (execBlock xiInd st))) rAcc =
      regVal (execBlock xiAcc (execBlock xiInd st)) rAcc := hAgr3 rAcc (by decide)
  have hAcc2' : regVal (execBlock xiAcc (execBlock xiInd st)) rAcc =
      regVal st rAcc + 3481 * L +
        (if (if (r ⟨n - i, hklt⟩ ⟨0, hL⟩).val = a.val then 1 else 0) +
          (if (r ⟨n - i, hklt⟩ ⟨L - (s.val + 1), hoffLt⟩).val = b.val then 1 else 0) = 0
          then 1 else 0) * L -
        (if (if (r ⟨n - i, hklt⟩ ⟨0, hL⟩).val = a.val then 1 else 0) +
          (if (r ⟨n - i, hklt⟩ ⟨L - (s.val + 1), hoffLt⟩).val = b.val then 1 else 0) = 1
          then 1 else 0) * (59 * L) +
        ((if (r ⟨n - i, hklt⟩ ⟨0, hL⟩).val = a.val then 1 else 0) *
          (if (r ⟨n - i, hklt⟩ ⟨L - (s.val + 1), hoffLt⟩).val = b.val then 1 else 0)) *
          (3481 * L) := by
    rw [hAcc2, hC1, hPm1]
  have hno : (if (if (r ⟨n - i, hklt⟩ ⟨0, hL⟩).val = a.val then 1 else 0) +
      (if (r ⟨n - i, hklt⟩ ⟨L - (s.val + 1), hoffLt⟩).val = b.val then 1 else 0) = 1
      then 1 else 0) * (59 * L) ≤ regVal st rAcc + 3481 * L +
      (if (if (r ⟨n - i, hklt⟩ ⟨0, hL⟩).val = a.val then 1 else 0) +
        (if (r ⟨n - i, hklt⟩ ⟨L - (s.val + 1), hoffLt⟩).val = b.val then 1 else 0) = 0
        then 1 else 0) * L := by
    have h1 : (if (if (r ⟨n - i, hklt⟩ ⟨0, hL⟩).val = a.val then 1 else 0) +
        (if (r ⟨n - i, hklt⟩ ⟨L - (s.val + 1), hoffLt⟩).val = b.val then 1 else 0) = 1
        then 1 else 0) * (59 * L) ≤ 59 * L := ind_mul_le _ _
    have hL1 : 1 ≤ L := hL
    omega
  have hAccZ : (((regVal (execBlock xiTail (execBlock xiAcc (execBlock xiInd st))) rAcc : ℕ)) : ℤ) =
      (regVal st rAcc : ℤ) + 3481 * L +
        (if (if (r ⟨n - i, hklt⟩ ⟨0, hL⟩).val = a.val then 1 else 0) +
          (if (r ⟨n - i, hklt⟩ ⟨L - (s.val + 1), hoffLt⟩).val = b.val then 1 else 0) = 0
          then 1 else 0) * L -
        (if (if (r ⟨n - i, hklt⟩ ⟨0, hL⟩).val = a.val then 1 else 0) +
          (if (r ⟨n - i, hklt⟩ ⟨L - (s.val + 1), hoffLt⟩).val = b.val then 1 else 0) = 1
          then 1 else 0) * (59 * L) +
        ((if (r ⟨n - i, hklt⟩ ⟨0, hL⟩).val = a.val then 1 else 0) *
          (if (r ⟨n - i, hklt⟩ ⟨L - (s.val + 1), hoffLt⟩).val = b.val then 1 else 0)) *
          (3481 * L) := by
    rw [hAccF, hAcc2', Nat.cast_add, Nat.cast_sub hno]
    push_cast
    ring
  refine ⟨_, hRun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hI3, ?_, ?_, ?_⟩
  · omega
  · exact (hAgr rN (by decide)).trans hN
  · exact (hAgr rL (by decide)).trans hLr
  · exact (hAgr rOne (by decide)).trans hOne
  · exact (hAgr rZero (by decide)).trans hZero
  · exact (hAgr rOff (by decide)).trans hOff
  · exact (hAgr rC0 (by decide)).trans hC0
  · exact (hAgr rL59 (by decide)).trans hL59v
  · exact (hAgr rA (by decide)).trans hA
  · exact (hAgr rB (by decide)).trans hB
  · rw [hPtr3, hPtr2]
    have hk1 : n - (i - 1) = n - i + 1 := by omega
    rw [hk1]
    have e : (n - i + 1) * L = (n - i) * L + L := by ring
    rw [e]
    ring
  · have hno : (if (if (r ⟨n - i, hklt⟩ ⟨0, hL⟩).val = a.val then 1 else 0) +
        (if (r ⟨n - i, hklt⟩ ⟨L - (s.val + 1), hoffLt⟩).val = b.val then 1 else 0) = 1
        then 1 else 0) * (59 * L) ≤ regVal st rAcc + 3481 * L +
        (if (if (r ⟨n - i, hklt⟩ ⟨0, hL⟩).val = a.val then 1 else 0) +
          (if (r ⟨n - i, hklt⟩ ⟨L - (s.val + 1), hoffLt⟩).val = b.val then 1 else 0) = 0
          then 1 else 0) * L := by
      have h1 : (if (if (r ⟨n - i, hklt⟩ ⟨0, hL⟩).val = a.val then 1 else 0) +
          (if (r ⟨n - i, hklt⟩ ⟨L - (s.val + 1), hoffLt⟩).val = b.val then 1 else 0) = 1
          then 1 else 0) * (59 * L) ≤ 59 * L := ind_mul_le _ _
      have hL1 : 1 ≤ L := hL
      omega
    -- the cast form of the accumulator
    have hAccZ : ((regVal (execBlock xiTail (execBlock xiAcc (execBlock xiInd st))) rAcc : ℕ) : ℤ) =
        (regVal st rAcc : ℤ) + 3481 * (L : ℤ) + (L : ℤ) * xiInt hL (r ⟨n - i, hklt⟩) s a b := by
      have hP := hAccF
      rw [hP, hAcc2']
      rw [Nat.cast_add, Nat.cast_sub hno, Nat.cast_add]
      push_cast
      have hcorr := corr_L L (P := (r ⟨n - i, hklt⟩ ⟨0, hL⟩).val = a.val)
        (Q := (r ⟨n - i, hklt⟩ ⟨L - (s.val + 1), hoffLt⟩).val = b.val)
      rw [xiInt_eq_ite]
      split <;> split <;> simp_all <;> ring
    rw [hAccZ]
    have hk1 : n - (i - 1) = n - i + 1 := by omega
    rw [hk1]
    push_cast
    rw [xiLSum_take_succ hL s a b r (n - i) hklt]
    rw [hAcc]
    ring
  · intro ii jj
    have hm : (execBlock xiTail (execBlock xiAcc (execBlock xiInd st))).mem = st.mem := by
      have h1 := AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hR1
        (AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide))
      have h2 := AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hR2
        (AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide))
      have h3 := AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hR3
        (AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide))
      rw [h3, h2, h1]
    rw [hm]
    exact hReads ii jj

/-- At `i = 0` the accumulator is the table word `bX`. -/
theorem XiInv.acc_eq_bX {w n L : ℕ} {hL : 0 < L} {r : Fin n → DNARead L}
    {s : Fin (L - 1)} {a b : DNA} {rb : ℕ} {st : State w}
    (inv : XiInv st n L hL r s a b rb 0) :
    regVal st rAcc = bX n L (xiSum hL r s a b) := by
  have htake : (List.ofFn r).take (n - 0) = List.ofFn r := by simp
  have hAcc0 := inv.hAcc
  rw [htake, xiLSum_ofFn, Nat.sub_zero] at hAcc0
  have hval : ((bOff n L : ℤ) + (L : ℤ) * xiSum hL r s a b) = (regVal st rAcc : ℤ) := by
    rw [hAcc0]
    unfold bOff
    push_cast
    ring
  unfold bX
  rw [hval]
  exact Int.toNat_natCast _

/-- **The xi loop.**  From the invariant with `i` reads remaining the loop
runs in `42 i + 1` steps and leaves the table word `bX` in `rAcc`. -/
theorem xiLoop_runs {w : ℕ} (st : State w) (n L : ℕ) (hL : 0 < L) (r : Fin n → DNARead L)
    (s : Fin (L - 1)) (a b : DNA) (rb : ℕ)
    (haddr : rb + n * L + L < 2 ^ w) (hw4 : 4 ≤ 2 ^ w) (hLw : L < 2 ^ w)
    (hL59 : 59 * L < 2 ^ w) (hC0w : 3481 * L < 2 ^ w) (hbig : 14000 * n * L < 2 ^ w)
    (i : ℕ) (inv : XiInv st n L hL r s a b rb i) :
    ∃ t K, Runs xiLoop st t K ∧ K = 42 * i + 1 ∧
      regVal t rAcc = bX n L (xiSum hL r s a b) := by
  have aux : ∀ i' : ℕ, ∀ (s' : State w), XiInv s' n L hL r s a b rb i' →
      ∃ t K, Runs xiLoop s' t K ∧ K = 42 * i' + 1 ∧
        regVal t rAcc = bX n L (xiSum hL r s a b) := by
    intro i'
    induction i' with
    | zero =>
        intro s' inv
        have hrem : regVal s' rI = 0 := inv.hI
        exact ⟨s', 1, Runs.done hrem, by omega, XiInv.acc_eq_bX inv⟩
    | succ k ih =>
        intro s' inv
        have hk : regVal s' rI ≠ 0 := by rw [inv.hI]; omega
        obtain ⟨t, hbody, inv'⟩ :=
          xiBody_runs s' n L hL r s a b rb (k + 1) (by omega) haddr hw4 hLw hL59 hC0w hbig inv
        obtain ⟨t', K', hrest, hK', hacc⟩ := ih t inv'
        exact ⟨t', 1 + 41 + K', Runs.more hk hbody hrest, by omega, hacc⟩
  exact aux i st inv

end AssemblyP1.Noisy5BLGuardRAM8
