import AssemblyP1.Noisy5BLGuardRAM12

/-!
# Operational word-RAM refinement of the `(S)` linear test `smallLinOK`, part
2: the per-read window products and the accumulation of `fhatInt`
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM12.lean` refined the comparison, the constant
`B_w` and the threshold words of the linear test

`|fhat_w - F_w| <= tau_w` for every support word `w in supp_{L-1}(g)`.

This module refines the statistic itself: the per-read products of `mInt`
over the two linear `(L-1)`-windows, split into their positive and negative
parts and accumulated over all reads into `fhatInt`.

The integer window score is `zInt w Y hL x = prod_j mInt (w j) (Y (x+j))`;
writing `m` for the number of matching coordinates it equals
`59^m * (-1)^((L-1)-m)`.  The machine keeps the match count `m` and the
power `f = 59^m` in registers, splits `f` into a positive and a negative
accumulator by the parity of `L-1-m`, and sums over the reads.  At the end
`(regVal rAccP : Z) - regVal rAccN = fhatInt w r hL`.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM13

open AssemblyP1.Noisy5BLGuardQ7 (Kmer linPos)
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.ResearchQuestions

/-! ## 1. The comparison pairs of a window -/

/-- The comparison pairs `(Y (x + j), w j)` of the `x`-th linear
`(L-1)`-window of a read (read letter first, as the machine compares them). -/
def winPairs {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2) :
    List (DNA × DNA) :=
  List.ofFn (fun j : Fin (L - 1) => (Y (linPos hL x j), w j))

theorem winPairs_length {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2) :
    (winPairs w Y hL x).length = L - 1 := by
  simp [winPairs]

/-- The `k`-th pair of the window. -/
theorem winPairs_getElem {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2)
    (k : ℕ) (hk : k < L - 1) :
    (winPairs w Y hL x)[k]'(by rw [winPairs_length]; exact hk) =
      (Y (linPos hL x ⟨k, hk⟩), w ⟨k, hk⟩) := by
  unfold winPairs
  rw [List.getElem_ofFn]

/-- One more comparison processed: the window pair list grows at the end. -/
theorem winPairs_take_succ {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2)
    (k : ℕ) (hk : k < L - 1) :
    (winPairs w Y hL x).take (k + 1) =
      (winPairs w Y hL x).take k ++ [(Y (linPos hL x ⟨k, hk⟩), w ⟨k, hk⟩)] := by
  rw [AssemblyP1.Noisy5BLGuardRAM.take_succ_eq _ (by rw [winPairs_length]; exact hk),
    winPairs_getElem]

/-- The number of matching pairs (letter values compared). -/
def pairsMatch : List (DNA × DNA) → ℕ
  | [] => 0
  | q :: qs => (if q.1.val = q.2.val then 1 else 0) + pairsMatch qs

/-- The product of `59` over matching pairs and `1` otherwise. -/
def pairsPow : List (DNA × DNA) → ℕ
  | [] => 1
  | q :: qs => (if q.1.val = q.2.val then 59 else 1) * pairsPow qs

/-- The signed product `59`/`-1` of the pairs. -/
def pairsProd : List (DNA × DNA) → ℤ
  | [] => 1
  | q :: qs => (if q.1.val = q.2.val then (59 : ℤ) else -1) * pairsProd qs

theorem pairsMatch_le_length (l : List (DNA × DNA)) : pairsMatch l ≤ l.length := by
  induction l with
  | nil => simp [pairsMatch]
  | cons q qs ih =>
      rw [pairsMatch, List.length_cons]
      have h : (if q.1.val = q.2.val then 1 else 0) ≤ 1 := by split <;> omega
      omega

theorem pairsMatch_append (a b : List (DNA × DNA)) :
    pairsMatch (a ++ b) = pairsMatch a + pairsMatch b := by
  induction a with
  | nil => simp [pairsMatch]
  | cons q qs ih => simp [pairsMatch, ih, Nat.add_assoc]

theorem pairsPow_append (a b : List (DNA × DNA)) :
    pairsPow (a ++ b) = pairsPow a * pairsPow b := by
  induction a with
  | nil => simp [pairsPow]
  | cons q qs ih => simp [pairsPow, ih, Nat.mul_assoc]

theorem pairsProd_append (a b : List (DNA × DNA)) :
    pairsProd (a ++ b) = pairsProd a * pairsProd b := by
  induction a with
  | nil => simp [pairsProd]
  | cons q qs ih => simp [pairsProd, ih, Int.mul_assoc]

theorem pairsPow_eq_pow_match (l : List (DNA × DNA)) :
    pairsPow l = 59 ^ pairsMatch l := by
  induction l with
  | nil => simp [pairsPow, pairsMatch]
  | cons q qs ih =>
      rw [pairsPow, pairsMatch, ih]
      by_cases h : q.1.val = q.2.val
      · rw [ite_eq_left h, ite_eq_left h,
          show 1 + pairsMatch qs = pairsMatch qs + 1 from by omega, pow_succ]
        ring
      · rw [ite_eq_right h, ite_eq_right h, Nat.one_mul, Nat.zero_add]

theorem pairsProd_eq_prod (l : List (DNA × DNA)) :
    pairsProd l = (l.map (fun q => if q.1.val = q.2.val then (59 : ℤ) else -1)).prod := by
  induction l with
  | nil => rfl
  | cons q qs ih => rw [pairsProd, ih]; rfl

/-- The parity form of the sign `(-1)^k`. -/
theorem neg_one_pow_mod_two (k : ℕ) :
    ((-1 : ℤ) ^ k) = if k % 2 = 0 then 1 else -1 := by
  rw [neg_one_pow_eq_ite]
  have h : Even k ↔ k % 2 = 0 := by
    rw [← Nat.not_odd_iff_even, Nat.not_odd_iff]
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left (h.mpr hk), ite_eq_left hk]
  · rw [ite_eq_right (fun he => hk (h.mp he)), ite_eq_right hk]

theorem pairsProd_eq_signed (l : List (DNA × DNA)) :
    pairsProd l = 59 ^ pairsMatch l * (-1) ^ (l.length - pairsMatch l) := by
  induction l with
  | nil => simp [pairsProd, pairsMatch]
  | cons q qs ih =>
      rw [pairsProd, pairsMatch, List.length_cons, ih]
      set m := pairsMatch qs
      set len := qs.length
      have hm : m ≤ len := pairsMatch_le_length qs
      by_cases h : q.1.val = q.2.val
      · simp only [h, ite_true]
        rw [show len + 1 - (1 + m) = len - m from by omega,
          show 1 + m = m + 1 from by omega, pow_succ]
        ring
      · simp only [h, ite_false]
        rw [Nat.zero_add, show len + 1 - m = (len - m) + 1 from by omega, pow_succ]
        ring

/-- `zInt` is the signed pair product of the window. -/
theorem zInt_eq_pairsProd {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L)
    (x : Fin 2) : zInt w Y hL x = pairsProd (winPairs w Y hL x) := by
  unfold zInt winPairs
  rw [pairsProd_eq_prod, List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro j _
  rw [AssemblyP1.Noisy5BLGuardRAM8.mInt_eq_val]
  rfl

/-- The match count as a list sum of indicators. -/
theorem pairsMatch_eq_sum (l : List (DNA × DNA)) :
    pairsMatch l = (l.map (fun q => if q.1.val = q.2.val then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons q qs ih => rw [pairsMatch, ih]; rfl

/-- The match count of the window. -/
theorem pairsMatch_winPairs {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L)
    (x : Fin 2) :
    pairsMatch (winPairs w Y hL x) =
      ∑ j : Fin (L - 1), if (Y (linPos hL x j)).val = (w j).val then 1 else 0 := by
  rw [pairsMatch_eq_sum, winPairs, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The product of `mInt` over a window is `59^m` times the sign. -/
theorem zInt_eq_pow_signed {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L)
    (x : Fin 2) :
    zInt w Y hL x =
      59 ^ pairsMatch (winPairs w Y hL x) * (-1) ^ ((L - 1) - pairsMatch (winPairs w Y hL x)) := by
  rw [zInt_eq_pairsProd, pairsProd_eq_signed, winPairs_length]

/-! ## 2. The positive and negative parts -/

/-- Positive part of the window score `59^m (-1)^((L-1)-m)`. -/
def zPos (L m : ℕ) : ℕ :=
  if (L - 1 - m) % 2 = 0 then 59 ^ m else 0

/-- Negative part of the window score. -/
def zNeg (L m : ℕ) : ℕ :=
  if (L - 1 - m) % 2 = 0 then 0 else 59 ^ m

/-- The numeric parity split of the signed power. -/
theorem pow_mul_neg_one (L m : ℕ) :
    (59 : ℤ) ^ m * (-1) ^ (L - 1 - m) = (zPos L m : ℤ) - (zNeg L m : ℤ) := by
  rw [neg_one_pow_mod_two]
  by_cases h : (L - 1 - m) % 2 = 0
  · simp [zPos, zNeg, h]
  · have hlt := Nat.mod_lt (L - 1 - m) (by norm_num : 0 < 2)
    have h1 : (L - 1 - m) % 2 = 1 := by omega
    simp [zPos, zNeg, h1]

/-- The signed window score is the difference of the two parts. -/
theorem zInt_eq_pos_sub_neg {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L)
    (x : Fin 2) :
    zInt w Y hL x =
      (zPos L (pairsMatch (winPairs w Y hL x)) : ℤ) -
        (zNeg L (pairsMatch (winPairs w Y hL x)) : ℤ) := by
  rw [zInt_eq_pow_signed]
  exact pow_mul_neg_one L _

/-- The parity split of the power at the word level. -/
theorem pos_neg_words (L m f : ℕ) (hf : f = 59 ^ m) :
    f * (1 - (L - 1 - m) % 2) = zPos L m ∧ f * ((L - 1 - m) % 2) = zNeg L m := by
  have hlt := Nat.mod_lt (L - 1 - m) (by norm_num : 0 < 2)
  rcases (by omega : (L - 1 - m) % 2 = 0 ∨ (L - 1 - m) % 2 = 1) with h | h <;>
    simp [zPos, zNeg, h, hf]

/-! ## 3. Registers and word fits -/

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  bin_lt_val bin_eq_val AgreeExcept regVal_execBlock_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM3 (bin_mod_val)
open AssemblyP1.Noisy5BLGuardRAM4 (regVal_carry execBlock_succ mov_val)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM (ReadsFlat)
open AssemblyP1.CleanScoreWidth
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardCost (Pw gate_facts pw_pow_lt_width two_le_pw mul_le_pw add_le_pw_succ
  const_le_pw le_pw_of_le pow59_le_pw GateFacts)

/-- Number of reads. -/
abbrev rN : Reg := 0
/-- Read length. -/
abbrev rL : Reg := 1
/-- Constant one. -/
abbrev rOne : Reg := 2
/-- Constant zero. -/
abbrev rZero : Reg := 3
/-- Read pointer. -/
abbrev rPtr : Reg := 4
/-- Reads remaining. -/
abbrev rI : Reg := 5
/-- Positive accumulator. -/
abbrev rAccP : Reg := 6
/-- Negative accumulator. -/
abbrev rAccN : Reg := 7
/-- `L - 1 - m`. -/
abbrev rK : Reg := 8
/-- The parity of `L - 1 - m`. -/
abbrev rPar : Reg := 9
/-- The loaded candidate letter. -/
abbrev rA : Reg := 10
/-- The loaded read letter. -/
abbrev rB : Reg := 11
/-- An indicator. -/
abbrev rT : Reg := 12
/-- Scratch. -/
abbrev rTmp2 : Reg := 13
/-- The match count. -/
abbrev rM : Reg := 14
/-- The match factor `58 t + 1`. -/
abbrev rF : Reg := 15
/-- The running power `59 ^ m`. -/
abbrev rFp : Reg := 16
/-- The window start `x in {0,1}`. -/
abbrev rXo : Reg := 17
/-- Address scratch. -/
abbrev rAdr : Reg := 18
/-- The window start `p` in the genome. -/
abbrev rP : Reg := 19
/-- The cyclic genome index. -/
abbrev rQ : Reg := 20
/-- Comparisons remaining. -/
abbrev rJ : Reg := 21
/-- Read offset `x + j`. -/
abbrev rOff : Reg := 22
/-- Read region base. -/
abbrev rRb : Reg := 24
/-- Genome region base. -/
abbrev rGb : Reg := 25
/-- Constant 58. -/
abbrev rC58 : Reg := 26
/-- Constant two. -/
abbrev rTwo : Reg := 31

/-- The word fits of the `(S)` branch under the gate. -/
structure FhFits (n L : ℕ) : Prop where
  hW : 35 ≤ W n L
  hLw : L < 2 ^ width n L
  hw1 : 1 < 2 ^ width n L
  h4 : 4 ≤ 2 ^ width n L
  h59 : 59 ^ (L - 1) < 2 ^ width n L
  h59one : 59 < 2 ^ width n L
  h59L : 59 ^ L < 2 ^ width n L
  hacc : n * (2 * 59 ^ (L - 1)) + 2 * 59 ^ (L - 1) < 2 ^ width n L

theorem pow59_L_lt_width {n L : ℕ} (hW : 35 ≤ W n L) (h17 : L ≤ 17) (hL : 1 ≤ L) :
    59 ^ L < 2 ^ width n L := by
  have h := pow59_le_pw hW h17
  have h2 : 59 ^ L = 59 * 59 ^ (L - 1) := by
    conv_lhs => rw [show L = L - 1 + 1 by omega]
    rw [pow_succ]
    ring
  rw [h2]
  calc 59 * 59 ^ (L - 1) ≤ Pw n L * Pw n L ^ 3 :=
        Nat.mul_le_mul (by
          have h59 : 59 ≤ Pw n L := by
            have h := const_le_pw (n := n) (L := L) (c := 59) (by norm_num) hW
            rwa [pow_one] at h
          exact h59) h.1
    _ = Pw n L ^ 4 := by ring
    _ < 2 ^ width n L := pw_pow_lt_width (n := n) (L := L) (a := 4) (by norm_num) (by omega)

theorem acc_lt_width {n L : ℕ} (hW : 35 ≤ W n L) (h17 : L ≤ 17) (hn : n ≤ Pw n L) :
    n * (2 * 59 ^ (L - 1)) + 2 * 59 ^ (L - 1) < 2 ^ width n L := by
  obtain ⟨h59, h56, h59f⟩ := pow59_le_pw hW h17
  calc n * (2 * 59 ^ (L - 1)) + 2 * 59 ^ (L - 1)
      ≤ Pw n L * Pw n L ^ 3 + Pw n L ^ 3 :=
        Nat.add_le_add (Nat.mul_le_mul hn h59f) h59f
    _ = Pw n L ^ 4 + Pw n L ^ 3 := by ring
    _ ≤ Pw n L ^ 5 :=
        add_le_pw_succ (n := n) (L := L) (a := 4) (x := Pw n L ^ 4) (y := Pw n L ^ 3)
          hW le_rfl (le_pw_of_le (by norm_num : 3 ≤ 4) le_rfl)
    _ < 2 ^ width n L := pw_pow_lt_width (n := n) (L := L) (a := 5) (by norm_num) (by omega)

theorem fhFits_of_gateFacts {n L u : ℕ} (hF : GateFacts n L u) (hL : 2 ≤ L) (_hu : 3 ≤ u)
    (h17 : L ≤ 17) : FhFits n L := by
  have hg := hF.toTuple
  have hW := hg.1
  refine ⟨hW, ?_, ?_, ?_, ?_, ?_, ?_, acc_lt_width hW h17 hg.2.2.1⟩
  · calc L ≤ Pw n L := hg.2.2.2.1
      _ ≤ Pw n L ^ 3 := Nat.le_self_pow (n := 3) (by norm_num) (Pw n L)
      _ < 2 ^ width n L := pw_pow_lt_width (n := n) (L := L) (a := 3) (by norm_num) (by omega)
  · exact lt_of_lt_of_le (by norm_num : (1:ℕ) < 2 ^ 1)
      (Nat.pow_le_pow_right (by norm_num) (by unfold width; omega))
  · have h : (2:ℕ) ^ 2 ≤ 2 ^ width n L :=
      Nat.pow_le_pow_right (by norm_num) (by unfold width; omega)
    simpa using h
  · exact lt_of_le_of_lt (pow59_le_pw hW h17).1
      (pw_pow_lt_width (n := n) (L := L) (a := 3) (by norm_num) (by omega))
  · have h : 59 ^ 1 ≤ 59 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_le_of_lt h (lt_of_le_of_lt (pow59_le_pw hW h17).1
      (pw_pow_lt_width (n := n) (L := L) (a := 3) (by norm_num) (by omega)))
  · exact pow59_L_lt_width hW h17 (by omega)

/-! ## 4. The window loop -/

open AssemblyP1.Noisy5BLGuardRAM8 (carry)
open AssemblyP1.OrientedRigidity (nodeWindow)

/-- The cyclic window letter, unfolded. -/
theorem nodeWindow_apply {L : ℕ} (hL : 0 < L) (g : DNARead L) (p : Fin L)
    (k : Fin (L - 1)) :
    nodeWindow hL g p k = g ⟨(p.val + k.val) % L, Nat.mod_lt _ hL⟩ := rfl

/-- Static input facts of the window loop. -/
structure WinIn {w : ℕ} (st : State w) (L n : ℕ) (g : DNARead L)
    (rr : Fin n → DNARead L) (rb gb : ℕ) : Prop where
  hLr : regVal st rL = L
  hOne : regVal st rOne = 1
  hTwo : regVal st rTwo = 2
  hC58 : regVal st rC58 = 58
  hGb : regVal st rGb = gb
  hReads : ReadsFlat st rb rr
  hGenome : GenomeFlat st gb g

/-- Dynamic facts of the window loop after `k` comparisons of window `x`
of read `i`. -/
structure WinInv {w : ℕ} (st : State w) (L n : ℕ) (hL : 2 ≤ L) (g : DNARead L)
    (rr : Fin n → DNARead L) (wv : Kmer L) (x : Fin 2) (rb p k : ℕ) (i : Fin n) : Prop where
  hk : k ≤ L - 1
  hP : regVal st rP = p
  hXo : regVal st rXo = x.val
  hPtr : regVal st rPtr = rb + i.val * L
  hOff : regVal st rOff = x.val + k
  hQ : regVal st rQ = (p + k) % L
  hJ : regVal st rJ = (L - 1) - k
  hM : regVal st rM = pairsMatch ((winPairs wv (rr i) hL x).take k)
  hF : regVal st rFp = pairsPow ((winPairs wv (rr i) hL x).take k)
  hLr : regVal st rL = L
  hOne : regVal st rOne = 1
  hTwo : regVal st rTwo = 2

/-- One comparison of a window: load the candidate and read letters, update
the match count and the power, advance the cyclic genome index and the read
offset. -/
def winBody : List Instr :=
  [.bin .add rAdr rGb rQ,
   .load rA rAdr,
   .bin .add rAdr rPtr rOff,
   .load rB rAdr,
   .bin .eq rT rB rA,
   .bin .add rM rM rT,
   .bin .mul rF rT rC58,
   .bin .add rF rF rOne,
   .bin .mul rFp rFp rF,
   .bin .add rQ rQ rOne,
   .bin .mod rQ rQ rL,
   .bin .add rOff rOff rOne,
   .bin .sub rJ rJ rOne]

theorem winBody_length : winBody.length = 13 := rfl

/-- The match factor `58 t + 1` is `59` on a match and `1` otherwise. -/
theorem match_factor (t : ℕ) (ht : t = 0 ∨ t = 1) :
    ((if t = 1 then (59 : ℕ) else 1)) = 58 * t + 1 := by
  rcases ht with rfl | rfl <;> norm_num

/-- The body writes exactly its nine work registers. -/
theorem winBody_agree {w : ℕ} (st : State w) :
    AgreeExcept st (execBlock winBody st)
      [rAdr, rA, rB, rT, rM, rF, rFp, rQ, rOff, rJ] :=
  AssemblyP1.Noisy5BLGuardRAM8.agreeExcept_block (by
    intro ii hii rr hrr
    simp only [winBody, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro h; subst h; exact absurd (by decide) hrr))

/-- The body preserves the static input facts. -/
theorem winBody_WinIn {L n : ℕ} (st : State (width n L)) (g : DNARead L)
    (rr : Fin n → DNARead L) (rb gb : ℕ) (ctx : WinIn st L n g rr rb gb) :
    WinIn (execBlock winBody st) L n g rr rb gb := by
  have h := winBody_agree st
  have hmem : (execBlock winBody st).mem = st.mem :=
    AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq (block_runs winBody st)
      (AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide))
  exact ⟨(h rL (by decide)).trans ctx.hLr, (h rOne (by decide)).trans ctx.hOne,
    (h rTwo (by decide)).trans ctx.hTwo, (h rC58 (by decide)).trans ctx.hC58,
    (h rGb (by decide)).trans ctx.hGb, by unfold ReadsFlat; rw [hmem]; exact ctx.hReads,
    by unfold GenomeFlat; rw [hmem]; exact ctx.hGenome⟩

set_option maxHeartbeats 800000 in
/-- **One comparison.**  From the invariant at `k < L-1` the thirteen-instruction
body runs in `27` steps and re-establishes it at `k+1`. -/
theorem winBody_runs {L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L)
    (rr : Fin n → DNARead L) (wv : Kmer L) (x : Fin 2) (rb gb p k : ℕ) (i : Fin n)
    (fits : FhFits n L) (hGenW : gb + L ≤ 2 ^ width n L)
    (hReadW : rb + n * L + L ≤ 2 ^ width n L)
    (hp : p < L) (hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩)
    (hk : k < L - 1) (ctx : WinIn st L n g rr rb gb)
    (inv : WinInv st L n hL g rr wv x rb p k i) :
    Runs (block winBody) st (execBlock winBody st) 27 ∧
      WinInv (execBlock winBody st) L n hL g rr wv x rb p (k + 1) i := by
  have hqlt : (p + k) % L < L := Nat.mod_lt _ (by omega)
  have hk1 : k + 1 ≤ L - 1 := by omega
  have hxk : x.val + k < L := by have := x.isLt; omega
  have h1w : 1 < 2 ^ width n L := by have := fits.hLw; omega
  have h4w : 4 ≤ 2 ^ width n L := fits.h4
  have hLp1 : L + 1 ≤ 2 ^ width n L := by
    have h4 := fits.h4; have hLw := fits.hLw; omega
  have hX2 : 2 ≤ 2 ^ width n L := by have h4 := fits.h4; omega
  have h59m : 59 ^ (L - 1) * 59 < 2 ^ width n L := by
    rw [show 59 ^ (L - 1) * 59 = 59 ^ L from by
      conv_rhs => rw [show L = L - 1 + 1 by omega]
      rw [pow_succ]]
    exact fits.h59L
  have hwv' : wv ⟨k, hk⟩ = g ⟨(p + k) % L, hqlt⟩ := by
    rw [hwv, nodeWindow_apply]
  let b0 := st
  let b1 := (Instr.bin .add rAdr rGb rQ).exec b0
  let b2 := (Instr.load rA rAdr).exec b1
  let b3 := (Instr.bin .add rAdr rPtr rOff).exec b2
  let b4 := (Instr.load rB rAdr).exec b3
  let b5 := (Instr.bin .eq rT rB rA).exec b4
  let b6 := (Instr.bin .add rM rM rT).exec b5
  let b7 := (Instr.bin .mul rF rT rC58).exec b6
  let b8 := (Instr.bin .add rF rF rOne).exec b7
  let b9 := (Instr.bin .mul rFp rFp rF).exec b8
  let b10 := (Instr.bin .add rQ rQ rOne).exec b9
  let b11 := (Instr.bin .mod rQ rQ rL).exec b10
  let b12 := (Instr.bin .add rOff rOff rOne).exec b11
  let b13 := (Instr.bin .sub rJ rJ rOne).exec b12
  have hrun : Runs (block winBody) st b13 27 := by
    have h := block_runs winBody st
    have he : execBlock winBody st = b13 := rfl
    rw [he] at h
    rwa [winBody_length] at h
  have hmG : b0.mem (encode (width n L) (gb + (p + k) % L)) =
      encode (width n L) (g ⟨(p + k) % L, hqlt⟩).val := ctx.hGenome ⟨_, hqlt⟩
  have hmR : b0.mem (encode (width n L) (rb + i.val * L + (x.val + k))) =
      encode (width n L) ((rr i) ⟨x.val + k, hxk⟩).val := by
    have h := ctx.hReads i ⟨x.val + k, hxk⟩
    simpa [Nat.add_assoc] using h
  have p1Adr : regVal b1 rAdr = gb + (p + k) % L :=
    bin_add_val b0 rAdr rGb rQ _ _ ctx.hGb inv.hQ (by omega)
  have hletG : (g ⟨(p + k) % L, hqlt⟩).val < 2 ^ width n L :=
    lt_of_lt_of_le (g _).isLt h4w
  have p2A : regVal b2 rA = (wv ⟨k, hk⟩).val := by
    rw [hwv']
    exact load_val b1 rA rAdr _ _ p1Adr hmG hletG
  have p2Ptr : regVal b2 rPtr = rb + i.val * L := by
    simp (config := { decide := true }) [b2, b1, b0, Instr.exec, at_put_other]
    exact inv.hPtr
  have p2Off : regVal b2 rOff = x.val + k := by
    simp (config := { decide := true }) [b2, b1, b0, Instr.exec, at_put_other]
    exact inv.hOff
  have hRR : rb + i.val * L + (x.val + k) < 2 ^ width n L := by
    have hmul : i.val * L ≤ n * L := Nat.mul_le_mul_right L (le_of_lt i.isLt)
    have hx1 : x.val ≤ 1 := by have := x.isLt; omega
    have hk' : k ≤ L - 1 := by omega
    omega
  have p3Adr : regVal b3 rAdr = rb + i.val * L + (x.val + k) :=
    bin_add_val b2 rAdr rPtr rOff _ _ p2Ptr p2Off hRR
  have hletR : ((rr i) ⟨x.val + k, hxk⟩).val < 2 ^ width n L :=
    lt_of_lt_of_le ((rr i) _).isLt h4w
  have p4B : regVal b4 rB = ((rr i) ⟨x.val + k, hxk⟩).val :=
    load_val b3 rB rAdr _ _ p3Adr hmR hletR
  have p4A : regVal b4 rA = (wv ⟨k, hk⟩).val := by
    simp (config := { decide := true }) [b4, b3, b2, Instr.exec, at_put_other]
    exact p2A
  have p5T : regVal b5 rT =
      (if ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val then 1 else 0) :=
    bin_eq_val b4 rT rB rA _ _ p4B p4A h1w
  have p5M : regVal b5 rM = pairsMatch ((winPairs wv (rr i) hL x).take k) := by
    simp (config := { decide := true }) [b5, b4, b3, b2, b1, b0, Instr.exec, at_put_other]
    exact inv.hM
  have hMle : pairsMatch ((winPairs wv (rr i) hL x).take k) ≤ L - 1 := by
    have hlen := winPairs_length wv (rr i) hL x
    have := pairsMatch_le_length ((winPairs wv (rr i) hL x).take k)
    rw [List.length_take] at this
    omega
  have p6M : regVal b6 rM = pairsMatch ((winPairs wv (rr i) hL x).take k) +
      (if ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val then 1 else 0) :=
    bin_add_val b5 rM rM rT _ _ p5M p5T (by
      have ht : (if ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val then 1 else 0) ≤ 1 := by
        split <;> omega
      have : pairsMatch ((winPairs wv (rr i) hL x).take k) +
          (if ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val then 1 else 0) ≤ L := by omega
      exact lt_of_le_of_lt this fits.hLw)
  have p6T : regVal b6 rT =
      (if ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val then 1 else 0) := by
    simp (config := { decide := true }) [b6, Instr.exec, at_put_other]
    exact p5T
  have p7F : regVal b7 rF =
      (if ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val then 1 else 0) * 58 :=
    bin_mul_val b6 rF rT rC58 _ _ p6T ctx.hC58 (by
      have ht : (if ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val then 1 else 0) ≤ 1 := by
        split <;> omega
      have h58 : (if ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val then 1 else 0) * 58 ≤ 58 := by
        omega
      exact lt_of_le_of_lt h58 (by have h := fits.h59one; omega))
  have p7One : regVal b7 rOne = 1 := by
    simp (config := { decide := true }) [b7, Instr.exec, at_put_other]
    exact ctx.hOne
  have p8F : regVal b8 rF =
      (if ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val then 1 else 0) * 58 + 1 :=
    bin_add_val b7 rF rF rOne _ _ p7F p7One (by
      have ht : (if ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val then 1 else 0) ≤ 1 := by
        split <;> omega
      have h59 : (if ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val then 1 else 0) * 58 + 1 ≤ 59 := by
        omega
      exact lt_of_le_of_lt h59 fits.h59one)
  have p8Fp : regVal b8 rFp = pairsPow ((winPairs wv (rr i) hL x).take k) := by
    simp (config := { decide := true }) [b8, b7, Instr.exec, at_put_other]
    exact inv.hF
  have hFple : pairsPow ((winPairs wv (rr i) hL x).take k) ≤ 59 ^ (L - 1) := by
    rw [pairsPow_eq_pow_match]
    exact Nat.pow_le_pow_right (by norm_num) hMle
  have hFact : (if ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val then 1 else 0) * 58 + 1 ≤ 59 := by
    split <;> omega
  have p9Fp : regVal b9 rFp = pairsPow ((winPairs wv (rr i) hL x).take k) *
      ((if ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val then 1 else 0) * 58 + 1) :=
    bin_mul_val b8 rFp rFp rF _ _ p8Fp p8F (by
      calc pairsPow ((winPairs wv (rr i) hL x).take k) *
            ((if ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val then 1 else 0) * 58 + 1)
          ≤ 59 ^ (L - 1) * 59 := Nat.mul_le_mul hFple hFact
        _ < 2 ^ width n L := h59m)
  have p9Q : regVal b9 rQ = (p + k) % L := by
    simp (config := { decide := true }) [b9, b8, b7, b6, b5, b4, b3, Instr.exec, at_put_other]
    exact inv.hQ
  have p9L : regVal b9 rL = L := by
    simp (config := { decide := true }) [b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, Instr.exec,
      at_put_other]
    exact ctx.hLr
  have p9One : regVal b9 rOne = 1 := by
    simp (config := { decide := true }) [b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, Instr.exec,
      at_put_other]
    exact ctx.hOne
  have p10Q : regVal b10 rQ = (p + k) % L + 1 :=
    bin_add_val b9 rQ rQ rOne _ _ p9Q p9One (by omega)
  have p10L : regVal b10 rL = L := by
    simp (config := { decide := true }) [b10, Instr.exec, at_put_other]
    exact p9L
  have p11Q : regVal b11 rQ = ((p + k) % L + 1) % L :=
    bin_mod_val b10 rQ rQ rL _ _ p10Q p10L
  have p9Off : regVal b9 rOff = x.val + k := by
    simp (config := { decide := true }) [b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, Instr.exec,
      at_put_other]
    exact inv.hOff
  have p11One : regVal b11 rOne = 1 := by
    simp (config := { decide := true }) [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0,
      Instr.exec, at_put_other]
    exact ctx.hOne
  have p12Off : regVal b12 rOff = x.val + k + 1 :=
    bin_add_val b11 rOff rOff rOne _ _ p9Off p11One (by omega)
  have p9J : regVal b9 rJ = (L - 1) - k := by
    simp (config := { decide := true }) [b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, Instr.exec,
      at_put_other]
    exact inv.hJ
  have p12J : regVal b12 rJ = (L - 1) - k := by
    simp (config := { decide := true }) [b12, b11, b10, Instr.exec, at_put_other]
    exact p9J
  have p12One : regVal b12 rOne = 1 := by
    simp (config := { decide := true }) [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0,
      Instr.exec, at_put_other]
    exact ctx.hOne
  have p13J : regVal b13 rJ = (L - 1) - k - 1 :=
    bin_sub_val b12 rJ rJ rOne _ _ p12J p12One
  have hP13 : regVal b13 rP = regVal b0 rP := by
    simp (config := { decide := true }) [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1,
      b0, Instr.exec, at_put_other]
  have hXo13 : regVal b13 rXo = regVal b0 rXo := by
    simp (config := { decide := true }) [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1,
      b0, Instr.exec, at_put_other]
  have hPtr13 : regVal b13 rPtr = regVal b0 rPtr := by
    simp (config := { decide := true }) [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1,
      b0, Instr.exec, at_put_other]
  have hcarryM : regVal b13 rM = regVal b6 rM := by
    simp (config := { decide := true }) [b13, b12, b11, b10, b9, b8, b7, b6, Instr.exec,
      at_put_other]
  have hcarryF : regVal b13 rFp = regVal b9 rFp := by
    simp (config := { decide := true }) [b13, b12, b11, b10, b9, Instr.exec, at_put_other]
  have hpaircond : ((rr i ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val) ↔
      ((rr i (linPos hL x ⟨k, hk⟩)).val = (wv ⟨k, hk⟩).val) := Iff.rfl
  have hMfin : pairsMatch ((winPairs wv (rr i) hL x).take (k + 1)) =
      pairsMatch ((winPairs wv (rr i) hL x).take k) +
        (if ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val then 1 else 0) := by
    rw [winPairs_take_succ wv (rr i) hL x k hk, pairsMatch_append]
    rw [show pairsMatch [(rr i (linPos hL x ⟨k, hk⟩), wv ⟨k, hk⟩)] =
        (if ((rr i) (linPos hL x ⟨k, hk⟩)).val = (wv ⟨k, hk⟩).val then 1 else 0) by
      simp [pairsMatch]]
    rw [if_congr hpaircond.symm rfl rfl]
  have hFfin : pairsPow ((winPairs wv (rr i) hL x).take (k + 1)) =
      pairsPow ((winPairs wv (rr i) hL x).take k) *
        ((if ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val then 1 else 0) * 58 + 1) := by
    rw [winPairs_take_succ wv (rr i) hL x k hk, pairsPow_append]
    rw [show pairsPow [(rr i (linPos hL x ⟨k, hk⟩), wv ⟨k, hk⟩)] =
        (if ((rr i) (linPos hL x ⟨k, hk⟩)).val = (wv ⟨k, hk⟩).val then 59 else 1) by
      simp [pairsPow]]
    rw [if_congr hpaircond.symm rfl rfl]
    by_cases hc : ((rr i) ⟨x.val + k, hxk⟩).val = (wv ⟨k, hk⟩).val <;> simp [hc]
  have he : execBlock winBody st = b13 := rfl
  rw [he]
  refine ⟨hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show k + 1 ≤ L - 1
    omega
  · rw [hP13]; exact inv.hP
  · rw [hXo13]; exact inv.hXo
  · rw [hPtr13]; exact inv.hPtr
  · rw [show x.val + (k + 1) = x.val + k + 1 by omega]
    exact p12Off
  · rw [show (p + (k + 1)) % L = ((p + k) % L + 1) % L from by
      rw [show p + (k + 1) = (p + k) + 1 by omega, Nat.add_mod,
        Nat.mod_eq_of_lt (by omega : 1 < L)]]
    exact p11Q
  · rw [show (L - 1) - (k + 1) = (L - 1) - k - 1 by omega]
    exact p13J
  · rw [hcarryM, hMfin]
    exact p6M
  · rw [hcarryF, hFfin]
    exact p9Fp
  · have h : regVal b13 rL = regVal b0 rL := by
      simp (config := { decide := true }) [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2,
        b1, b0, Instr.exec, at_put_other]
    rw [h]; exact ctx.hLr
  · have h : regVal b13 rOne = regVal b0 rOne := by
      simp (config := { decide := true }) [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2,
        b1, b0, Instr.exec, at_put_other]
    rw [h]; exact ctx.hOne
  · have h : regVal b13 rTwo = regVal b0 rTwo := by
      simp (config := { decide := true }) [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2,
        b1, b0, Instr.exec, at_put_other]
    rw [h]; exact ctx.hTwo

/-- The window loop. -/
def winLoop : Code := .loop rJ (block winBody)

/-- **The window loop.**  From the invariant at `k <= L-1` the loop runs in
`28 (L-1-k) + 1` steps and reaches `k = L-1`. -/
theorem winLoop_runs {L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L)
    (rr : Fin n → DNARead L) (wv : Kmer L) (x : Fin 2) (rb gb p : ℕ) (i : Fin n)
    (fits : FhFits n L) (hGenW : gb + L ≤ 2 ^ width n L)
    (hReadW : rb + n * L + L ≤ 2 ^ width n L)
    (hp : p < L) (hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩)
    (ctx : WinIn st L n g rr rb gb) (k : ℕ) (hk : k ≤ L - 1)
    (inv : WinInv st L n hL g rr wv x rb p k i) :
    ∃ t K, Runs winLoop st t K ∧ K = 28 * (L - 1 - k) + 1 ∧
      WinInv t L n hL g rr wv x rb p (L - 1) i := by
  have aux : ∀ j k' : ℕ, k' = L - 1 - j → j ≤ L - 1 →
      ∀ (s' : State (width n L)), WinIn s' L n g rr rb gb →
      WinInv s' L n hL g rr wv x rb p k' i →
      ∃ t K, Runs winLoop s' t K ∧ K = 28 * j + 1 ∧
        WinInv t L n hL g rr wv x rb p (L - 1) i := by
    intro j
    induction j with
    | zero =>
        intro k' hk' _ s' _ inv'
        have hJ0 : regVal s' rJ = 0 := by rw [inv'.hJ, hk']; omega
        exact ⟨s', 1, Runs.done hJ0, by omega, by simpa [show k' = L - 1 from by omega] using inv'⟩
    | succ j ih =>
        intro k' hk' hjle s' ctx' inv'
        have hjk : k' < L - 1 := by omega
        have hk'' : k' + 1 = L - 1 - j := by omega
        obtain ⟨hrun, invt⟩ :=
          winBody_runs s' hL g rr wv x rb gb p k' i fits hGenW hReadW hp hwv hjk ctx' inv'
        obtain ⟨t', K', hrest, hK', hfin⟩ := ih (k' + 1) hk'' (by omega)
          (execBlock winBody s') (winBody_WinIn s' g rr rb gb ctx') invt
        exact ⟨t', 1 + 27 + K', Runs.more (by
          have h : (s'.get rJ).val = (L - 1) - k' := inv'.hJ
          rw [h]
          omega) hrun hrest, by omega, hfin⟩
  exact aux (L - 1 - k) k (by omega) (by omega) st ctx inv

/-! ## 5. The window stage: setup, loop, parity split -/

/-- Set the window start, the counters and the loop state. -/
def winSetup (xo : ℕ) : List Instr :=
  [.imm rXo xo,
   .imm rM 0,
   .imm rFp 1,
   .mov rOff rXo,
   .mov rQ rP,
   .mov rJ rL,
   .bin .sub rJ rJ rOne]

theorem winSetup_length (xo : ℕ) : (winSetup xo).length = 7 := rfl

theorem winSetup_spec {w : ℕ} (s : State w) (xo : ℕ) {p L : ℕ}
    (_hp : p < L) (hL : regVal s rL = L) (hOne : regVal s rOne = 1)
    (hP : regVal s rP = p)
    (hxo : xo < 2 ^ w) (h1w : 1 < 2 ^ w) :
    regVal (execBlock (winSetup xo) s) rXo = xo ∧
      regVal (execBlock (winSetup xo) s) rM = 0 ∧
      regVal (execBlock (winSetup xo) s) rFp = 1 ∧
      regVal (execBlock (winSetup xo) s) rOff = xo ∧
      regVal (execBlock (winSetup xo) s) rQ = p ∧
      regVal (execBlock (winSetup xo) s) rJ = L - 1 := by
  let t0 := s
  let t1 := (Instr.imm rXo xo).exec t0
  let t2 := (Instr.imm rM 0).exec t1
  let t3 := (Instr.imm rFp 1).exec t2
  let t4 := (Instr.mov rOff rXo).exec t3
  let t5 := (Instr.mov rQ rP).exec t4
  let t6 := (Instr.mov rJ rL).exec t5
  let t7 := (Instr.bin .sub rJ rJ rOne).exec t6
  have e : execBlock (winSetup xo) s = t7 := rfl
  have v1 : regVal t1 rXo = xo := imm_val _ _ _ hxo
  have v2 : regVal t2 rM = 0 := imm_val _ _ _ (by omega)
  have v3 : regVal t3 rFp = 1 := imm_val _ _ _ h1w
  have v4 : regVal t4 rOff = xo := by
    rw [show t4 = (Instr.mov rOff rXo).exec t3 from rfl, mov_val]
    exact v1
  have v5 : regVal t5 rQ = p := by
    rw [show t5 = (Instr.mov rQ rP).exec t4 from rfl, mov_val]
    simp (config := { decide := true }) [t4, t3, t2, t1, t0, Instr.exec, at_put_other]
    exact hP
  have v6 : regVal t6 rJ = L := by
    rw [show t6 = (Instr.mov rJ rL).exec t5 from rfl, mov_val]
    simp (config := { decide := true }) [t5, t4, t3, t2, t1, t0, Instr.exec, at_put_other]
    exact hL
  have v6one : regVal t6 rOne = 1 := by
    simp (config := { decide := true }) [t6, t5, t4, t3, t2, t1, t0, Instr.exec, at_put_other]
    exact hOne
  have v7 : regVal t7 rJ = L - 1 := by
    rw [show t7 = (Instr.bin .sub rJ rJ rOne).exec t6 from rfl]
    exact bin_sub_val t6 rJ rJ rOne _ _ v6 v6one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]
    simp (config := { decide := true }) [t7, t6, t5, t4, t3, t2, t1, Instr.exec, at_put_other]
    exact v1
  · rw [e]
    simp (config := { decide := true }) [t7, t6, t5, t4, t3, Instr.exec, at_put_other]
    exact v2
  · rw [e]
    simp (config := { decide := true }) [t7, t6, t5, t4, Instr.exec, at_put_other]
    exact v3
  · rw [e]
    simp (config := { decide := true }) [t7, t6, t5, Instr.exec, at_put_other]
    exact v4
  · rw [e]
    simp (config := { decide := true }) [t7, t6, Instr.exec, at_put_other]
    exact v5
  · exact v7

/-- Split the power into the positive and negative accumulators by parity. -/
def winSplit : List Instr :=
  [.bin .sub rK rL rOne,
   .bin .sub rK rK rM,
   .bin .mod rPar rK rTwo,
   .bin .sub rTmp2 rOne rPar,
   .bin .mul rTmp2 rTmp2 rFp,
   .bin .mul rFp rFp rPar,
   .bin .add rAccP rAccP rTmp2,
   .bin .add rAccN rAccN rFp]

theorem winSplit_length : winSplit.length = 8 := rfl

/-- **The parity split.**  From the match count `m` and the power `f = 59^m`
the eight-instruction block adds the positive part to `rAccP` and the
negative part to `rAccN`, at cost `17`. -/
theorem winSplit_runs {L n : ℕ} (s : State (width n L)) (m f accP accN : ℕ)
    (hL : regVal s rL = L) (hOne : regVal s rOne = 1) (hTwo : regVal s rTwo = 2)
    (hM : regVal s rM = m) (hF : regVal s rFp = f) (hf : f = 59 ^ m) (hm : m ≤ L - 1)
    (hP : regVal s rAccP = accP) (hN : regVal s rAccN = accN)
    (hPW : accP + 59 ^ (L - 1) < 2 ^ width n L)
    (hNW : accN + 59 ^ (L - 1) < 2 ^ width n L)
    (hfw : 59 ^ (L - 1) < 2 ^ width n L) :
    ∃ t, Runs (block winSplit) s t 17 ∧
      regVal t rAccP = accP + zPos L m ∧
      regVal t rAccN = accN + zNeg L m := by
  let t0 := s
  let t1 := (Instr.bin .sub rK rL rOne).exec t0
  let t2 := (Instr.bin .sub rK rK rM).exec t1
  let t3 := (Instr.bin .mod rPar rK rTwo).exec t2
  let t4 := (Instr.bin .sub rTmp2 rOne rPar).exec t3
  let t5 := (Instr.bin .mul rTmp2 rTmp2 rFp).exec t4
  let t6 := (Instr.bin .mul rFp rFp rPar).exec t5
  let t7 := (Instr.bin .add rAccP rAccP rTmp2).exec t6
  let t8 := (Instr.bin .add rAccN rAccN rFp).exec t7
  have hrun : Runs (block winSplit) s t8 17 := by
    have h := block_runs winSplit s
    have he : execBlock winSplit s = t8 := rfl
    rw [he] at h
    rwa [winSplit_length] at h
  have v1 : regVal t1 rK = L - 1 := bin_sub_val t0 rK rL rOne _ _ hL hOne
  have v2 : regVal t2 rK = L - 1 - m := bin_sub_val t1 rK rK rM _ _ v1 hM
  have v3 : regVal t3 rPar = (L - 1 - m) % 2 := bin_mod_val t2 rPar rK rTwo _ _ v2 hTwo
  have hpar2 : (L - 1 - m) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have v4 : regVal t4 rTmp2 = 1 - (L - 1 - m) % 2 := bin_sub_val t3 rTmp2 rOne rPar _ _ hOne v3
  have v5 : regVal t5 rTmp2 = (1 - (L - 1 - m) % 2) * f :=
    bin_mul_val t4 rTmp2 rTmp2 rFp _ _ v4 hF (by
      have hfm : f ≤ 59 ^ (L - 1) := by
        rw [hf]
        exact Nat.pow_le_pow_right (by norm_num) hm
      have hle : (1 - (L - 1 - m) % 2) * f ≤ 1 * 59 ^ (L - 1) := by
        have h1 : 1 - (L - 1 - m) % 2 ≤ 1 := by omega
        exact Nat.mul_le_mul h1 hfm
      omega)
  have v6 : regVal t6 rFp = f * ((L - 1 - m) % 2) :=
    bin_mul_val t5 rFp rFp rPar _ _ (by
      simp (config := { decide := true }) [t5, t4, t3, t2, t1, t0, Instr.exec, at_put_other]
      exact hF) v3 (by
      have : f * ((L - 1 - m) % 2) ≤ 59 ^ (L - 1) := by
        calc f * ((L - 1 - m) % 2) ≤ f * 1 := Nat.mul_le_mul_left _ (by omega)
          _ = 59 ^ m := by rw [hf, Nat.mul_one]
          _ ≤ 59 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) hm
      omega)
  have v7 : regVal t7 rAccP = accP + (1 - (L - 1 - m) % 2) * f :=
    bin_add_val t6 rAccP rAccP rTmp2 _ _ (by
      simp (config := { decide := true }) [t6, t5, t4, t3, t2, t1, t0, Instr.exec, at_put_other]
      exact hP) v5 (by
      have : (1 - (L - 1 - m) % 2) * f ≤ 59 ^ (L - 1) := by
        have h1 : 1 - (L - 1 - m) % 2 ≤ 1 := by omega
        calc (1 - (L - 1 - m) % 2) * f ≤ 1 * f := Nat.mul_le_mul h1 le_rfl
          _ = 59 ^ m := by rw [hf, Nat.one_mul]
          _ ≤ 59 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) hm
      omega)
  have v8 : regVal t8 rAccN = accN + f * ((L - 1 - m) % 2) :=
    bin_add_val t7 rAccN rAccN rFp _ _ (by
      simp (config := { decide := true }) [t7, t6, t5, t4, t3, t2, t1, t0, Instr.exec, at_put_other]
      exact hN) v6 (by
      have : f * ((L - 1 - m) % 2) ≤ 59 ^ (L - 1) := by
        calc f * ((L - 1 - m) % 2) ≤ f * 1 := Nat.mul_le_mul_left _ (by omega)
          _ = 59 ^ m := by rw [hf, Nat.mul_one]
          _ ≤ 59 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) hm
      omega)
  obtain ⟨hpz, hnz⟩ := pos_neg_words L m f hf
  have v7' : regVal t8 rAccP = accP + (1 - (L - 1 - m) % 2) * f := by
    simp (config := { decide := true }) [t8, Instr.exec, at_put_other]
    exact v7
  refine ⟨t8, hrun, ?_, ?_⟩
  · rw [v7', mul_comm, hpz]
  · rw [v8, hnz]

/-- The setup preserves every register it does not write. -/
theorem winSetup_preserves {w : ℕ} (s : State w) (xo : ℕ) (r : Reg)
    (h : r ∉ [rXo, rM, rFp, rOff, rQ, rJ]) :
    regVal (execBlock (winSetup xo) s) r = regVal s r := by
  apply AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves
  intro ii hii
  simp only [winSetup, List.mem_cons, List.mem_nil_iff, or_false] at hii
  rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [AssemblyP1.CleanRAMRegisterFrame.preservesInstr] <;>
    exact fun hh => h (by rw [hh]; decide)

/-- The window stage: setup, loop, parity split. -/
def winStage (xo : ℕ) : Code := .seq (block (winSetup xo)) (.seq winLoop (block winSplit))

/-- **The window stage.**  For one window `x` of one read the stage runs in
`28 L + 7` steps and adds the window's positive and negative parts to the two
accumulators. -/
theorem winStage_runs {L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L)
    (rr : Fin n → DNARead L) (wv : Kmer L) (x : Fin 2) (xo rb gb p : ℕ) (i : Fin n)
    (fits : FhFits n L) (hGenW : gb + L ≤ 2 ^ width n L)
    (hReadW : rb + n * L + L ≤ 2 ^ width n L)
    (hp : p < L) (hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩)
    (hxo : xo = x.val) (ctx : WinIn st L n g rr rb gb)
    (hPtr : regVal st rPtr = rb + i.val * L) (hP : regVal st rP = p)
    (accP accN : ℕ) (hAccP : regVal st rAccP = accP) (hAccN : regVal st rAccN = accN)
    (hPW : accP + 59 ^ (L - 1) < 2 ^ width n L)
    (hNW : accN + 59 ^ (L - 1) < 2 ^ width n L) :
    ∃ t, Runs (winStage xo) st t (28 * L + 7) ∧
      regVal t rAccP = accP + zPos L (pairsMatch (winPairs wv (rr i) hL x)) ∧
      regVal t rAccN = accN + zNeg L (pairsMatch (winPairs wv (rr i) hL x)) := by
  have hxoW : xo < 2 ^ width n L := by
    rw [hxo]
    have := x.isLt
    have h4 := fits.h4
    omega
  obtain ⟨hXo, hM, hFp, hOff, hQ, hJ⟩ :=
    winSetup_spec st xo hp ctx.hLr ctx.hOne hP hxoW fits.hw1
  have hms : (winSetup xo).all AssemblyP1.Noisy5BLGuardRAM2.memSafe = true := by
    simp [winSetup, AssemblyP1.Noisy5BLGuardRAM2.memSafe]
  have hmem : (execBlock (winSetup xo) st).mem = st.mem :=
    AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq (block_runs (winSetup xo) st)
      (AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block hms)
  have hPtr' : regVal (execBlock (winSetup xo) st) rPtr = rb + i.val * L := by
    rw [winSetup_preserves st xo rPtr (by decide)]; exact hPtr
  have hP' : regVal (execBlock (winSetup xo) st) rP = p := by
    rw [winSetup_preserves st xo rP (by decide)]; exact hP
  have hLr' : regVal (execBlock (winSetup xo) st) rL = L := by
    rw [winSetup_preserves st xo rL (by decide)]; exact ctx.hLr
  have hOne' : regVal (execBlock (winSetup xo) st) rOne = 1 := by
    rw [winSetup_preserves st xo rOne (by decide)]; exact ctx.hOne
  have hTwo' : regVal (execBlock (winSetup xo) st) rTwo = 2 := by
    rw [winSetup_preserves st xo rTwo (by decide)]; exact ctx.hTwo
  have hC58' : regVal (execBlock (winSetup xo) st) rC58 = 58 := by
    rw [winSetup_preserves st xo rC58 (by decide)]; exact ctx.hC58
  have hGb' : regVal (execBlock (winSetup xo) st) rGb = gb := by
    rw [winSetup_preserves st xo rGb (by decide)]; exact ctx.hGb
  have hReads' : ReadsFlat (execBlock (winSetup xo) st) rb rr := by
    intro ii jj
    rw [hmem]
    exact ctx.hReads ii jj
  have hGenome' : GenomeFlat (execBlock (winSetup xo) st) gb g := by
    intro jj
    rw [hmem]
    exact ctx.hGenome jj
  have hAccP' : regVal (execBlock (winSetup xo) st) rAccP = accP := by
    rw [winSetup_preserves st xo rAccP (by decide)]; exact hAccP
  have hAccN' : regVal (execBlock (winSetup xo) st) rAccN = accN := by
    rw [winSetup_preserves st xo rAccN (by decide)]; exact hAccN
  have ctx' : WinIn (execBlock (winSetup xo) st) L n g rr rb gb :=
    ⟨hLr', hOne', hTwo', hC58', hGb', hReads', hGenome'⟩
  have inv0 : WinInv (execBlock (winSetup xo) st) L n hL g rr wv x rb p 0 i :=
    ⟨by omega, hP', by rw [hXo, hxo], hPtr',
     by rw [hOff, hxo, Nat.add_zero],
     by rw [hQ, Nat.add_zero, Nat.mod_eq_of_lt hp],
     by rw [hJ, Nat.sub_zero],
     by rw [hM]; rfl,
     by rw [hFp]; rfl,
     hLr', hOne', hTwo'⟩
  obtain ⟨t1, K1, hrun1, hK1, inv1⟩ :=
    winLoop_runs (execBlock (winSetup xo) st) hL g rr wv x rb gb p i fits hGenW hReadW hp hwv
      ctx' 0 (by omega) inv0
  have hm : pairsMatch (winPairs wv (rr i) hL x) ≤ L - 1 := by
    have := pairsMatch_le_length (winPairs wv (rr i) hL x)
    rwa [winPairs_length] at this
  have hM1 : regVal t1 rM = pairsMatch (winPairs wv (rr i) hL x) := by
    rw [inv1.hM, ← winPairs_length wv (rr i) hL x, List.take_length]
  have hF1 : regVal t1 rFp = pairsPow (winPairs wv (rr i) hL x) := by
    rw [inv1.hF, ← winPairs_length wv (rr i) hL x, List.take_length]
  have hpresP : AssemblyP1.CleanRAMRegisterFrame.preserves rAccP winLoop :=
    AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rAccP) (is := winBody) (by decide)
  have hpresN : AssemblyP1.CleanRAMRegisterFrame.preserves rAccN winLoop :=
    AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rAccN) (is := winBody) (by decide)
  have hAccP1 : regVal t1 rAccP = accP :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun1 hpresP)).trans hAccP'
  have hAccN1 : regVal t1 rAccN = accN :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun1 hpresN)).trans hAccN' 
  obtain ⟨t2, hrun2, hAccP2, hAccN2⟩ :=
    winSplit_runs t1 (pairsMatch (winPairs wv (rr i) hL x)) (pairsPow (winPairs wv (rr i) hL x))
      accP accN inv1.hLr inv1.hOne inv1.hTwo hM1 hF1 (pairsPow_eq_pow_match _) hm
      hAccP1 hAccN1
      (by
        have := hPW
        omega)
      (by
        have := hNW
        omega)
      fits.h59
  refine ⟨t2, ?_, hAccP2, hAccN2⟩
  have hRun : Runs (winStage xo) st t2 (28 * L + 7) := by
    have h := Runs.seq (block_runs (winSetup xo) st) (Runs.seq hrun1 hrun2)
    have h15 : 2 * (winSetup xo).length + 1 = 15 := by rw [winSetup_length]
    rw [h15] at h
    have hC : 1 + 15 + (1 + K1 + 17) = 28 * L + 7 := by
      rw [hK1]
      omega
    rwa [hC] at h
  exact hRun

/-! ## 6. The per-read sums -/

/-- The positive part of one read's two window scores. -/
def readPos {L : ℕ} (wv : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) : ℕ :=
  zPos L (pairsMatch (winPairs wv Y hL 0)) + zPos L (pairsMatch (winPairs wv Y hL 1))

/-- The negative part of one read's two window scores. -/
def readNeg {L : ℕ} (wv : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) : ℕ :=
  zNeg L (pairsMatch (winPairs wv Y hL 0)) + zNeg L (pairsMatch (winPairs wv Y hL 1))

/-- The positive part summed over a list of reads. -/
def posLSum {L : ℕ} (wv : Kmer L) (l : List (DNARead L)) (hL : 2 ≤ L) : ℕ :=
  (l.map (fun Y => readPos wv Y hL)).sum

/-- The negative part summed over a list of reads. -/
def negLSum {L : ℕ} (wv : Kmer L) (l : List (DNARead L)) (hL : 2 ≤ L) : ℕ :=
  (l.map (fun Y => readNeg wv Y hL)).sum

/-- The integer read statistic summed over a list of reads. -/
def fhatLSum {L : ℕ} (wv : Kmer L) (l : List (DNARead L)) (hL : 2 ≤ L) : ℤ :=
  (l.map (fun Y => tInt wv Y hL)).sum

theorem window_match_le {L : ℕ} (hL : 2 ≤ L) (wv : Kmer L) (Y : DNARead L) (x : Fin 2) :
    pairsMatch (winPairs wv Y hL x) ≤ L - 1 := by
  have := pairsMatch_le_length (winPairs wv Y hL x)
  rwa [winPairs_length] at this

theorem zPos_le (L m : ℕ) (hm : m ≤ L - 1) : zPos L m ≤ 59 ^ (L - 1) := by
  unfold zPos
  split
  · exact Nat.pow_le_pow_right (by norm_num) hm
  · exact Nat.zero_le _

theorem zNeg_le (L m : ℕ) (hm : m ≤ L - 1) : zNeg L m ≤ 59 ^ (L - 1) := by
  unfold zNeg
  split
  · exact Nat.zero_le _
  · exact Nat.pow_le_pow_right (by norm_num) hm

theorem readPos_le {L : ℕ} (hL : 2 ≤ L) (wv : Kmer L) (Y : DNARead L) :
    readPos wv Y hL ≤ 2 * 59 ^ (L - 1) := by
  unfold readPos
  have h1 := zPos_le L _ (window_match_le hL wv Y 0)
  have h2 := zPos_le L _ (window_match_le hL wv Y 1)
  omega

theorem readNeg_le {L : ℕ} (hL : 2 ≤ L) (wv : Kmer L) (Y : DNARead L) :
    readNeg wv Y hL ≤ 2 * 59 ^ (L - 1) := by
  unfold readNeg
  have h1 := zNeg_le L _ (window_match_le hL wv Y 0)
  have h2 := zNeg_le L _ (window_match_le hL wv Y 1)
  omega

theorem posLSum_append {L : ℕ} (wv : Kmer L) (a b : List (DNARead L)) (hL : 2 ≤ L) :
    posLSum wv (a ++ b) hL = posLSum wv a hL + posLSum wv b hL := by
  unfold posLSum
  rw [List.map_append, List.sum_append]

theorem negLSum_append {L : ℕ} (wv : Kmer L) (a b : List (DNARead L)) (hL : 2 ≤ L) :
    negLSum wv (a ++ b) hL = negLSum wv a hL + negLSum wv b hL := by
  unfold negLSum
  rw [List.map_append, List.sum_append]

theorem posLSum_le {L : ℕ} (hL : 2 ≤ L) (wv : Kmer L) (l : List (DNARead L)) :
    posLSum wv l hL ≤ l.length * (2 * 59 ^ (L - 1)) := by
  induction l with
  | nil => simp [posLSum]
  | cons Y ys ih =>
      show readPos wv Y hL + posLSum wv ys hL ≤ (ys.length + 1) * (2 * 59 ^ (L - 1))
      calc readPos wv Y hL + posLSum wv ys hL
          ≤ 2 * 59 ^ (L - 1) + ys.length * (2 * 59 ^ (L - 1)) :=
            Nat.add_le_add (readPos_le hL wv Y) ih
        _ = (ys.length + 1) * (2 * 59 ^ (L - 1)) := by ring

theorem negLSum_le {L : ℕ} (hL : 2 ≤ L) (wv : Kmer L) (l : List (DNARead L)) :
    negLSum wv l hL ≤ l.length * (2 * 59 ^ (L - 1)) := by
  induction l with
  | nil => simp [negLSum]
  | cons Y ys ih =>
      show readNeg wv Y hL + negLSum wv ys hL ≤ (ys.length + 1) * (2 * 59 ^ (L - 1))
      calc readNeg wv Y hL + negLSum wv ys hL
          ≤ 2 * 59 ^ (L - 1) + ys.length * (2 * 59 ^ (L - 1)) :=
            Nat.add_le_add (readNeg_le hL wv Y) ih
        _ = (ys.length + 1) * (2 * 59 ^ (L - 1)) := by ring

theorem tInt_eq_readPos_sub {L : ℕ} (wv : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) :
    tInt wv Y hL = (readPos wv Y hL : ℤ) - (readNeg wv Y hL : ℤ) := by
  unfold tInt readPos readNeg
  rw [zInt_eq_pos_sub_neg, zInt_eq_pos_sub_neg]
  push_cast
  ring

theorem fhatLSum_eq {L : ℕ} (hL : 2 ≤ L) (wv : Kmer L) (l : List (DNARead L)) :
    fhatLSum wv l hL = (posLSum wv l hL : ℤ) - (negLSum wv l hL : ℤ) := by
  induction l with
  | nil => simp [fhatLSum, posLSum, negLSum]
  | cons Y ys ih =>
      have h1 : fhatLSum wv (Y :: ys) hL = tInt wv Y hL + fhatLSum wv ys hL := rfl
      have h2 : posLSum wv (Y :: ys) hL = readPos wv Y hL + posLSum wv ys hL := rfl
      have h3 : negLSum wv (Y :: ys) hL = readNeg wv Y hL + negLSum wv ys hL := rfl
      rw [h1, h2, h3, ih, tInt_eq_readPos_sub]
      push_cast
      ring

theorem fhatLSum_ofFn {L n : ℕ} (hL : 2 ≤ L) (wv : Kmer L) (rr : Fin n → DNARead L) :
    fhatLSum wv (List.ofFn rr) hL = fhatInt wv rr hL := by
  unfold fhatLSum fhatInt
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

/-! ## 7. Static facts under a run -/

/-- A run of a code that preserves the static registers and the memory keeps
`WinIn`. -/
theorem WinIn.of_preserves {w : ℕ} {c : Code} {st t : State w} {k : ℕ} {L n : ℕ}
    {g : DNARead L} {rr : Fin n → DNARead L} {rb gb : ℕ} (ctx : WinIn st L n g rr rb gb)
    (hrun : Runs c st t k)
    (hL : AssemblyP1.CleanRAMRegisterFrame.preserves rL c)
    (hOne : AssemblyP1.CleanRAMRegisterFrame.preserves rOne c)
    (hTwo : AssemblyP1.CleanRAMRegisterFrame.preserves rTwo c)
    (hC58 : AssemblyP1.CleanRAMRegisterFrame.preserves rC58 c)
    (hGb : AssemblyP1.CleanRAMRegisterFrame.preserves rGb c)
    (hmem : AssemblyP1.Noisy5BLGuardRAM6.memSafeCode c) : WinIn t L n g rr rb gb := by
  have h1 := congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun hL)
  have h2 := congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun hOne)
  have h3 := congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun hTwo)
  have h4 := congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun hC58)
  have h5 := congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun hGb)
  have hm := AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun hmem
  exact ⟨h1.trans ctx.hLr, h2.trans ctx.hOne, h3.trans ctx.hTwo, h4.trans ctx.hC58,
    h5.trans ctx.hGb, by intro ii jj; rw [hm]; exact ctx.hReads ii jj,
    by intro jj; rw [hm]; exact ctx.hGenome jj⟩

/-- The window stage preserves every register outside its written set. -/
theorem winStage_preserves {xo : ℕ} (r : Reg)
    (h : r ∉ [rXo, rM, rFp, rF, rOff, rQ, rJ, rAdr, rA, rB, rT, rK, rPar, rTmp2, rAccP, rAccN]) :
    AssemblyP1.CleanRAMRegisterFrame.preserves r (winStage xo) := by
  have h1 : AssemblyP1.CleanRAMRegisterFrame.preserves r (block (winSetup xo)) := by
    apply AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests
    rw [List.all_eq_true]
    intro ii hii
    simp only [winSetup, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [decide_eq_true_iff]
       simp only [AssemblyP1.CleanRAMRegisterFrame.preservesInstr]
       exact fun hh => h (by rw [hh]; decide))
  have h2 : AssemblyP1.CleanRAMRegisterFrame.preserves r (block winBody) := by
    apply AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests
    rw [List.all_eq_true]
    intro ii hii
    simp only [winBody, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [decide_eq_true_iff]
       simp only [AssemblyP1.CleanRAMRegisterFrame.preservesInstr]
       exact fun hh => h (by rw [hh]; decide))
  have h3 : AssemblyP1.CleanRAMRegisterFrame.preserves r (block winSplit) := by
    apply AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests
    rw [List.all_eq_true]
    intro ii hii
    simp only [winSplit, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [decide_eq_true_iff]
       simp only [AssemblyP1.CleanRAMRegisterFrame.preservesInstr]
       exact fun hh => h (by rw [hh]; decide))
  unfold winStage winLoop
  exact ⟨h1, h2, h3⟩

theorem winStage_WinIn {L n : ℕ} (st : State (width n L)) (g : DNARead L)
    (rr : Fin n → DNARead L) (rb gb xo : ℕ) (ctx : WinIn st L n g rr rb gb)
    (t : State (width n L)) (hrun : Runs (winStage xo) st t (28 * L + 7)) :
    WinIn t L n g rr rb gb :=
  WinIn.of_preserves ctx hrun
    (winStage_preserves rL (by decide))
    (winStage_preserves rOne (by decide))
    (winStage_preserves rTwo (by decide))
    (winStage_preserves rC58 (by decide))
    (winStage_preserves rGb (by decide))
    (by
      unfold winStage winLoop
      refine ⟨?_, ?_, ?_⟩
      · apply AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block
        simp [winSetup, AssemblyP1.Noisy5BLGuardRAM2.memSafe]
      · apply AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block
        simp [winBody, AssemblyP1.Noisy5BLGuardRAM2.memSafe]
      · apply AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block
        simp [winSplit, AssemblyP1.Noisy5BLGuardRAM2.memSafe])

/-! ## 8. The read loop -/

/-- The tail of one read: advance the pointer and decrement the counter. -/
def readTail : List Instr := [.bin .add rPtr rPtr rL, .bin .sub rI rI rOne]

/-- The window stage at `x = 0`. -/
def winStage0 : Code := .seq (block (winSetup 0)) (.seq winLoop (block winSplit))

/-- The window stage at `x = 1`. -/
def winStage1 : Code := .seq (block (winSetup 1)) (.seq winLoop (block winSplit))

/-- One read: the two window stages and the tail. -/
def readBody : Code := .seq winStage0 (.seq winStage1 (block readTail))

/-- Invariant of the read loop: `i` reads remain, the pointer is past the
first `n-i`, and the accumulators hold the positive and negative sums of the
processed prefix. -/
structure RdInv {w : ℕ} (st : State w) (L n : ℕ) (hL : 2 ≤ L) (g : DNARead L)
    (rr : Fin n → DNARead L) (wv : Kmer L) (rb gb p : ℕ) (i : ℕ) : Prop where
  hi : i ≤ n
  hI : regVal st rI = i
  hPtr : regVal st rPtr = rb + (n - i) * L
  hAccP : regVal st rAccP = posLSum wv ((List.ofFn rr).take (n - i)) hL
  hAccN : regVal st rAccN = negLSum wv ((List.ofFn rr).take (n - i)) hL
  hP : regVal st rP = p
  hCtx : WinIn st L n g rr rb gb

theorem readPos_two {L : ℕ} (hL : 2 ≤ L) (wv : Kmer L) (Y : DNARead L) :
    readPos wv Y hL ≤ 2 * 59 ^ (L - 1) := readPos_le hL wv Y

theorem readTail_runs {L n : ℕ} (st : State (width n L)) (i rb : ℕ)
    (hL : regVal st rL = L) (hOne : regVal st rOne = 1) (hI : regVal st rI = i)
    (hPtr : regVal st rPtr = rb) (hfit : rb + L < 2 ^ width n L) :
    ∃ t, Runs (block readTail) st t 5 ∧
      regVal t rPtr = rb + L ∧ regVal t rI = i - 1 := by
  let t0 := st
  let t1 := (Instr.bin .add rPtr rPtr rL).exec t0
  let t2 := (Instr.bin .sub rI rI rOne).exec t1
  have hrun : Runs (block readTail) st t2 5 := by
    have h := block_runs readTail st
    have he : execBlock readTail st = t2 := rfl
    rw [he] at h
    rwa [show readTail.length = 2 from rfl] at h
  have h1 : regVal t1 rPtr = rb + L := bin_add_val t0 rPtr rPtr rL _ _ hPtr hL hfit
  have hOne1 : regVal t1 rOne = 1 := by
    simp (config := { decide := true }) [t1, t0, Instr.exec, at_put_other]
    exact hOne
  have hI1 : regVal t1 rI = i := by
    simp (config := { decide := true }) [t1, t0, Instr.exec, at_put_other]
    exact hI
  have h2 : regVal t2 rI = i - 1 := bin_sub_val t1 rI rI rOne _ _ hI1 hOne1
  have hPtr2 : regVal t2 rPtr = rb + L := by
    simp (config := { decide := true }) [t2, Instr.exec, at_put_other]
    exact h1
  exact ⟨t2, hrun, hPtr2, h2⟩

set_option maxHeartbeats 800000 in
/-- **One read.**  From the invariant at `i > 0` the body runs in `56 L + 21`
steps and re-establishes it at `i - 1`. -/
theorem readBody_runs {L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L)
    (rr : Fin n → DNARead L) (wv : Kmer L) (rb gb p : ℕ)
    (fits : FhFits n L) (hGenW : gb + L ≤ 2 ^ width n L)
    (hReadW : rb + n * L + L < 2 ^ width n L)
    (hp : p < L) (hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩)
    (i : ℕ) (hi0 : 0 < i) (hin : i ≤ n)
    (inv : RdInv st L n hL g rr wv rb gb p i) :
    ∃ t, Runs readBody st t (56 * L + 21) ∧ RdInv t L n hL g rr wv rb gb p (i - 1) := by
  have hi : n - i < n := by omega
  have hPtr0 : regVal st rPtr = rb + (n - i) * L := inv.hPtr
  have hAccP0 : regVal st rAccP = posLSum wv ((List.ofFn rr).take (n - i)) hL := inv.hAccP
  have hAccN0 : regVal st rAccN = negLSum wv ((List.ofFn rr).take (n - i)) hL := inv.hAccN
  have hPle : posLSum wv ((List.ofFn rr).take (n - i)) hL ≤ (n - i) * (2 * 59 ^ (L - 1)) := by
    have := posLSum_le hL wv ((List.ofFn rr).take (n - i))
    rwa [List.length_take, List.length_ofFn, Nat.min_eq_left (by omega)] at this
  have hNle : negLSum wv ((List.ofFn rr).take (n - i)) hL ≤ (n - i) * (2 * 59 ^ (L - 1)) := by
    have := negLSum_le hL wv ((List.ofFn rr).take (n - i))
    rwa [List.length_take, List.length_ofFn, Nat.min_eq_left (by omega)] at this
  have hPW0 : regVal st rAccP + 59 ^ (L - 1) < 2 ^ width n L := by
    rw [hAccP0]
    refine lt_of_le_of_lt ?_ fits.hacc
    have h1 : (n - i) * (2 * 59 ^ (L - 1)) ≤ n * (2 * 59 ^ (L - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : 59 ^ (L - 1) ≤ 2 * 59 ^ (L - 1) := by omega
    omega
  have hNW0 : regVal st rAccN + 59 ^ (L - 1) < 2 ^ width n L := by
    rw [hAccN0]
    refine lt_of_le_of_lt ?_ fits.hacc
    have h1 : (n - i) * (2 * 59 ^ (L - 1)) ≤ n * (2 * 59 ^ (L - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : 59 ^ (L - 1) ≤ 2 * 59 ^ (L - 1) := by omega
    omega
  -- first window
  obtain ⟨t1, hrun1, hP1, hN1⟩ :=
    winStage_runs st hL g rr wv 0 0 rb gb p ⟨n - i, hi⟩ fits hGenW (le_of_lt hReadW) hp hwv rfl inv.hCtx
      hPtr0 inv.hP (regVal st rAccP) (regVal st rAccN) rfl rfl hPW0 hNW0
  have hPtr1 : regVal t1 rPtr = rb + (n - i) * L :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun1
      (winStage_preserves rPtr (by decide)))).trans hPtr0
  have hP1le : regVal t1 rAccP ≤ (n - i) * (2 * 59 ^ (L - 1)) + 59 ^ (L - 1) := by
    rw [hP1]
    have hz := zPos_le L _ (window_match_le hL wv (rr ⟨n - i, hi⟩) 0)
    omega
  have h2 : (n - i) * (2 * 59 ^ (L - 1)) + 59 ^ (L - 1) + 59 ^ (L - 1) ≤
      n * (2 * 59 ^ (L - 1)) + 2 * 59 ^ (L - 1) := by
    have h1 : (n - i) * (2 * 59 ^ (L - 1)) ≤ n * (2 * 59 ^ (L - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    calc (n - i) * (2 * 59 ^ (L - 1)) + 59 ^ (L - 1) + 59 ^ (L - 1)
        = (n - i) * (2 * 59 ^ (L - 1)) + 2 * 59 ^ (L - 1) := by ring
      _ ≤ n * (2 * 59 ^ (L - 1)) + 2 * 59 ^ (L - 1) := Nat.add_le_add_right h1 _
  have hPW1 : regVal t1 rAccP + 59 ^ (L - 1) < 2 ^ width n L := by
    refine lt_of_le_of_lt ?_ fits.hacc
    calc regVal t1 rAccP + 59 ^ (L - 1)
        ≤ ((n - i) * (2 * 59 ^ (L - 1)) + 59 ^ (L - 1)) + 59 ^ (L - 1) :=
          Nat.add_le_add_right hP1le _
      _ = (n - i) * (2 * 59 ^ (L - 1)) + 2 * 59 ^ (L - 1) := by ring
      _ ≤ n * (2 * 59 ^ (L - 1)) + 2 * 59 ^ (L - 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  have hN1le : regVal t1 rAccN ≤ (n - i) * (2 * 59 ^ (L - 1)) + 59 ^ (L - 1) := by
    rw [hN1]
    have hz := zNeg_le L _ (window_match_le hL wv (rr ⟨n - i, hi⟩) 0)
    omega
  have hNW1 : regVal t1 rAccN + 59 ^ (L - 1) < 2 ^ width n L := by
    refine lt_of_le_of_lt ?_ fits.hacc
    calc regVal t1 rAccN + 59 ^ (L - 1)
        ≤ ((n - i) * (2 * 59 ^ (L - 1)) + 59 ^ (L - 1)) + 59 ^ (L - 1) :=
          Nat.add_le_add_right hN1le _
      _ = (n - i) * (2 * 59 ^ (L - 1)) + 2 * 59 ^ (L - 1) := by ring
      _ ≤ n * (2 * 59 ^ (L - 1)) + 2 * 59 ^ (L - 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  have hP1' : regVal t1 rP = p :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun1
      (winStage_preserves rP (by decide)))).trans inv.hP
  -- second window
  obtain ⟨t2, hrun2, hP2, hN2⟩ :=
    winStage_runs t1 hL g rr wv 1 1 rb gb p ⟨n - i, hi⟩ fits hGenW (le_of_lt hReadW) hp hwv rfl
      (winStage_WinIn st g rr rb gb 0 inv.hCtx t1 hrun1) hPtr1 hP1'
      (regVal t1 rAccP) (regVal t1 rAccN) rfl rfl hPW1 hNW1
  have hPtr2 : regVal t2 rPtr = rb + (n - i) * L :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun2
      (winStage_preserves rPtr (by decide)))).trans hPtr1
  have hI2 : regVal t2 rI = i :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun2
      (winStage_preserves rI (by decide)))).trans
      ((congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun1
        (winStage_preserves rI (by decide)))).trans inv.hI)
  have ctx2 : WinIn t2 L n g rr rb gb :=
    winStage_WinIn t1 g rr rb gb 1 (winStage_WinIn st g rr rb gb 0 inv.hCtx t1 hrun1) t2 hrun2
  have hfit : regVal t2 rPtr + L < 2 ^ width n L := by
    rw [hPtr2]
    have hmul : (n - i) * L ≤ n * L := Nat.mul_le_mul_right L (by omega)
    calc rb + (n - i) * L + L = rb + ((n - i) * L + L) := by omega
      _ ≤ rb + (n * L + L) := Nat.add_le_add_left (Nat.add_le_add_right hmul L) rb
      _ = rb + n * L + L := by omega
      _ < 2 ^ width n L := hReadW
  obtain ⟨t3, htail, hPtr3, hI3⟩ :=
    readTail_runs t2 i (rb + (n - i) * L) ctx2.hLr ctx2.hOne hI2 hPtr2 (by rw [← hPtr2]; exact hfit)
  have hP2' : regVal t2 rP = p :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun2
      (winStage_preserves rP (by decide)))).trans hP1'
  have hP3 : regVal t3 rP = p :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame htail
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rP) (is := readTail) (by decide)))).trans
      hP2'
  have ctx3 : WinIn t3 L n g rr rb gb :=
    WinIn.of_preserves ctx2 htail
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rL) (is := readTail) (by decide))
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rOne) (is := readTail) (by decide))
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rTwo) (is := readTail) (by decide))
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rC58) (is := readTail) (by decide))
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rGb) (is := readTail) (by decide))
      (AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide))
  refine ⟨t3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := Runs.seq hrun1 (Runs.seq hrun2 htail)
    have hC : 1 + (28 * L + 7) + (1 + (28 * L + 7) + 5) = 56 * L + 21 := by ring
    rwa [hC] at h
  · omega
  · exact hI3
  · rw [hPtr3]
    have hk' : n - (i - 1) = n - i + 1 := by omega
    rw [hk']
    ring
  · have hAccP3 : regVal t3 rAccP = regVal t2 rAccP :=
      congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame htail
        (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rAccP) (is := readTail)
          (by decide)))
    rw [hAccP3, hP2, hP1, hAccP0]
    have hk' : n - (i - 1) = n - i + 1 := by omega
    rw [hk', AssemblyP1.Noisy5BLGuardRAM.take_succ_eq (List.ofFn rr) (by simp; omega),
      posLSum_append]
    simp [posLSum, readPos]
    ring
  · have hAccN3 : regVal t3 rAccN = regVal t2 rAccN :=
      congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame htail
        (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rAccN) (is := readTail)
          (by decide)))
    rw [hAccN3, hN2, hN1, hAccN0]
    have hk' : n - (i - 1) = n - i + 1 := by omega
    rw [hk', AssemblyP1.Noisy5BLGuardRAM.take_succ_eq (List.ofFn rr) (by simp; omega),
      negLSum_append]
    simp [negLSum, readNeg]
    ring
  · exact hP3
  · exact ctx3

/-- **The read loop.**  From the invariant at `i <= n` the loop runs in
`i (56 L + 22) + 1` steps and reaches `i = 0`. -/
theorem readLoop_runs {L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L)
    (rr : Fin n → DNARead L) (wv : Kmer L) (rb gb p : ℕ)
    (fits : FhFits n L) (hGenW : gb + L ≤ 2 ^ width n L)
    (hReadW : rb + n * L + L < 2 ^ width n L)
    (hp : p < L) (hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩)
    (i : ℕ) (hin : i ≤ n) (inv : RdInv st L n hL g rr wv rb gb p i) :
    ∃ t K, Runs (.loop rI readBody) st t K ∧ K = i * (56 * L + 22) + 1 ∧
      RdInv t L n hL g rr wv rb gb p 0 := by
  have aux : ∀ i' : ℕ, i' ≤ n → ∀ (s' : State (width n L)),
      RdInv s' L n hL g rr wv rb gb p i' →
      ∃ t K, Runs (.loop rI readBody) s' t K ∧ K = i' * (56 * L + 22) + 1 ∧
        RdInv t L n hL g rr wv rb gb p 0 := by
    intro i'
    induction i' with
    | zero =>
        intro _ s' inv'
        exact ⟨s', 1, Runs.done inv'.hI, by omega, inv'⟩
    | succ k ih =>
        intro hk s' inv'
        obtain ⟨t, hrun, invt⟩ :=
          readBody_runs s' hL g rr wv rb gb p fits hGenW hReadW hp hwv (k + 1) (by omega) hk inv'
        obtain ⟨t', K', hrest, hK', hfin⟩ := ih (by omega) t invt
        exact ⟨t', 1 + (56 * L + 21) + K', Runs.more (by
          have h : (s'.get rI).val = k + 1 := inv'.hI
          rw [h]
          omega) hrun hrest, by rw [Nat.succ_mul, hK']; ring, hfin⟩
  exact aux i hin st inv

/-- The setup of the read loop. -/
def initBlock : List Instr := [.mov rI rN, .mov rPtr rRb, .imm rAccP 0, .imm rAccN 0]

theorem initBlock_length : initBlock.length = 4 := rfl

theorem initBlock_spec {L n : ℕ} (st : State (width n L)) (rb : ℕ)
    (hN : regVal st rN = n) (hRb : regVal st rRb = rb) (h1w : 1 < 2 ^ width n L) :
    regVal (execBlock initBlock st) rI = n ∧
      regVal (execBlock initBlock st) rPtr = rb ∧
      regVal (execBlock initBlock st) rAccP = 0 ∧
      regVal (execBlock initBlock st) rAccN = 0 := by
  let t0 := st
  let t1 := (Instr.mov rI rN).exec t0
  let t2 := (Instr.mov rPtr rRb).exec t1
  let t3 := (Instr.imm rAccP 0).exec t2
  let t4 := (Instr.imm rAccN 0).exec t3
  have e : execBlock initBlock st = t4 := rfl
  have v1 : regVal t1 rI = n := by
    rw [show t1 = (Instr.mov rI rN).exec t0 from rfl, mov_val]
    exact hN
  have v2 : regVal t2 rPtr = rb := by
    rw [show t2 = (Instr.mov rPtr rRb).exec t1 from rfl, mov_val]
    rw [show t1 = (Instr.mov rI rN).exec t0 from rfl, Instr.exec,
      AssemblyP1.Noisy5BLGuardRAM.regVal_put, ite_eq_right (by decide)]
    exact hRb
  have v3 : regVal t3 rAccP = 0 := imm_val _ _ _ (by omega)
  have v4 : regVal t4 rAccN = 0 := imm_val _ _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]
    simp (config := { decide := true }) [t4, t3, t2, t1, Instr.exec, at_put_other]
    exact v1
  · rw [e]
    simp (config := { decide := true }) [t4, t3, t2, Instr.exec, at_put_other]
    exact v2
  · rw [e]
    have h : regVal t4 rAccP = regVal t3 rAccP := by
      rw [show t4 = (Instr.imm rAccN 0).exec t3 from rfl, Instr.exec,
        AssemblyP1.Noisy5BLGuardRAM.regVal_put, ite_eq_right (by decide)]
    rw [h]
    exact v3
  · exact v4

/-- The full `fhatInt` stage: setup then the read loop. -/
def fhatCode : Code := .seq (block initBlock) (.loop rI readBody)

set_option maxHeartbeats 800000 in
/-- **The `fhatInt` stage.**  From the flat input regions and the window start
the stage runs in `n (56 L + 22) + 11` steps and leaves the two accumulators
whose difference is `fhatInt w r hL`. -/
theorem fhatStage_runs {L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L)
    (rr : Fin n → DNARead L) (wv : Kmer L) (rb gb p : ℕ)
    (fits : FhFits n L) (hGenW : gb + L ≤ 2 ^ width n L)
    (hReadW : rb + n * L + L < 2 ^ width n L)
    (hp : p < L) (hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩)
    (ctx : WinIn st L n g rr rb gb) (hP : regVal st rP = p)
    (hN : regVal st rN = n) (hRb : regVal st rRb = rb) :
    ∃ t K, Runs fhatCode st t K ∧ K = n * (56 * L + 22) + 11 ∧
      ((regVal t rAccP : ℤ) - regVal t rAccN) = fhatInt wv rr hL := by
  have h1w : 1 < 2 ^ width n L := fits.hw1
  obtain ⟨hI0, hPtr0, hP0, hN0⟩ := initBlock_spec st rb hN hRb h1w
  have hctx0 : WinIn (execBlock initBlock st) L n g rr rb gb :=
    WinIn.of_preserves ctx (block_runs initBlock st)
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rL) (is := initBlock) (by decide))
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rOne) (is := initBlock) (by decide))
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rTwo) (is := initBlock) (by decide))
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rC58) (is := initBlock) (by decide))
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rGb) (is := initBlock) (by decide))
      (AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide))
  have hP' : regVal (execBlock initBlock st) rP = p := by
    have h := AssemblyP1.CleanRAMRegisterFrame.run_frame (block_runs initBlock st)
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rP) (is := initBlock) (by decide))
    exact (congrArg Fin.val h).trans hP
  have inv0 : RdInv (execBlock initBlock st) L n hL g rr wv rb gb p n :=
    ⟨by omega, hI0, by rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero]; exact hPtr0,
     by rw [Nat.sub_self]; exact (by simp [posLSum] : posLSum wv [] hL = 0) ▸ hP0,
     by rw [Nat.sub_self]; exact (by simp [negLSum] : negLSum wv [] hL = 0) ▸ hN0,
     hP', hctx0⟩
  obtain ⟨t, K1, hloop, hK1, inv1⟩ :=
    readLoop_runs (execBlock initBlock st) hL g rr wv rb gb p fits hGenW hReadW hp hwv n
      (by omega) inv0
  refine ⟨t, n * (56 * L + 22) + 11, ?_, rfl, ?_⟩
  · have h := Runs.seq (block_runs initBlock st) hloop
    have hC : 1 + (2 * initBlock.length + 1) + K1 = n * (56 * L + 22) + 11 := by
      rw [hK1, initBlock_length]
      ring
    rwa [hC] at h
  · rw [inv1.hAccP, inv1.hAccN]
    simp only [Nat.sub_zero]
    rw [List.take_of_length_le (by simp),
      ← fhatLSum_eq hL wv (List.ofFn rr), fhatLSum_ofFn hL wv rr]

/-- The `fhatInt` stage is `O(nL)` with the explicit constant: at most
`78 n L + 11`. -/
theorem fhatStage_cost_le {n L : ℕ} (hL : 2 ≤ L) {K : ℕ}
    (hK : K = n * (56 * L + 22) + 11) : K ≤ 78 * n * L + 11 := by
  rw [hK]
  have h : 56 * L + 22 ≤ 78 * L := by omega
  have h1 := Nat.mul_le_mul_left n h
  have h2 : n * (78 * L) = 78 * n * L := by ring
  omega

theorem fhFits_of_gate {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (h17 : L ≤ 17) : FhFits n L :=
  fhFits_of_gateFacts (GateFacts.of_gate hgate hL hu) hL hu h17

end AssemblyP1.Noisy5BLGuardRAM13
