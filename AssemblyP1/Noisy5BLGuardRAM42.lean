import AssemblyP1.Noisy5BLGuardRAM41
import AssemblyP1.Noisy5BLGuardRAM38
import AssemblyP1.Noisy5BLGuardQ5

/-!
# Preprocessing the derived tables of the guard, part 7: the `(Q)` table
in-program (#506 milestone 3, exactly `epsilon = 1/20`, E43)

The `(Q)` stage of the guard reads a per-group table `QTabMem` (nine words
per group: the group cardinality, the four letter sums and the four squared
letter sums of `qGroup n (GQ u) j`) from the prepared input bundle.  This
module starts building that table in-program from the reads:

* `sum_readGroup`: the group sums are sums over the consecutive read indices;
* `sumL_groupReads`/`sqL_groupReads`: the running letter sums of a group's
  reads are exactly `groupLetterSum`/`groupLetterSqSum` of `qGroup`;
* `readLoop_runs`: the read loop (`outerBody` repeated over a read list)
  accumulates the letter sums and square sums, with an exact cost
  `(16 L + 136) * full.length + 1`;
* `qCardBlock_runs`: the cardinality block of one group.

The group register setup, the per-group zeroing, the group loop and the
`QTabMem` assembly are not in this module; they remain for a later packet.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM42

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other)
open AssemblyP1.Noisy5BLGuardRAM (rN rL rI rJ rPtr rBase rCnt rTmp rA rAdr rOne rTmp2
  rOK rA2 rAdr2 rSumBase rSqBase ReadsFlat ReadsMem CntMem AccMem sumL sqL sumL_cons sqL_cons
  sumL_ofFn sqL_ofFn sumL_le sqL_le readCount_le innerCode_runs afterCode_runs
  outerBody outerCode)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_sub_val bin_mul_val
  regVal_execBlock_of_preserves mem_execBlock_of_all)
open AssemblyP1.Noisy5BLGuardRAM4 (mov_val bin_div_val)
open AssemblyP1.Noisy5BLGuardRAM14 (regVal_exec_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM16 (memVal_congr)
open AssemblyP1.Noisy5BLGuardRAM6 (QTabMem)
open AssemblyP1.Noisy5BLGuardRAM30 (LayoutW cbW qBaseW gBaseW rbW gbW bndBaseW qOff
  qOff_card qOff_sum qOff_sq)
open AssemblyP1.Noisy5BLGuardRAM38 (outerBody_runs_disj ReadsMem_frame_disj zero4
  zero4_length zero4_runs)
open AssemblyP1.Noisy5BLGuardPsi (GQ qGroup qStart qStop)
open AssemblyP1.Noisy5BLGuardQ5 (mem_qGroup qGroup_card qStart_zero qStop_eq_qStart_succ
  qStart_mono qStop_le qStart_le_qStop sum_qGroup_card)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum groupLetterSum groupLetterSqSum)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.Noisy5BLGuardCost (GateFacts Pw mul_le_pw prod_le_pw sq_le_pw
  pw_pow_lt_width const_le_pw)
open AssemblyP1.CleanRAMRegisterFrame (preserves preservesInstr preserves_block)
open AssemblyP1.ResearchQuestions (DNA DNARead)
open scoped BigOperators

/-! ## 1. Registers of the table builder -/

/-- The group index `j`. -/
abbrev rG : Reg := 20

/-- The table pointer `qbase + 9 j`. -/
abbrev rGptr : Reg := 21

/-- The groups remaining. -/
abbrev rGr : Reg := 22

/-- The number of groups `GQ u`. -/
abbrev rGt : Reg := 23

/-- The parameter `u`. -/
abbrev rU2 : Reg := 24

/-- The cardinality of the current group. -/
abbrev rCard : Reg := 25

/-! ## 2. The table entry as a predicate -/

/-- One group of the `(Q)` table: the nine words of group `j` hold the
cardinality and the four letter (squared) sums. -/
def QTabMemAt {w : ℕ} (s : State w) (base : ℕ) (n L u : ℕ) (r : Fin n → DNARead L)
    (j : Fin (GQ u)) : Prop :=
  s.mem (encode w (base + 9 * j.val)) = encode w ((qGroup n (GQ u) j.val).card) ∧
  (∀ a : DNA, s.mem (encode w (base + 9 * j.val + 1 + a.val)) =
    encode w (groupLetterSum r (qGroup n (GQ u) j.val) a)) ∧
  (∀ a : DNA, s.mem (encode w (base + 9 * j.val + 5 + a.val)) =
    encode w (groupLetterSqSum r (qGroup n (GQ u) j.val) a))

/-- `QTabMem` is the conjunction of the per-group entries. -/
theorem qTabMem_iff {w n L u : ℕ} {s : State w} {base : ℕ} {r : Fin n → DNARead L} :
    QTabMem s base n L u r ↔ ∀ j : Fin (GQ u), QTabMemAt s base n L u r j :=
  Iff.rfl

/-- A `memVal` equality is a `State.mem` equality at the encoded value. -/
theorem mem_of_memVal {w : ℕ} {s : State w} {a v : ℕ}
    (h : memVal s a = v) : s.mem (encode w a) = encode w v := by
  unfold memVal at h
  rw [← h]
  apply Fin.ext
  exact (encode_exact w _ (s.mem (encode w a)).isLt).symm

/-! ## 3. The reads of one group -/

/-- The reads of group `j`, in index order. -/
def groupReads {n L u : ℕ} (rr : Fin n → DNARead L) (j : Fin (GQ u)) : List (DNARead L) :=
  List.ofFn (fun k : Fin (qStop n (GQ u) j.val - qStart n (GQ u) j.val) =>
    rr ⟨qStart n (GQ u) j.val + k.val, by
      have h := qStop_le (n := n) (G := GQ u) (j := j.val) j.isLt
      have hk := k.isLt
      omega⟩)

theorem groupReads_length {n L u : ℕ} (rr : Fin n → DNARead L) (j : Fin (GQ u)) :
    (groupReads rr j).length = qStop n (GQ u) j.val - qStart n (GQ u) j.val := by
  unfold groupReads
  rw [List.length_ofFn]

/-- The `k`-th read of the group is the `k`-th read of the whole family. -/
theorem groupReads_get {n L u : ℕ} (rr : Fin n → DNARead L) (j : Fin (GQ u))
    {k : ℕ} (hk : k < (groupReads rr j).length) :
    (groupReads rr j).get ⟨k, hk⟩ =
      rr ⟨qStart n (GQ u) j.val + k, by
        rw [groupReads_length] at hk
        have := qStop_le (n := n) (G := GQ u) (j := j.val) j.isLt
        omega⟩ := by
  unfold groupReads
  rw [List.get_ofFn]
  exact congrArg rr (Fin.ext (by simp))

/-- The group-sum identity at the level of a general read family and an
arbitrary summand. -/
theorem sum_readGroup {n G : ℕ} (f : Fin n → ℕ) {j : ℕ} (hj : j < G) :
    (∑ k : Fin (qStop n G j - qStart n G j), f ⟨qStart n G j + k.val, by
        have h := qStop_le (n := n) (G := G) (j := j) hj
        have hk := k.isLt
        omega⟩) =
      ∑ i ∈ qGroup n G j, f i := by
  let g : ℕ → ℕ := fun k =>
    if h : qStart n G j + k < n then f ⟨qStart n G j + k, h⟩ else 0
  have hL : (∑ k : Fin (qStop n G j - qStart n G j), f ⟨qStart n G j + k.val, by
        have h := qStop_le (n := n) (G := G) (j := j) hj
        have hk := k.isLt
        omega⟩) =
      ∑ k ∈ Finset.range (qStop n G j - qStart n G j), g k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => g k) (qStop n G j - qStart n G j)]
    apply Finset.sum_congr rfl
    intro k _
    have hkn : qStart n G j + k.val < n := by
      have := k.isLt
      have := qStop_le (n := n) (G := G) (j := j) hj
      omega
    show f ⟨qStart n G j + k.val, _⟩ = g k.val
    unfold g
    rw [dite_eq_left hkn]
  rw [hL]
  have hbij := Finset.sum_bij (s := qGroup n G j) (t := Finset.range (qStop n G j - qStart n G j))
    (f := f) (g := g) (fun i _ => i.val - qStart n G j)
    (by -- map into the target
      intro i hi
      obtain ⟨h1, h2⟩ := mem_qGroup.mp hi
      exact Finset.mem_range.mpr (by omega))
    (by -- injective
      intro i hi i' hi' he
      obtain ⟨h1, _⟩ := mem_qGroup.mp hi
      obtain ⟨h1', _⟩ := mem_qGroup.mp hi'
      exact Fin.ext (by omega))
    (by -- surjective
      intro k hk
      have hk' : k < qStop n G j - qStart n G j := Finset.mem_range.mp hk
      have hlt : qStart n G j + k < qStop n G j := by
        have h := (Nat.lt_sub_iff_add_lt.mp hk')
        omega
      have hstop := qStop_le (n := n) (G := G) (j := j) hj
      refine ⟨⟨qStart n G j + k, by omega⟩,
        mem_qGroup.mpr ⟨Nat.le_add_right _ _, hlt⟩, ?_⟩
      show qStart n G j + k - qStart n G j = k
      exact Nat.add_sub_cancel_left _ _)
    (by -- the summands agree
      intro i hi
      obtain ⟨h1, h2⟩ := mem_qGroup.mp hi
      have hkn : qStart n G j + (i.val - qStart n G j) < n := by
        have := qStop_le (n := n) (G := G) (j := j) hj
        omega
      unfold g
      rw [dite_eq_left hkn]
      congr 1
      exact Fin.ext (Nat.add_sub_cancel' h1).symm)
  exact hbij.symm

/-- The running letter sums of a group's reads are the group letter sums. -/
theorem sumL_groupReads {n L u : ℕ} (rr : Fin n → DNARead L) (j : Fin (GQ u)) (a : DNA) :
    sumL (groupReads rr j) a = groupLetterSum rr (qGroup n (GQ u) j.val) a := by
  unfold groupReads
  rw [sumL_ofFn]
  unfold letterSum groupLetterSum
  exact sum_readGroup (fun i => readCount (rr i) a) j.isLt

/-- The running squared letter sums of a group's reads are the group squared
letter sums. -/
theorem sqL_groupReads {n L u : ℕ} (rr : Fin n → DNARead L) (j : Fin (GQ u)) (a : DNA) :
    sqL (groupReads rr j) a = groupLetterSqSum rr (qGroup n (GQ u) j.val) a := by
  unfold groupReads
  rw [sqL_ofFn]
  unfold letterSqSum groupLetterSqSum
  exact sum_readGroup (fun i => (readCount (rr i) a) ^ 2) j.isLt

/-! ## 4. The read loop -/

set_option maxHeartbeats 4000000 in
/-- The letter-sum accumulator plus one read's count still fits a word. -/
theorem sumL_read_fit {n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u)
    {full : List (DNARead L)} (hFullN : full.length ≤ n)
    {done : List (DNARead L)} (hDone : done.length ≤ full.length)
    (Y : DNARead L) (b : DNA) :
    sumL done b + readCount Y b < 2 ^ width n L := by
  have hLPw : L ≤ Pw n L := hF.hLP
  have h1 : sumL done b ≤ done.length * L := sumL_le done b
  have h2 : done.length * L ≤ full.length * L := Nat.mul_le_mul_right L hDone
  have h3 : full.length * L ≤ Pw n L :=
    (Nat.mul_le_mul_right L hFullN).trans hF.hnLP
  have h5 : sumL done b ≤ Pw n L := le_trans h1 (le_trans h2 h3)
  have h6 : readCount Y b ≤ Pw n L := le_trans (readCount_le Y b) hLPw
  calc sumL done b + readCount Y b ≤ Pw n L + Pw n L := Nat.add_le_add h5 h6
    _ ≤ Pw n L ^ 2 := hLa.hPP
    _ < 2 ^ width n L := hLa.hPw2W

/-- The squared letter-sum accumulator plus one read's squared count still
fits a word. -/
theorem sqL_read_fit {n L u : ℕ} (hF : GateFacts n L u)
    {full : List (DNARead L)} (hFullN : full.length ≤ n)
    {done : List (DNARead L)} (hDone : done.length ≤ full.length)
    (Y : DNARead L) (b : DNA) :
    sqL done b + (readCount Y b) ^ 2 < 2 ^ width n L := by
  have hLPw : L ≤ Pw n L := hF.hLP
  have hPw3W : Pw n L ^ 3 < 2 ^ width n L :=
    pw_pow_lt_width (n := n) (L := L) (a := 3) (by norm_num)
      (le_trans (by norm_num) hF.hW)
  have h5 : full.length * L ≤ Pw n L :=
    (Nat.mul_le_mul_right L hFullN).trans hF.hnLP
  have h2 : done.length * (L * L) ≤ Pw n L * Pw n L := by
    calc done.length * (L * L) = done.length * L * L := by ring
      _ ≤ full.length * L * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_right L hDone)
      _ ≤ Pw n L * L := Nat.mul_le_mul_right L h5
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_left _ hLPw
  have h3 : (readCount Y b) ^ 2 ≤ L * L := by
    rw [pow_two]
    exact Nat.mul_le_mul (readCount_le Y b) (readCount_le Y b)
  have h4 : L * L ≤ Pw n L * Pw n L := Nat.mul_le_mul hLPw hLPw
  have h6 : Pw n L * Pw n L + Pw n L * Pw n L ≤ Pw n L ^ 3 := by
    have h7 : 2 ≤ Pw n L := AssemblyP1.Noisy5BLGuardCost.two_le_pw hF.hW
    calc Pw n L * Pw n L + Pw n L * Pw n L = 2 * (Pw n L * Pw n L) := by ring
      _ ≤ Pw n L * (Pw n L * Pw n L) := Nat.mul_le_mul_right _ h7
      _ = Pw n L ^ 3 := by ring
  calc sqL done b + (readCount Y b) ^ 2
      ≤ Pw n L * Pw n L + Pw n L * Pw n L :=
        Nat.add_le_add (le_trans (sqL_le done b) h2) (le_trans h3 h4)
    _ ≤ Pw n L ^ 3 := h6
    _ < 2 ^ width n L := hPw3W

set_option maxHeartbeats 1200000 in
/-- **The read loop.**  From a read list `full` starting at `start` (a
`ReadsMem`), a zeroed count table at `cb` and zeroed accumulators at
`sb`/`qb`, the loop `outerBody` repeated `full.length` times runs in
`(16 L + 136) * full.length + 1` steps, accumulates exactly `sumL full` and
`sqL full`, zeroes the count table again, and changes nothing outside
`cb`, `sb` and `qb`. -/
theorem readLoop_runs {n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u)
    (s : State (width n L)) (full : List (DNARead L)) (start cb sb qb nn : ℕ)
    (hstartB : start + full.length * L + L < 2 ^ width n L)
    (hcb4 : cb + 4 ≤ 2 ^ width n L) (hsb4 : sb + 4 ≤ 2 ^ width n L)
    (hqb4 : qb + 4 ≤ 2 ^ width n L)
    (hCS : cb + 4 ≤ sb) (hCQ : cb + 4 ≤ qb) (hSQ : sb + 4 ≤ qb)
    (hdisjRead : start + full.length * L ≤ cb ∨ cb + 4 ≤ start)
    (hrbStart : rbW n L u ≤ start)
    (hFullN : full.length ≤ n) (hsbR : sb + 4 ≤ rbW n L u) (hqbR : qb + 4 ≤ rbW n L u)
    (hLr : regVal s rL = L) (hNr : regVal s rN = nn)
    (hI : regVal s rI = full.length) (hPtr : regVal s rPtr = start)
    (hCntR : regVal s rCnt = cb) (hSumB : regVal s rSumBase = sb)
    (hSqB : regVal s rSqBase = qb) (hOne : regVal s rOne = 1)
    (hCnt0 : CntMem s cb (fun _ => 0))
    (hAcc0 : AccMem s sb qb (fun _ => 0) (fun _ => 0))
    (hReads0 : ReadsMem s start full) :
    ∃ t, Runs (.loop rI outerBody) s t ((16 * L + 136) * full.length + 1) ∧
      regVal t rI = 0 ∧ regVal t rPtr = start + full.length * L ∧
      AccMem t sb qb (sumL full) (sqL full) ∧
      CntMem t cb (fun _ => 0) ∧ regVal t rOne = 1 ∧ regVal t rCnt = cb ∧
      regVal t rSumBase = sb ∧ regVal t rSqBase = qb ∧ regVal t rL = L ∧
      regVal t rN = nn ∧
      (∀ x : Word (width n L), (∀ b : DNA, x ≠ encode _ (cb + b.val)) →
        (∀ b : DNA, x ≠ encode _ (sb + b.val)) →
        (∀ b : DNA, x ≠ encode _ (qb + b.val)) → t.mem x = s.mem x) := by
  have hW35 : 35 ≤ AssemblyP1.CleanScoreWidth.W n L := hF.hW
  have hPwW : Pw n L < 2 ^ width n L := hLa.hPwW
  have hPP : Pw n L + Pw n L ≤ Pw n L ^ 2 := hLa.hPP
  have hPw2W : Pw n L ^ 2 < 2 ^ width n L := hLa.hPw2W
  have hPw3W : Pw n L ^ 3 < 2 ^ width n L :=
    pw_pow_lt_width (n := n) (L := L) (a := 3) (by norm_num)
      (le_trans (by norm_num) hF.hW)
  have hLPw : L ≤ Pw n L := hF.hLP
  have hTwoPw : 2 ≤ Pw n L := by
    have := AssemblyP1.Noisy5BLGuardCost.two_le_pw hW35
    exact this
  have hLTW : L < 2 ^ width n L := hLa.hLW
  have h4W : 4 < 2 ^ width n L := by
    have h1 : 4 < 2 ^ 128 := by norm_num
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num)
      (AssemblyP1.Noisy5BLGuardRAM15.width_ge_128 n L))
  have hLLW : L * L < 2 ^ width n L := by
    have h1 : L * L ≤ Pw n L ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul hLPw hLPw
    exact lt_of_le_of_lt h1 hPw2W
  have hDisjS : start + full.length * L ≤ sb ∨ sb + 4 ≤ start := by
    right; omega
  have hDisjQ : start + full.length * L ≤ qb ∨ qb + 4 ≤ start := by
    right; omega
  -- the main induction over the read list
  have aux : ∀ (st0 : State (width n L)) (rs done : List (DNARead L)) (s : State (width n L)),
      done ++ rs = full → regVal s rI = rs.length →
      regVal s rPtr = start + done.length * L →
      regVal s rCnt = cb → regVal s rSumBase = sb → regVal s rSqBase = qb →
      regVal s rL = L → regVal s rN = nn → regVal s rOne = 1 →
      CntMem s cb (fun _ => 0) →
      AccMem s sb qb (fun a => sumL done a) (fun a => sqL done a) →
      ReadsMem s (start + done.length * L) rs →
      (∀ x : Word (width n L), (∀ b : DNA, x ≠ encode _ (cb + b.val)) →
        (∀ b : DNA, x ≠ encode _ (sb + b.val)) →
        (∀ b : DNA, x ≠ encode _ (qb + b.val)) → s.mem x = st0.mem x) →
      ∃ t, Runs (.loop rI outerBody) s t ((16 * L + 136) * rs.length + 1) ∧
        regVal t rI = 0 ∧ regVal t rPtr = start + done.length * L + rs.length * L ∧
        AccMem t sb qb (fun a => sumL (done ++ rs) a) (fun a => sqL (done ++ rs) a) ∧
        CntMem t cb (fun _ => 0) ∧ regVal t rOne = 1 ∧ regVal t rCnt = cb ∧
        regVal t rSumBase = sb ∧ regVal t rSqBase = qb ∧ regVal t rL = L ∧
        regVal t rN = nn ∧
        (∀ x : Word (width n L), (∀ b : DNA, x ≠ encode _ (cb + b.val)) →
          (∀ b : DNA, x ≠ encode _ (sb + b.val)) →
          (∀ b : DNA, x ≠ encode _ (qb + b.val)) → t.mem x = st0.mem x) := by
    intro st0 rs
    induction rs with
    | nil =>
        intro done s hdone hI hPtr hCntR hSumB hSqB hLr hNr hOne hCnt0 hAcc _hReads hfr
        have hdone' : done = full := by simpa using hdone
        rw [List.append_nil]
        exact ⟨s, Runs.done hI, hI, by rw [hPtr, hdone']; simp, hAcc, hCnt0, hOne,
          hCntR, hSumB, hSqB, hLr, hNr, hfr⟩
    | cons Y rs ih =>
        intro done s hdone hI hPtr hCntR hSumB hSqB hLr hNr hOne hCnt0 hAcc hReads hfr
        obtain ⟨hYwords, hRest⟩ := hReads
        have hlen : done.length + (Y :: rs).length = full.length := by
          have h := congrArg List.length hdone
          simpa using h
        have hdn : done.length + 1 ≤ full.length := by
          have h := hlen
          simp only [List.length_cons] at h
          omega
        have hstartL : start + done.length * L + L ≤ cb ∨ cb + 4 ≤ start + done.length * L := by
          rcases hdisjRead with h | h
          · left
            have h1 : (done.length + 1) * L ≤ full.length * L := Nat.mul_le_mul_right L hdn
            have h2 : start + done.length * L + L = start + (done.length + 1) * L := by ring
            omega
          · right
            omega
        have hstart : start + done.length * L + L < 2 ^ width n L := by
          have h1 : (done.length + 1) * L ≤ full.length * L := Nat.mul_le_mul_right L hdn
          have h2 : start + done.length * L + L = start + (done.length + 1) * L := by ring
          omega
        have hcsB : ∀ b : DNA, sumL done b + readCount Y b < 2 ^ width n L := fun b =>
          sumL_read_fit hF hLa hFullN (by omega) Y b
        have hqsB : ∀ b : DNA, sqL done b + (readCount Y b) ^ 2 < 2 ^ width n L := fun b =>
          sqL_read_fit hF hFullN (by omega) Y b
        obtain ⟨t1, hOuter, hI1, hPtr1, hAcc1, hCnt1, hOne1, hCntR1, hSumB1, hSqB1,
            hL1, hN1, hFrame1⟩ :=
          outerBody_runs_disj s Y (start + done.length * L) cb sb qb (Y :: rs).length nn
            (fun a => sumL done a) (fun a => sqL done a)
            hLTW hstart hstartL hcb4 hsb4 hqb4 hCS hCQ hSQ hLr hNr hPtr hI hCntR hSumB
            hSqB hOne hCnt0 hAcc hYwords hcsB hqsB hLLW h4W
        have hAcc1' : AccMem t1 sb qb
            (fun a => sumL (done ++ [Y]) a) (fun a => sqL (done ++ [Y]) a) := by
          obtain ⟨hA1, hA2⟩ := hAcc1
          refine ⟨fun b => ?_, fun b => ?_⟩
          · rw [hA1 b]
            congr 1
            simp [sumL]
          · rw [hA2 b]
            congr 1
            simp [sqL]
        have hRest1 : ReadsMem t1 (start + (done ++ [Y]).length * L) rs := by
          have hlen2 : start + (done ++ [Y]).length * L = start + done.length * L + L := by
            simp
            ring
          rw [hlen2]
          have hstartEq : (start + done.length * L + L) + rs.length * L = start + full.length * L := by
            have h2 : done.length + rs.length + 1 = full.length := by
              have h := hlen
              simp only [List.length_cons] at h
              omega
            calc (start + done.length * L + L) + rs.length * L
                = start + (done.length + rs.length + 1) * L := by ring
              _ = start + full.length * L := by rw [h2]
          have key : ∀ k : ℕ, (start + full.length * L ≤ k ∨ k + 4 ≤ start) →
              ((start + done.length * L + L) + rs.length * L ≤ k ∨
                k + 4 ≤ start + done.length * L + L) := by
            intro k hk
            rw [hstartEq]
            rcases hk with h | h
            · left; exact h
            · right; omega
          exact ReadsMem_frame_disj hFrame1
            (fun b => by have := b.isLt; omega) (fun b => by have := b.isLt; omega)
            (fun b => by have := b.isLt; omega)
            (key cb hdisjRead) (key sb hDisjS) (key qb hDisjQ)
            (by rw [hstartEq]; omega) hRest
        have hI1' : regVal t1 rI = rs.length := by
          rw [hI1]
          simp
        have hPtr1' : regVal t1 rPtr = start + (done ++ [Y]).length * L := by
          rw [hPtr1]
          simp
          ring
        have hfr1 : ∀ x : Word (width n L), (∀ b : DNA, x ≠ encode _ (cb + b.val)) →
            (∀ b : DNA, x ≠ encode _ (sb + b.val)) →
            (∀ b : DNA, x ≠ encode _ (qb + b.val)) → t1.mem x = st0.mem x := by
          intro x hc hs hq
          rw [hFrame1 x hc hs hq]
          exact hfr x hc hs hq
        obtain ⟨t2, hRest2, hI2, hPtr2, hAcc2, hCnt2, hOne2, hCntR2, hSumB2, hSqB2,
            hL2, hN2, hfr2⟩ :=
          ih (done ++ [Y]) t1 (by rw [List.append_assoc]; exact hdone) hI1' hPtr1'
            hCntR1 hSumB1 hSqB1 hL1 hN1 hOne1 hCnt1 hAcc1' hRest1 hfr1
        have hne : regVal s rI ≠ 0 := by
          rw [hI]
          simp
        have hm0 : Runs (.loop rI outerBody) s t2
            (1 + (16 * L + 135) + ((16 * L + 136) * rs.length + 1)) :=
          Runs.more hne hOuter hRest2
        have hm : Runs (.loop rI outerBody) s t2 ((16 * L + 136) * (Y :: rs).length + 1) := by
          have hcost : (1 + (16 * L + 135) + ((16 * L + 136) * rs.length + 1)) =
              (16 * L + 136) * (Y :: rs).length + 1 := by
            simp only [List.length_cons]
            ring
          rwa [hcost] at hm0
        refine ⟨t2, hm, hI2, ?_, ?_, hCnt2, hOne2, hCntR2, hSumB2, hSqB2, hL2, hN2,
          hfr2⟩
        · rw [hPtr2]
          simp only [List.length_append, List.length_cons, List.length_nil]
          ring
        · simpa only [List.append_assoc, List.singleton_append] using hAcc2
  have hAccInit : AccMem s sb qb
      (fun a => sumL ([] : List (DNARead L)) a) (fun a => sqL ([] : List (DNARead L)) a) := by
    simpa [sumL, sqL] using hAcc0
  obtain ⟨t1, hloop, hI1, hPtr1, hAcc1, hCnt1, hOne1, hCntR1, hSumB1, hSqB1, hL1, hN1,
      hfr1⟩ :=
    aux s full [] s (by simp) hI (by simpa using hPtr) hCntR hSumB hSqB hLr hNr hOne hCnt0 hAccInit
      (by simpa using hReads0) (fun _ _ _ _ => rfl)
  refine ⟨t1, hloop, hI1, ?_, ?_, hCnt1, hOne1, hCntR1, hSumB1, hSqB1, hL1, hN1, hfr1⟩
  · rw [hPtr1]; simp
  · simpa using hAcc1


/-! ## 5. The group body -/

/-- The cardinality computation: `rCard = qStop - qStart = |qGroup j|`,
with `rTmp = qStart` and `rTmp2 = qStop` left behind. -/
def qCardBlock : List Instr :=
  [.mov rTmp rG,
   .bin .add rTmp2 rTmp rOne,
   .bin .mul rTmp rTmp rN,
   .bin .mul rTmp2 rTmp2 rN,
   .bin .div rTmp rTmp rGt,
   .bin .div rTmp2 rTmp2 rGt,
   .bin .sub rCard rTmp2 rTmp]

theorem qCardBlock_length : qCardBlock.length = 7 := rfl

/-- **The cardinality block.**  From `rG = j`, `rGt = GQ u`, `rN = n` and
`rOne = 1` (`j < GQ u`), the block runs in `15` steps and leaves the group
cardinality in `rCard`, `qStart` in `rTmp` and `qStop` in `rTmp2`. -/
theorem qCardBlock_runs {n L u : ℕ} (hF : GateFacts n L u) (_hLa : LayoutW n L u)
    (s : State (width n L)) (j : ℕ) (hj : j < GQ u)
    (hG : regVal s rG = j) (hOne : regVal s rOne = 1)
    (hGt : regVal s rGt = GQ u) (hN : regVal s rN = n) :
    ∃ t, Runs (block qCardBlock) s t 15 ∧
      regVal t rCard = (qGroup n (GQ u) j).card ∧
      regVal t rTmp = qStart n (GQ u) j ∧ regVal t rTmp2 = qStop n (GQ u) j := by
  have hFQ := AssemblyP1.Noisy5BLGuardRAM5.qFits_of_gateFacts hF
  have hGQ2 : GQ u ≤ Pw n L ^ 2 := AssemblyP1.Noisy5BLGuardRAM6.GQ_le_pw2 hFQ
  have hGpos : 0 < GQ u := AssemblyP1.Noisy5BLGuardPsi.GQ_pos u
  have hjn : j * n < 2 ^ width n L := by
    have h1 : j ≤ GQ u := by omega
    have h2 : j * n ≤ Pw n L ^ 2 * Pw n L :=
      Nat.mul_le_mul (le_trans h1 hGQ2) hF.hnP
    have h3 : Pw n L ^ 2 * Pw n L = Pw n L ^ 3 := by ring
    rw [h3] at h2
    exact lt_of_le_of_lt h2 (hFQ.hlt 3 (by norm_num))
  have hjn' : (j + 1) * n < 2 ^ width n L := by
    have h1 : j + 1 ≤ GQ u := by omega
    have h2 : (j + 1) * n ≤ Pw n L ^ 2 * Pw n L :=
      Nat.mul_le_mul (le_trans h1 hGQ2) hF.hnP
    have h3 : Pw n L ^ 2 * Pw n L = Pw n L ^ 3 := by ring
    rw [h3] at h2
    exact lt_of_le_of_lt h2 (hFQ.hlt 3 (by norm_num))
  let a0 := (Instr.mov rTmp rG).exec s
  let a1 := (Instr.bin .add rTmp2 rTmp rOne).exec a0
  let a2 := (Instr.bin .mul rTmp rTmp rN).exec a1
  let a3 := (Instr.bin .mul rTmp2 rTmp2 rN).exec a2
  let a4 := (Instr.bin .div rTmp rTmp rGt).exec a3
  let a5 := (Instr.bin .div rTmp2 rTmp2 rGt).exec a4
  let a6 := (Instr.bin .sub rCard rTmp2 rTmp).exec a5
  have hrun : Runs (block qCardBlock) s a6 15 := by
    have h := block_runs qCardBlock s
    have he : execBlock qCardBlock s = a6 := rfl
    rw [he, qCardBlock_length] at h
    exact h
  have hjw : j + 1 < 2 ^ width n L :=
    lt_of_le_of_lt (le_trans (by omega) hGQ2) (hFQ.hlt 2 (by norm_num))
  have p0 : regVal a0 rTmp = j := mov_val s rTmp rG ▸ hG
  have p0One : regVal a0 rOne = 1 :=
    (at_put_other s rTmp rOne (s.get rG) (by decide)).trans hOne
  have p0Gt : regVal a0 rGt = GQ u :=
    (at_put_other s rTmp rGt (s.get rG) (by decide)).trans hGt
  have p0N : regVal a0 rN = n :=
    (at_put_other s rTmp rN (s.get rG) (by decide)).trans hN
  have p1 : regVal a1 rTmp2 = j + 1 :=
    bin_add_val a0 rTmp2 rTmp rOne j 1 p0 p0One hjw
  have p1Tmp : regVal a1 rTmp = j :=
    (at_put_other a0 rTmp2 rTmp (a0.get rOne) (by decide)).trans p0
  have p1Gt : regVal a1 rGt = GQ u :=
    (at_put_other a0 rTmp2 rGt (a0.get rOne) (by decide)).trans p0Gt
  have p1N : regVal a1 rN = n :=
    (at_put_other a0 rTmp2 rN (a0.get rOne) (by decide)).trans p0N
  have p2 : regVal a2 rTmp = j * n := bin_mul_val a1 rTmp rTmp rN j n p1Tmp p1N hjn
  have p2Tmp2 : regVal a2 rTmp2 = j + 1 :=
    (at_put_other a1 rTmp rTmp2 (a1.get rN) (by decide)).trans p1
  have p2Gt : regVal a2 rGt = GQ u :=
    (at_put_other a1 rTmp rGt (a1.get rN) (by decide)).trans p1Gt
  have p3 : regVal a3 rTmp2 = (j + 1) * n := bin_mul_val a2 rTmp2 rTmp2 rN (j + 1) n p2Tmp2 p1N hjn'
  have p3Tmp : regVal a3 rTmp = j * n :=
    (at_put_other a2 rTmp2 rTmp (a2.get rN) (by decide)).trans p2
  have p3Gt : regVal a3 rGt = GQ u :=
    (at_put_other a2 rTmp2 rGt (a2.get rN) (by decide)).trans p2Gt
  have p4 : regVal a4 rTmp = qStart n (GQ u) j := by
    have h := bin_div_val a3 rTmp rTmp rGt (j * n) (GQ u) p3Tmp p3Gt
    simpa [qStart] using h
  have p4Tmp2 : regVal a4 rTmp2 = (j + 1) * n :=
    (at_put_other a3 rTmp rTmp2 (a3.get rGt) (by decide)).trans p3
  have p4Gt : regVal a4 rGt = GQ u :=
    (at_put_other a3 rTmp rGt (a3.get rGt) (by decide)).trans p3Gt
  have p5 : regVal a5 rTmp2 = qStop n (GQ u) j := by
    have h := bin_div_val a4 rTmp2 rTmp2 rGt ((j + 1) * n) (GQ u) p4Tmp2 p4Gt
    simpa [qStop] using h
  have p5Tmp : regVal a5 rTmp = qStart n (GQ u) j :=
    (at_put_other a4 rTmp2 rTmp (a4.get rGt) (by decide)).trans p4
  have p6 : regVal a6 rCard = qStop n (GQ u) j - qStart n (GQ u) j :=
    bin_sub_val a5 rCard rTmp2 rTmp (qStop n (GQ u) j) (qStart n (GQ u) j) p5 p5Tmp
  refine ⟨a6, hrun, ?_, ?_, ?_⟩
  · rw [p6, qGroup_card hj]
  · exact (regVal_execBlock_of_preserves [Instr.bin .sub rCard rTmp2 rTmp] a5 rTmp (by decide)).trans p5Tmp
  · exact (regVal_execBlock_of_preserves [Instr.bin .sub rCard rTmp2 rTmp] a5 rTmp2 (by decide)).trans p5


end AssemblyP1.Noisy5BLGuardRAM42
