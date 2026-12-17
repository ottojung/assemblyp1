import AssemblyP1.Noisy5BLGuardRAM8

/-!
# Operational word-RAM refinement of the guard's `(BND)` stage, the lag scan
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM8.lean` refined the `xiSum` half of the `(BND)`
table build.  This module refines the `lagCount` half for one coordinate: the
cyclic lag pair count

`lagCount hL g t aa bb = (Finset.univ.filter (fun i : Fin L =>
  g i = aa ∧ g (cycIdx L hL (i.val + t)) = bb)).card`

of the candidate, computed from the flat genome region by a fixed program.

The genome region is `GenomeFlat st gb g`: letter `j` of `g` is the word at
address `gb + j`.  The scan walks `p = 0, 1, ..., L-1`, keeps
`q = (p + t) % L` (one `mod` per position), compares `g p` with `aa` and
`g q` with `bb`, and adds the product of the two indicators to a counter.
-/

set_option autoImplicit false

open scoped BigOperators

namespace AssemblyP1.Noisy5BLGuardRAM9

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  bin_lt_val bin_eq_val AgreeExcept regVal_execBlock_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM5 (regVal_carry')
open AssemblyP1.Noisy5BLGuardRAM6 (agree_trans)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (regVal_of_preserves take_succ_eq ReadsFlat regVal_put)
open AssemblyP1.Noisy5BLGuardRAM7 (rT)
open AssemblyP1.Noisy5BLGuardRAM8
open AssemblyP1.ResearchQuestions
open AssemblyP1.Noisy5BLGuardCore (cycIdx)
open AssemblyP1.Noisy5BLGuardExact (lagCount)

/-! ## 1. The flat genome region -/

/-- Genome memory: letter `j` of `g` is the word at address `gb + j`. -/
def GenomeFlat {w L : ℕ} (st : State w) (gb : ℕ) (g : DNARead L) : Prop :=
  ∀ j : Fin L, st.mem (encode w (gb + j.val)) = encode w (g j).val

/-! ## 2. The position predicate as a range sum -/

/-- The value form of the lag predicate at position `i`: `g i = aa` and
`g ((i+t) mod L) = bb`, compared by word values. -/
abbrev lagP {L : ℕ} (hL : 0 < L) (g : DNARead L) (aa bb : DNA) (t i : ℕ) : Prop :=
  (g ⟨i % L, Nat.mod_lt _ hL⟩).val = aa.val ∧
    (g (cycIdx L hL (i % L + t))).val = bb.val

/-- The prefix count: the number of lag pairs among the first `k` positions. -/
def lagPref {L : ℕ} (hL : 0 < L) (g : DNARead L) (aa bb : DNA) (t k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if lagP hL g aa bb t i then 1 else 0

theorem lagPref_succ {L : ℕ} (hL : 0 < L) (g : DNARead L) (aa bb : DNA) (t k : ℕ) :
    lagPref hL g aa bb t (k + 1) =
      lagPref hL g aa bb t k + (if lagP hL g aa bb t k then 1 else 0) := by
  rw [lagPref, Finset.sum_range_succ, lagPref]

theorem lagPref_le {L : ℕ} (hL : 0 < L) (g : DNARead L) (aa bb : DNA) (t k : ℕ) :
    lagPref hL g aa bb t k ≤ k := by
  unfold lagPref
  calc (∑ i ∈ Finset.range k, if lagP hL g aa bb t i then 1 else 0)
      ≤ ∑ _i ∈ Finset.range k, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        split <;> omega
    _ = k := by simp

/-- At `k < L` the value form is the `Fin` form used by `lagCount`. -/
theorem lagP_eq {L : ℕ} (hL : 0 < L) (g : DNARead L) (aa bb : DNA) (t k : ℕ) (hk : k < L) :
    lagP hL g aa bb t k ↔ g ⟨k, hk⟩ = aa ∧ g (cycIdx L hL (k + t)) = bb := by
  unfold lagP
  simp only [Nat.mod_eq_of_lt hk]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Fin.ext h1, Fin.ext h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩

/-- The full prefix count is `lagCount`. -/
theorem lagPref_eq_lagCount {L : ℕ} (hL : 0 < L) (g : DNARead L) (aa bb : DNA) (t : ℕ) :
    lagPref hL g aa bb t L = lagCount hL g t aa bb := by
  unfold lagPref lagCount
  rw [Finset.card_filter]
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dite_eq_left (Finset.mem_range.mp hi)]
  congr 1
  exact propext (lagP_eq hL g aa bb t i (Finset.mem_range.mp hi))

/-- A value-form indicator is a `Fin`-form indicator. -/
theorem ind_val_eq {L : ℕ} (hL : 0 < L) (g : DNARead L) (aa bb : DNA) (t k : ℕ) (hk : k < L) :
    (if (g ⟨k, hk⟩).val = aa.val then 1 else 0) *
        (if (g (cycIdx L hL (k + t))).val = bb.val then 1 else 0) =
      (if lagP hL g aa bb t k then 1 else 0) := by
  have h := lagP_eq hL g aa bb t k hk
  by_cases h1 : (g ⟨k, hk⟩).val = aa.val <;>
    by_cases h2 : (g (cycIdx L hL (k + t))).val = bb.val
  · have hp : lagP hL g aa bb t k := h.mpr ⟨Fin.ext h1, Fin.ext h2⟩
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hp, one_mul]
  · have hp : ¬ lagP hL g aa bb t k := fun hh => h2 (congrArg Fin.val (h.mp hh).2)
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hp, mul_zero]
  · have hp : ¬ lagP hL g aa bb t k := fun hh => h1 (congrArg Fin.val (h.mp hh).1)
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hp, zero_mul]
  · have hp : ¬ lagP hL g aa bb t k := fun hh => h1 (congrArg Fin.val (h.mp hh).1)
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hp, mul_zero]

/-! ## 3. The scan program -/

/-! Registers reused by the lag scan: `rT` is `t = s+1` (q17's register
5, q18's `rI`), and the walk uses `rP`, `rQ`, `rJ`, `rCnt`, `rGb`, `rAdr`. -/

/-- Read `g p` and `g q`, compare them with `aa` and `bb`, and multiply the
two indicators. -/
def lagInd : List Instr :=
  [.bin .add rAdr rGb rP,
   .load rTmp rAdr,
   .bin .eq rT1 rTmp rA,
   .bin .add rAdr rGb rQ,
   .load rTmp2 rAdr,
   .bin .eq rT2 rTmp2 rB,
   .bin .mul rC rT1 rT2]

/-- Add the pair indicator to the counter, advance `p`, recompute
`q = (p + t) % L` and decrement the remaining-position counter. -/
def lagInc : List Instr :=
  [.bin .add rCnt rCnt rC,
   .bin .add rP rP rOne,
   .bin .add rTmp rP rT,
   .bin .mod rQ rTmp rL,
   .bin .sub rJ rJ rOne]

/-- One genome position. -/
def lagBody : Code := .seq (block lagInd) (block lagInc)

/-- The genome scan. -/
def lagLoop : Code := .loop rJ lagBody

/-- The `mod` instruction is exactly remainder. -/
theorem bin_mod_val {w : ℕ} (s : State w) (d a b : Reg) (x y : ℕ)
    (ha : regVal s a = x) (hb : regVal s b = y) :
    regVal ((Instr.bin .mod d a b).exec s) d = x % y := by
  have h1 : regVal ((Instr.bin .mod d a b).exec s) d =
      (Bin.mod.eval (s.get a) (s.get b)).val := at_put_same s d _
  rw [h1]
  show (CleanRAMArithmetic.mod (s.get a) (s.get b)).val = _
  rw [mod_exact]
  change regVal s a % regVal s b = _
  rw [ha, hb]

set_option maxHeartbeats 400000 in
/-- **The read pair at one position.**  From the genome region, the walk
position `p = k` and the lag index `q = (k+t) % L`, the seven-instruction
block leaves the two indicators and their product. -/
theorem lagInd_runs {w L : ℕ} (st : State w) (g : DNARead L) (gb k t : ℕ)
    (aa bb : DNA) (hL0 : 0 < L) (hk : k < L) (haddr : gb + L ≤ 2 ^ w) (hw4 : 4 ≤ 2 ^ w)
    (hL : regVal st rL = L) (hGb : regVal st rGb = gb)
    (hA : regVal st rA = aa.val) (hB : regVal st rB = bb.val)
    (hP : regVal st rP = k) (hQ : regVal st rQ = (k + t) % L)
    (hGenome : GenomeFlat st gb g) :
    Runs (block lagInd) st (execBlock lagInd st) 15 ∧
      regVal (execBlock lagInd st) rT1 = (if (g ⟨k, hk⟩).val = aa.val then 1 else 0) ∧
      regVal (execBlock lagInd st) rT2 =
        (if (g (cycIdx L hL0 (k + t))).val = bb.val then 1 else 0) ∧
      regVal (execBlock lagInd st) rC =
        (if (g ⟨k, hk⟩).val = aa.val then 1 else 0) *
          (if (g (cycIdx L hL0 (k + t))).val = bb.val then 1 else 0) := by
  have hw1 : 1 < 2 ^ w := by omega
  have hq : (k + t) % L < L := Nat.mod_lt _ hL0
  have hletter0 : (g ⟨k, hk⟩).val < 2 ^ w := by
    have := (g ⟨k, hk⟩).isLt; omega
  have hletter1 : (g (cycIdx L hL0 (k + t))).val < 2 ^ w := by
    have := (g (cycIdx L hL0 (k + t))).isLt; omega
  have hm0 : st.mem (encode w (gb + k)) = encode w (g ⟨k, hk⟩).val := by
    simpa using hGenome ⟨k, hk⟩
  have hm1 : st.mem (encode w (gb + (k + t) % L)) =
      encode w (g (cycIdx L hL0 (k + t))).val := by
    have h := hGenome (cycIdx L hL0 (k + t))
    have hv : (cycIdx L hL0 (k + t)).val = (k + t) % L := rfl
    rwa [hv] at h
  let b0 := st
  let b1 := (Instr.bin .add rAdr rGb rP).exec b0
  let b2 := (Instr.load rTmp rAdr).exec b1
  let b3 := (Instr.bin .eq rT1 rTmp rA).exec b2
  let b4 := (Instr.bin .add rAdr rGb rQ).exec b3
  let b5 := (Instr.load rTmp2 rAdr).exec b4
  let b6 := (Instr.bin .eq rT2 rTmp2 rB).exec b5
  let b7 := (Instr.bin .mul rC rT1 rT2).exec b6
  have hrun : Runs (block lagInd) st b7 15 := by
    have h := block_runs lagInd st
    have he : execBlock lagInd st = b7 := rfl
    rw [he] at h
    rwa [show lagInd.length = 7 from rfl] at h
  have hfit0 : gb + k < 2 ^ w := by omega
  have hfit1 : gb + (k + t) % L < 2 ^ w := by omega
  have p1Adr : regVal b1 rAdr = gb + k :=
    bin_add_val b0 rAdr rGb rP _ _ hGb hP hfit0
  have p2Tmp : regVal b2 rTmp = (g ⟨k, hk⟩).val :=
    load_val b1 rTmp rAdr _ _ p1Adr hm0 hletter0
  have p2A : regVal b2 rA = aa.val :=
    carry (is := lagInd) (j := 0) (k := 2) hA (by omega) (by decide)
  have p3T1 : regVal b3 rT1 = (if (g ⟨k, hk⟩).val = aa.val then 1 else 0) :=
    bin_eq_val b2 rT1 rTmp rA _ _ p2Tmp p2A hw1
  have p3Gb : regVal b3 rGb = gb :=
    carry (is := lagInd) (j := 0) (k := 3) hGb (by omega) (by decide)
  have p3P : regVal b3 rP = k :=
    carry (is := lagInd) (j := 0) (k := 3) hP (by omega) (by decide)
  have p4Adr : regVal b4 rAdr = gb + (k + t) % L :=
    bin_add_val b3 rAdr rGb rQ _ _ p3Gb hQ hfit1
  have p5Tmp2 : regVal b5 rTmp2 = (g (cycIdx L hL0 (k + t))).val :=
    load_val b4 rTmp2 rAdr _ _ p4Adr hm1 hletter1
  have p5B : regVal b5 rB = bb.val :=
    carry (is := lagInd) (j := 0) (k := 5) hB (by omega) (by decide)
  have p6T2 : regVal b6 rT2 =
      (if (g (cycIdx L hL0 (k + t))).val = bb.val then 1 else 0) :=
    bin_eq_val b5 rT2 rTmp2 rB _ _ p5Tmp2 p5B hw1
  have p6T1 : regVal b6 rT1 = (if (g ⟨k, hk⟩).val = aa.val then 1 else 0) :=
    carry (is := lagInd) (j := 3) (k := 6) p3T1 (by omega) (by decide)
  have p7C : regVal b7 rC =
      (if (g ⟨k, hk⟩).val = aa.val then 1 else 0) *
        (if (g (cycIdx L hL0 (k + t))).val = bb.val then 1 else 0) :=
    bin_mul_val b6 rC rT1 rT2 _ _ p6T1 p6T2 (ind_mul_lt _ _ hw1)
  exact ⟨hrun, p3T1, p6T2, p7C⟩

set_option maxHeartbeats 400000 in
/-- **The counter update at one position.**  From the pair indicator `cm ≤ 1`
and a counter `c ≤ k`, the five-instruction block adds the indicator,
advances `p`, recomputes `q = (p+t) % L` and decrements the remaining count. -/
theorem lagInc_runs {w : ℕ} (st : State w) (L k t c cm : ℕ)
    (hL : regVal st rL = L) (hOne : regVal st rOne = 1)
    (hP : regVal st rP = k) (hT : regVal st rT = t)
    (hJ : regVal st rJ = L - k) (hk : k < L)
    (hCnt : regVal st rCnt = c) (hC : regVal st rC = cm)
    (hc : c ≤ k) (hcm : cm ≤ 1) (ht : t ≤ L)
    (hLw : L < 2 ^ w) (h2w : 2 * L < 2 ^ w) :
    Runs (block lagInc) st (execBlock lagInc st) 11 ∧
      regVal (execBlock lagInc st) rCnt = c + cm ∧
      regVal (execBlock lagInc st) rP = k + 1 ∧
      regVal (execBlock lagInc st) rQ = (k + 1 + t) % L ∧
      regVal (execBlock lagInc st) rJ = L - (k + 1) := by
  let b0 := st
  let b1 := (Instr.bin .add rCnt rCnt rC).exec b0
  let b2 := (Instr.bin .add rP rP rOne).exec b1
  let b3 := (Instr.bin .add rTmp rP rT).exec b2
  let b4 := (Instr.bin .mod rQ rTmp rL).exec b3
  let b5 := (Instr.bin .sub rJ rJ rOne).exec b4
  have hrun : Runs (block lagInc) st b5 11 := by
    have h := block_runs lagInc st
    have he : execBlock lagInc st = b5 := rfl
    rw [he] at h
    rwa [show lagInc.length = 5 from rfl] at h
  have h1Cnt : regVal b1 rCnt = c + cm :=
    bin_add_val b0 rCnt rCnt rC _ _ hCnt hC (by omega)
  have h1P : regVal b1 rP = k :=
    carry (is := lagInc) (j := 0) (k := 1) hP (by omega) (by decide)
  have h1T : regVal b1 rT = t :=
    carry (is := lagInc) (j := 0) (k := 1) hT (by omega) (by decide)
  have h1One : regVal b1 rOne = 1 :=
    carry (is := lagInc) (j := 0) (k := 1) hOne (by omega) (by decide)
  have h2P : regVal b2 rP = k + 1 :=
    bin_add_val b1 rP rP rOne _ _ h1P h1One (by omega)
  have h2T : regVal b2 rT = t :=
    carry (is := lagInc) (j := 1) (k := 2) h1T (by omega) (by decide)
  have h3Tmp : regVal b3 rTmp = k + 1 + t :=
    bin_add_val b2 rTmp rP rT _ _ h2P h2T (by omega)
  have h3L : regVal b3 rL = L :=
    carry (is := lagInc) (j := 0) (k := 3) hL (by omega) (by decide)
  have h4Q : regVal b4 rQ = (k + 1 + t) % L :=
    bin_mod_val b3 rQ rTmp rL _ _ h3Tmp h3L
  have h4J : regVal b4 rJ = L - k :=
    carry (is := lagInc) (j := 0) (k := 4) hJ (by omega) (by decide)
  have h4One : regVal b4 rOne = 1 :=
    carry (is := lagInc) (j := 0) (k := 4) hOne (by omega) (by decide)
  have h5J : regVal b5 rJ = L - (k + 1) := by
    have h := bin_sub_val b4 rJ rJ rOne _ _ h4J h4One
    rw [h]
    omega
  exact ⟨hrun, h1Cnt, h2P, h4Q, h5J⟩

/-- The lag-scan invariant at `j` positions remaining: the counter is the
prefix count of the first `L-j` positions and the walk pointers follow it. -/
structure LagInv {w : ℕ} (st : State w) (L : ℕ) (hL : 0 < L) (g : DNARead L)
    (gb : ℕ) (aa bb : DNA) (t j : ℕ) : Prop where
  hj : j ≤ L
  hLr : regVal st rL = L
  hGb : regVal st rGb = gb
  hA : regVal st rA = aa.val
  hB : regVal st rB = bb.val
  hOne : regVal st rOne = 1
  hT : regVal st rT = t
  hP : regVal st rP = L - j
  hQ : regVal st rQ = (L - j + t) % L
  hJ : regVal st rJ = j
  hCnt : regVal st rCnt = lagPref hL g aa bb t (L - j)
  hGenome : GenomeFlat st gb g

/-- The indicator prefix only writes its six work registers. -/
theorem lagInd_agree {w : ℕ} (st : State w) :
    AgreeExcept st (execBlock lagInd st)
      [rAdr, rTmp, rT1, rTmp2, rT2, rC] :=
  agreeExcept_block (by
    intro ii hii rr hrr
    simp only [lagInd, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro h; subst h; exact absurd (by decide) hrr))

/-- The counter block only writes five registers. -/
theorem lagInc_agree {w : ℕ} (st : State w) :
    AgreeExcept st (execBlock lagInc st) [rCnt, rP, rTmp, rQ, rJ] :=
  agreeExcept_block (by
    intro ii hii rr hrr
    simp only [lagInc, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl <;>
      (intro h; subst h; exact absurd (by decide) hrr))

/-- A pair indicator is at most one. -/
theorem ind_mul_le_one (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then 1 else 0) * (if Q then 1 else 0) ≤ 1 := by
  split <;> split <;> omega

set_option maxHeartbeats 300000 in
/-- **One scan step.**  From the invariant at `j ≥ 1` the body runs in `27`
steps and re-establishes it at `j - 1`. -/
theorem lagStep {w : ℕ} (st : State w) (L : ℕ) (hL0 : 0 < L) (g : DNARead L)
    (gb : ℕ) (aa bb : DNA) (t j : ℕ)
    (hj1 : 1 ≤ j) (haddr : gb + L ≤ 2 ^ w) (hw4 : 4 ≤ 2 ^ w)
    (hLw : L < 2 ^ w) (h2w : 2 * L < 2 ^ w) (ht : t ≤ L)
    (inv : LagInv st L hL0 g gb aa bb t j) :
    ∃ s, Runs lagBody st s 27 ∧ LagInv s L hL0 g gb aa bb t (j - 1) := by
  have hj := inv.hj
  have hk : L - j < L := by omega
  have hAgr1 := lagInd_agree st
  have hAgr2 := lagInc_agree (execBlock lagInd st)
  obtain ⟨hR1, hT1, hT2, hC1⟩ :=
    lagInd_runs st g gb (L - j) t aa bb hL0 hk haddr hw4 inv.hLr inv.hGb inv.hA inv.hB
      inv.hP inv.hQ inv.hGenome
  have hP1 : regVal (execBlock lagInd st) rP = L - j := inv.hP
  have hJ1 : regVal (execBlock lagInd st) rJ = j := inv.hJ
  have hL1 : regVal (execBlock lagInd st) rL = L := inv.hLr
  have hOne1 : regVal (execBlock lagInd st) rOne = 1 := inv.hOne
  have hT1r : regVal (execBlock lagInd st) rT = t := inv.hT
  have hCnt1 : regVal (execBlock lagInd st) rCnt = lagPref hL0 g aa bb t (L - j) := inv.hCnt
  obtain ⟨hR2, hCnt2, hP2, hQ2, hJ2⟩ :=
    lagInc_runs (execBlock lagInd st) L (L - j) t (lagPref hL0 g aa bb t (L - j))
      ((if (g ⟨L - j, hk⟩).val = aa.val then 1 else 0) *
        (if (g (cycIdx L hL0 (L - j + t))).val = bb.val then 1 else 0))
      hL1 hOne1 hP1 hT1r (by rw [hJ1]; omega) hk hCnt1 hC1
      (lagPref_le hL0 g aa bb t (L - j)) (ind_mul_le_one _ _) ht hLw h2w
  have hRun : Runs lagBody st
      (execBlock lagInc (execBlock lagInd st)) 27 := Runs.seq hR1 hR2
  have hmem : (execBlock lagInc (execBlock lagInd st)).mem = st.mem := by
    have h1 := AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hR1
      (AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide))
    have h2 := AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hR2
      (AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide))
    rw [h2, h1]
  have hAgr := agree_trans hAgr1 hAgr2
  refine ⟨_, hRun, ?_⟩
  have hk1 : L - (j - 1) = L - j + 1 := by omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hAgr rL (by decide)).trans hL1
  · exact (hAgr rGb (by decide)).trans inv.hGb
  · exact (hAgr rA (by decide)).trans inv.hA
  · exact (hAgr rB (by decide)).trans inv.hB
  · exact (hAgr rOne (by decide)).trans hOne1
  · exact (hAgr rT (by decide)).trans hT1r
  · rw [hP2, hk1]
  · rw [hQ2, hk1]
  · rw [hJ2]
    omega
  · rw [hCnt2, hk1, lagPref_succ]
    rw [ind_val_eq hL0 g aa bb t (L - j) hk]
  · intro ii
    rw [hmem]
    exact inv.hGenome ii

set_option maxHeartbeats 300000 in
/-- **The scan loop.**  From the invariant with `j` positions remaining the
loop runs in `28 j + 1` steps and leaves `lagCount` in the counter. -/
theorem lagLoop_runs {w : ℕ} (st : State w) (L : ℕ) (hL0 : 0 < L) (g : DNARead L)
    (gb : ℕ) (aa bb : DNA) (t j : ℕ)
    (haddr : gb + L ≤ 2 ^ w) (hw4 : 4 ≤ 2 ^ w)
    (hLw : L < 2 ^ w) (h2w : 2 * L < 2 ^ w) (ht : t ≤ L)
    (inv : LagInv st L hL0 g gb aa bb t j) :
    ∃ s K, Runs lagLoop st s K ∧ K = 28 * j + 1 ∧
      regVal s rCnt = lagCount hL0 g t aa bb := by
  have aux : ∀ j' : ℕ, ∀ (s : State w), LagInv s L hL0 g gb aa bb t j' →
      ∃ s' K, Runs lagLoop s s' K ∧ K = 28 * j' + 1 ∧
        regVal s' rCnt = lagCount hL0 g t aa bb := by
    intro j'
    induction j' with
    | zero =>
        intro s inv
        have hz : regVal s rJ = 0 := inv.hJ
        refine ⟨s, 1, Runs.done hz, by omega, ?_⟩
        rw [inv.hCnt]
        have h0 : L - 0 = L := by omega
        rw [h0, lagPref_eq_lagCount]
    | succ j ih =>
        intro s inv
        have hne : regVal s rJ ≠ 0 := by rw [inv.hJ]; omega
        obtain ⟨s1, hbody, inv1⟩ :=
          lagStep s L hL0 g gb aa bb t (j + 1) (by omega) haddr hw4 hLw h2w ht inv
        obtain ⟨s2, K, hrest, hK, hcnt⟩ := ih s1 inv1
        exact ⟨s2, 1 + 27 + K, Runs.more hne hbody hrest, by omega, hcnt⟩
  exact aux j st inv

/-- **The lag scan from its start registers.**  With `p = 0`, `q = t % L`,
counter `0` and `L` positions remaining, the scan runs in `28 L + 1` steps and
returns `lagCount` in the counter. -/
theorem lagScan_runs {w : ℕ} (st : State w) (L : ℕ) (hL0 : 0 < L) (g : DNARead L)
    (gb : ℕ) (aa bb : DNA) (t : ℕ)
    (haddr : gb + L ≤ 2 ^ w) (hw4 : 4 ≤ 2 ^ w)
    (hLw : L < 2 ^ w) (h2w : 2 * L < 2 ^ w) (ht : t ≤ L)
    (hL : regVal st rL = L) (hGb : regVal st rGb = gb)
    (hA : regVal st rA = aa.val) (hB : regVal st rB = bb.val)
    (hOne : regVal st rOne = 1) (hT : regVal st rT = t)
    (hP0 : regVal st rP = 0) (hQ0 : regVal st rQ = t % L)
    (hJ0 : regVal st rJ = L) (hCnt0 : regVal st rCnt = 0)
    (hGenome : GenomeFlat st gb g) :
    ∃ s K, Runs lagLoop st s K ∧ K = 28 * L + 1 ∧
      regVal s rCnt = lagCount hL0 g t aa bb := by
  have h0 : lagPref hL0 g aa bb t (L - L) = 0 := by
    rw [Nat.sub_self]
    simp [lagPref]
  refine lagLoop_runs st L hL0 g gb aa bb t L haddr hw4 hLw h2w ht
    ⟨by omega, hL, hGb, hA, hB, hOne, hT, by rw [Nat.sub_self]; exact hP0,
      by rw [Nat.sub_self]; rw [Nat.zero_add]; exact hQ0, hJ0, by rw [h0]; exact hCnt0, hGenome⟩

/-- The scan cost is inside the `O(nL)` budget under the gate `L ≤ n`. -/
theorem lagScan_cost_le {n L : ℕ} (hL : 1 ≤ L) (hLn : L ≤ n) :
    28 * L + 1 ≤ 28 * n * L + 1 := by
  have h1 : L ≤ n * L := by
    calc L = 1 * L := by ring
      _ ≤ n * L := Nat.mul_le_mul_right L (by omega)
  have h2 : 28 * L ≤ 28 * n * L := by
    calc 28 * L ≤ 28 * (n * L) := Nat.mul_le_mul_left 28 h1
      _ = 28 * n * L := by ring
  exact Nat.add_le_add_right h2 1

end AssemblyP1.Noisy5BLGuardRAM9
