import AssemblyP1.Noisy5BLGuardRAM13

/-!
# Operational word-RAM refinement of the `(S)` linear test `smallLinOK`, part
3: the window multiplicity and the absolute numerator
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM13.lean` refined the per-read window products of
`mInt` and their accumulation into `fhatInt`.  The exact decision
`smallOK` of one support word `w` compares `|fhat_w - F_w|` with `tau_w`;
after q22/q23 its inputs are `fhatInt`, the window multiplicity
`c = countSmall g w`, the constant `B2 = 2 * 56^(L-1)` and the support word.

This module refines the multiplicity and the absolute numerator
`d = |L fhatInt - c n B2|` operationally.  The multiplicity is the number of
cyclic starts `s : Fin L` whose `(L-1)`-window equals `w`; the program counts
them by comparing the two cyclic windows letter by letter, an `O(L^2)`
double loop that is a constant under `L <= 17`.  It is composed with the
q23 `fhatInt` stage, and the numerator stage forms `L P`, `L N + c n B2`
and their absolute difference from the two accumulators.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM14

open AssemblyP1.Noisy5BLGuardQ7 (Kmer countSmall suppSmall)
open AssemblyP1.OrientedRigidity (nodeWindow)
open AssemblyP1.ResearchQuestions

/-! ## 1. The window comparison and the start count -/

/-- The match count of the first `k` comparisons of the cyclic windows of `g`
at starts `s` and `p`. -/
def cmpMatch {L : ℕ} (hL : 0 < L) (g : DNARead L) (s p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      cmpMatch hL g s p k +
        (if (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
            (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val then 1 else 0)

/-- The indicator that start `s` spells the same `(L-1)`-window as `p`. -/
def startInd {L : ℕ} (hL : 0 < L) (g : DNARead L) (p s : ℕ) : ℕ :=
  if nodeWindow (L := L) hL g ⟨s % L, Nat.mod_lt _ hL⟩ =
      nodeWindow (L := L) hL g ⟨p % L, Nat.mod_lt _ hL⟩ then 1 else 0

/-- The number of starts below `s` that spell the same `(L-1)`-window as `p`. -/
def countStarts {L : ℕ} (hL : 0 < L) (g : DNARead L) (p s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range s, startInd hL g p i

theorem cmpMatch_le {L : ℕ} (hL : 0 < L) (g : DNARead L) (s p k : ℕ) :
    cmpMatch hL g s p k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show cmpMatch hL g s p k +
        (if (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
            (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val then 1 else 0) ≤ k + 1
      split <;> omega

theorem cmpMatch_succ {L : ℕ} (hL : 0 < L) (g : DNARead L) (s p k : ℕ) :
    cmpMatch hL g s p (k + 1) = cmpMatch hL g s p k +
      (if (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
          (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val then 1 else 0) := rfl

/-- The match count reaches `k` exactly when the first `k` letters agree. -/
theorem cmpMatch_eq_iff {L : ℕ} (hL : 0 < L) (g : DNARead L) (s p k : ℕ) :
    cmpMatch hL g s p k = k ↔
      ∀ j < k, (g ⟨(s + j) % L, Nat.mod_lt _ hL⟩).val =
        (g ⟨(p + j) % L, Nat.mod_lt _ hL⟩).val := by
  induction k with
  | zero => simp [cmpMatch]
  | succ k ih =>
      have hle := cmpMatch_le hL g s p k
      have hind : (if (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
          (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val then 1 else 0) = 1 ↔
          (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
            (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val := by
        by_cases h : (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
            (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val <;> simp [h]
      rw [cmpMatch_succ]
      constructor
      · intro h j hj
        have hc : (if (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
            (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val then 1 else 0) ≤ 1 := by
          split <;> omega
        have h1 : cmpMatch hL g s p k = k := by omega
        have h2 : (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
            (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val := by
          by_contra hne
          have h0 : (if (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
              (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val then 1 else 0) = 0 := by simp [hne]
          rw [h0] at h
          omega
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
        · exact (ih.mp h1) j hjk
        · exact h2
      · intro h
        have h1 : cmpMatch hL g s p k = k :=
          ih.mpr (fun j hj => h j (by omega))
        have h2 : (if (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
            (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val then 1 else 0) = 1 :=
          hind.mpr (h k (by omega))
        omega

/-- The cyclic window letter at `p` as a plain index expression. -/
theorem nodeWindow_val {L : ℕ} (hL : 0 < L) (g : DNARead L) (p : ℕ) (j : Fin (L - 1)) :
    nodeWindow (L := L) hL g ⟨p % L, Nat.mod_lt _ hL⟩ j =
      g ⟨(p + j.val) % L, Nat.mod_lt _ hL⟩ := by
  rw [AssemblyP1.Noisy5BLGuardRAM13.nodeWindow_apply]
  congr 1
  apply Fin.ext
  have hj : j.val < L := lt_of_lt_of_le j.isLt (by omega)
  show (p % L + j.val) % L = (p + j.val) % L
  rw [Nat.add_mod p j.val L, Nat.mod_eq_of_lt hj]

/-- The full window comparison agrees with equality of the windows. -/
theorem cmpMatch_full_eq_iff {L : ℕ} (hL : 0 < L) (g : DNARead L) (s p : ℕ) :
    cmpMatch hL g s p (L - 1) = L - 1 ↔
      nodeWindow (L := L) hL g ⟨s % L, Nat.mod_lt _ hL⟩ =
        nodeWindow (L := L) hL g ⟨p % L, Nat.mod_lt _ hL⟩ := by
  rw [cmpMatch_eq_iff]
  constructor
  · intro h
    funext j
    apply Fin.ext
    rw [nodeWindow_val, nodeWindow_val]
    exact h j.val j.isLt
  · intro h j hj
    rw [← nodeWindow_val hL g s ⟨j, hj⟩, ← nodeWindow_val hL g p ⟨j, hj⟩]
    exact Fin.ext_iff.mp (congrFun h ⟨j, hj⟩)

theorem countStarts_succ {L : ℕ} (hL : 0 < L) (g : DNARead L) (p s : ℕ) :
    countStarts hL g p (s + 1) = countStarts hL g p s + startInd hL g p s := by
  unfold countStarts
  rw [Finset.sum_range_succ]

theorem countStarts_le {L : ℕ} (hL : 0 < L) (g : DNARead L) (p s : ℕ) :
    countStarts hL g p s ≤ s := by
  unfold countStarts
  calc ∑ i ∈ Finset.range s, startInd hL g p i ≤ ∑ _i ∈ Finset.range s, 1 := by
        apply Finset.sum_le_sum
        intro i _
        unfold startInd
        split <;> omega
    _ = s := by simp

/-- The start count at `L` is the multiplicity of the window at `p`. -/
theorem countStarts_eq_countSmall {L : ℕ} (hL : 0 < L) (g : DNARead L) (p : ℕ)
    (hp : p < L) :
    countStarts hL g p L = countSmall hL g (nodeWindow (L := L) hL g ⟨p, hp⟩) := by
  unfold countSmall AssemblyP1.OrientedRigidity.nodeCount
  rw [Finset.card_filter]
  unfold countStarts
  rw [show (∑ i : Fin L,
        if nodeWindow (L := L) hL g i = nodeWindow (L := L) hL g ⟨p, hp⟩ then 1 else 0)
      = ∑ i : Fin L, startInd hL g p i.val from by
        apply Finset.sum_congr rfl
        intro i _
        unfold startInd
        rw [show (⟨i.val % L, Nat.mod_lt _ hL⟩ : Fin L) = i from Fin.ext (Nat.mod_eq_of_lt i.isLt),
          show (⟨p % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨p, hp⟩ from Fin.ext (Nat.mod_eq_of_lt hp)]]
  rw [Fin.sum_univ_eq_sum_range (fun i => startInd hL g p i) L]

/-! ## 2. Registers and the counting machine -/

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  bin_eq_val AgreeExcept)
open AssemblyP1.Noisy5BLGuardRAM3 (bin_mod_val)
open AssemblyP1.Noisy5BLGuardRAM4 (mov_val)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM (ReadsFlat)
open AssemblyP1.Noisy5BLGuardRAM13 (FhFits)

/-- Read length. -/
abbrev rL : Reg := 1
/-- Constant one. -/
abbrev rOne : Reg := 2
/-- Constant two. -/
abbrev rTwo : Reg := 31
/-- Genome region base. -/
abbrev rGb : Reg := 25
/-- The window start `p`. -/
abbrev rP : Reg := 19
/-- The start being compared. -/
abbrev rS : Reg := 27
/-- Starts remaining. -/
abbrev rI : Reg := 5
/-- First cyclic index. -/
abbrev rQ1 : Reg := 20
/-- Second cyclic index. -/
abbrev rQ2 : Reg := 28
/-- Comparisons remaining. -/
abbrev rJ : Reg := 21
/-- Match count of the inner loop. -/
abbrev rM : Reg := 14
/-- Indicator. -/
abbrev rT : Reg := 12
/-- Address scratch. -/
abbrev rAdr : Reg := 18
/-- Loaded letter. -/
abbrev rA : Reg := 10
/-- Loaded letter. -/
abbrev rB : Reg := 11
/-- The count of matching starts. -/
abbrev rC : Reg := 29
/-- Scratch for `L-1`. -/
abbrev rT2 : Reg := 30
/-- The number of reads. -/
abbrev rN : Reg := AssemblyP1.Noisy5BLGuardRAM13.rN
/-- The positive accumulator of the `fhatInt` stage. -/
abbrev rAccP : Reg := AssemblyP1.Noisy5BLGuardRAM13.rAccP
/-- The negative accumulator of the `fhatInt` stage. -/
abbrev rAccN : Reg := AssemblyP1.Noisy5BLGuardRAM13.rAccN

/-- Static input facts of the counting stage. -/
structure CntIn {w : ℕ} (st : State w) (L : ℕ) (g : DNARead L) (p gb : ℕ) : Prop where
  hP : regVal st rP = p
  hLr : regVal st rL = L
  hOne : regVal st rOne = 1
  hTwo : regVal st rTwo = 2
  hGb : regVal st rGb = gb
  hGenome : GenomeFlat st gb g

/-- Dynamic facts of the inner comparison loop after `k` comparisons. -/
structure CntJInv {w : ℕ} (st : State w) (L : ℕ) (hL : 2 ≤ L) (g : DNARead L)
    (s p k gb : ℕ) : Prop where
  hk : k ≤ L - 1
  hQ1 : regVal st rQ1 = (s + k) % L
  hQ2 : regVal st rQ2 = (p + k) % L
  hJ : regVal st rJ = (L - 1) - k
  hM : regVal st rM = cmpMatch (by omega : 0 < L) g s p k
  hLr : regVal st rL = L
  hOne : regVal st rOne = 1
  hTwo : regVal st rTwo = 2
  hGb : regVal st rGb = gb
  hGenome : GenomeFlat st gb g
  hP : regVal st rP = p

/-- The value of an untouched register after one instruction. -/
theorem regVal_exec_of_preserves {w : ℕ} (s : State w) (i : Instr) (r : Reg)
    (h : AssemblyP1.CleanRAMRegisterFrame.preservesInstr r i) :
    regVal (i.exec s) r = regVal s r :=
  congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.instr_frame r i s h)

/-- One inner comparison: load the two cyclic letters, count a match. -/
def cntBody : List Instr :=
  [.bin .add rAdr rGb rQ1,
   .load rA rAdr,
   .bin .add rAdr rGb rQ2,
   .load rB rAdr,
   .bin .eq rT rA rB,
   .bin .add rM rM rT,
   .bin .add rQ1 rQ1 rOne,
   .bin .mod rQ1 rQ1 rL,
   .bin .add rQ2 rQ2 rOne,
   .bin .mod rQ2 rQ2 rL,
   .bin .sub rJ rJ rOne]

theorem cntBody_length : cntBody.length = 11 := rfl

/-- The body writes exactly its eleven work registers. -/
theorem cntBody_agree {w : ℕ} (st : State w) :
    AgreeExcept st (execBlock cntBody st)
      [rAdr, rA, rB, rT, rM, rQ1, rQ2, rJ] :=
  AssemblyP1.Noisy5BLGuardRAM8.agreeExcept_block (by
    intro ii hii rr hrr
    simp only [cntBody, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro h; subst h; exact absurd (by decide) hrr))

/-- The body preserves every register it does not write. -/
theorem cntBody_preserves {r : Reg} (h : r ∉ [rAdr, rA, rB, rT, rM, rQ1, rQ2, rJ]) :
    AssemblyP1.CleanRAMRegisterFrame.preserves r (block cntBody) := by
  apply AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests
  rw [List.all_eq_true]
  intro ii hii
  simp only [cntBody, List.mem_cons, List.mem_nil_iff, or_false] at hii
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [decide_eq_true_iff]
     simp only [AssemblyP1.CleanRAMRegisterFrame.preservesInstr]
     first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8)

set_option maxHeartbeats 800000 in
/-- **One inner comparison.**  From the invariant at `k < L-1` the
eleven-instruction body runs in `23` steps and re-establishes it at `k+1`. -/
theorem cntBody_runs {L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L)
    (s p k gb : ℕ) (hGenW : gb + L ≤ 2 ^ width n L) (fits : FhFits n L)
    (inv : CntJInv st L hL g s p k gb) (hk : k < L - 1) :
    Runs (block cntBody) st (execBlock cntBody st) 23 ∧
      CntJInv (execBlock cntBody st) L hL g s p (k + 1) gb := by
  have hq1lt : (s + k) % L < L := Nat.mod_lt _ (by omega)
  have hq2lt : (p + k) % L < L := Nat.mod_lt _ (by omega)
  have hk1 : k + 1 ≤ L - 1 := by omega
  have hLw := fits.hLw
  let b0 := st
  let b1 := (Instr.bin .add rAdr rGb rQ1).exec b0
  let b2 := (Instr.load rA rAdr).exec b1
  let b3 := (Instr.bin .add rAdr rGb rQ2).exec b2
  let b4 := (Instr.load rB rAdr).exec b3
  let b5 := (Instr.bin .eq rT rA rB).exec b4
  let b6 := (Instr.bin .add rM rM rT).exec b5
  let b7 := (Instr.bin .add rQ1 rQ1 rOne).exec b6
  let b8 := (Instr.bin .mod rQ1 rQ1 rL).exec b7
  let b9 := (Instr.bin .add rQ2 rQ2 rOne).exec b8
  let b10 := (Instr.bin .mod rQ2 rQ2 rL).exec b9
  let b11 := (Instr.bin .sub rJ rJ rOne).exec b10
  have hrun : Runs (block cntBody) st b11 23 := by
    have h := block_runs cntBody st
    have he : execBlock cntBody st = b11 := rfl
    rw [he] at h
    rwa [cntBody_length] at h
  have hmG1 : b0.mem (encode (width n L) (gb + (s + k) % L)) =
      encode (width n L) (g ⟨(s + k) % L, hq1lt⟩).val := inv.hGenome ⟨_, hq1lt⟩
  have hmG2 : b0.mem (encode (width n L) (gb + (p + k) % L)) =
      encode (width n L) (g ⟨(p + k) % L, hq2lt⟩).val := inv.hGenome ⟨_, hq2lt⟩
  have p1Adr : regVal b1 rAdr = gb + (s + k) % L :=
    bin_add_val b0 rAdr rGb rQ1 _ _ inv.hGb inv.hQ1 (by omega)
  have hletG1 : (g ⟨(s + k) % L, hq1lt⟩).val < 2 ^ width n L :=
    lt_of_lt_of_le (g _).isLt fits.h4
  have p2A : regVal b2 rA = (g ⟨(s + k) % L, hq1lt⟩).val :=
    load_val b1 rA rAdr _ _ p1Adr hmG1 hletG1
  have p2Gb : regVal b2 rGb = gb := by
    simp (config := { decide := true }) [b2, b1, b0, Instr.exec, at_put_other]
    exact inv.hGb
  have p2Q2 : regVal b2 rQ2 = (p + k) % L := by
    simp (config := { decide := true }) [b2, b1, b0, Instr.exec, at_put_other]
    exact inv.hQ2
  have p3Adr : regVal b3 rAdr = gb + (p + k) % L :=
    bin_add_val b2 rAdr rGb rQ2 _ _ p2Gb p2Q2 (by omega)
  have hletG2 : (g ⟨(p + k) % L, hq2lt⟩).val < 2 ^ width n L :=
    lt_of_lt_of_le (g _).isLt fits.h4
  have p4B : regVal b4 rB = (g ⟨(p + k) % L, hq2lt⟩).val :=
    load_val b3 rB rAdr _ _ p3Adr hmG2 hletG2
  have p4A : regVal b4 rA = (g ⟨(s + k) % L, hq1lt⟩).val := by
    simp (config := { decide := true }) [b4, b3, b2, Instr.exec, at_put_other]
    exact p2A
  have p5T : regVal b5 rT =
      (if (g ⟨(s + k) % L, hq1lt⟩).val = (g ⟨(p + k) % L, hq2lt⟩).val then 1 else 0) :=
    bin_eq_val b4 rT rA rB _ _ p4A p4B fits.hw1
  have p5M : regVal b5 rM = cmpMatch (by omega : 0 < L) g s p k := by
    simp (config := { decide := true }) [b5, b4, b3, b2, b1, b0, Instr.exec, at_put_other]
    exact inv.hM
  have hMle : cmpMatch (by omega : 0 < L) g s p k ≤ L - 1 :=
    (cmpMatch_le (by omega) g s p k).trans inv.hk
  have p6M : regVal b6 rM = cmpMatch (by omega : 0 < L) g s p k +
      (if (g ⟨(s + k) % L, hq1lt⟩).val = (g ⟨(p + k) % L, hq2lt⟩).val then 1 else 0) :=
    bin_add_val b5 rM rM rT _ _ p5M p5T (by
      have ht : (if (g ⟨(s + k) % L, hq1lt⟩).val =
          (g ⟨(p + k) % L, hq2lt⟩).val then 1 else 0) ≤ 1 := by split <;> omega
      omega)
  have p6T : regVal b6 rT =
      (if (g ⟨(s + k) % L, hq1lt⟩).val = (g ⟨(p + k) % L, hq2lt⟩).val then 1 else 0) := by
    simp (config := { decide := true }) [b6, Instr.exec, at_put_other]
    exact p5T
  have p6One : regVal b6 rOne = 1 := by
    simp (config := { decide := true }) [b6, b5, b4, b3, b2, b1, b0, Instr.exec, at_put_other]
    exact inv.hOne
  have p6L : regVal b6 rL = L := by
    simp (config := { decide := true }) [b6, b5, b4, b3, b2, b1, b0, Instr.exec, at_put_other]
    exact inv.hLr
  have p7Q1 : regVal b7 rQ1 = (s + k) % L + 1 :=
    bin_add_val b6 rQ1 rQ1 rOne _ _ (by
      simp (config := { decide := true }) [b6, b5, b4, b3, b2, b1, b0, Instr.exec, at_put_other]
      exact inv.hQ1) p6One (by omega)
  have p7L : regVal b7 rL = L := by
    simp (config := { decide := true }) [b7, Instr.exec, at_put_other]
    exact p6L
  have p8Q1 : regVal b8 rQ1 = ((s + k) % L + 1) % L :=
    bin_mod_val b7 rQ1 rQ1 rL _ _ p7Q1 p7L
  have p9Q2 : regVal b9 rQ2 = (p + k) % L + 1 :=
    bin_add_val b8 rQ2 rQ2 rOne _ _ (by
      simp (config := { decide := true }) [b8, b7, b6, b5, b4, b3, b2, b1, b0, Instr.exec, at_put_other]
      exact inv.hQ2) (by
      simp (config := { decide := true }) [b8, b7, Instr.exec, at_put_other]
      exact inv.hOne) (by omega)
  have p9L : regVal b9 rL = L := by
    simp (config := { decide := true }) [b9, Instr.exec, at_put_other]
    exact p7L
  have p10Q2 : regVal b10 rQ2 = ((p + k) % L + 1) % L :=
    bin_mod_val b9 rQ2 rQ2 rL _ _ p9Q2 p9L
  have p10One : regVal b10 rOne = 1 := by
    simp (config := { decide := true }) [b10, b9, b8, b7, Instr.exec, at_put_other]
    exact inv.hOne
  have p10J : regVal b10 rJ = (L - 1) - k := by
    simp (config := { decide := true }) [b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, Instr.exec,
      at_put_other]
    exact inv.hJ
  have p11J : regVal b11 rJ = (L - 1) - k - 1 := bin_sub_val b10 rJ rJ rOne _ _ p10J p10One
  have hQ1carry : regVal b11 rQ1 = regVal b8 rQ1 := by
    simp (config := { decide := true }) [b11, b10, b9, b8, Instr.exec, at_put_other]
  have hQ2carry : regVal b11 rQ2 = regVal b10 rQ2 := by
    simp (config := { decide := true }) [b11, b10, Instr.exec, at_put_other]
  have hQ1fin : regVal b11 rQ1 = (s + (k + 1)) % L := by
    rw [hQ1carry, p8Q1]
    rw [show s + (k + 1) = s + k + 1 by omega]
    rw [Nat.add_mod (s + k) 1 L, Nat.mod_eq_of_lt (by omega : 1 < L)]
  have hQ2fin : regVal b11 rQ2 = (p + (k + 1)) % L := by
    rw [hQ2carry, p10Q2]
    rw [show p + (k + 1) = p + k + 1 by omega]
    rw [Nat.add_mod (p + k) 1 L, Nat.mod_eq_of_lt (by omega : 1 < L)]
  have hMcarry : regVal b10 rM = regVal b6 rM := by
    simp (config := { decide := true }) [b10, b9, b8, b7, b6, Instr.exec, at_put_other]
  have hMfin : regVal b11 rM = cmpMatch (by omega : 0 < L) g s p (k + 1) := by
    rw [show regVal b11 rM = regVal b10 rM from by
      simp (config := { decide := true }) [b11, Instr.exec, at_put_other]]
    rw [hMcarry, p6M, cmpMatch_succ]
  have hLfin : regVal b11 rL = L := by
    simp (config := { decide := true }) [b11, Instr.exec, at_put_other]
    exact p7L
  have hOnefin : regVal b11 rOne = 1 := by
    simp (config := { decide := true }) [b11, Instr.exec, at_put_other]
    exact p10One
  have hGbfin : regVal b11 rGb = gb := by
    simp (config := { decide := true }) [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0,
      Instr.exec, at_put_other]
    exact inv.hGb
  have hmem : b11.mem = b0.mem :=
    AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun
      (AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide))
  refine ⟨hrun, ?_, hQ1fin, hQ2fin, ?_, hMfin, hLfin, hOnefin, ?_, hGbfin, ?_, ?_⟩
  · exact hk1
  · rw [show execBlock cntBody st = b11 from rfl, p11J]
    omega
  · exact (cntBody_agree st rTwo (by decide)).trans inv.hTwo
  · intro j
    rw [show execBlock cntBody st = b11 from rfl, hmem]
    exact inv.hGenome j
  · exact (cntBody_agree st rP (by decide)).trans inv.hP

/-- The inner comparison loop. -/
def cntLoop : Code := .loop rJ (block cntBody)

set_option maxHeartbeats 800000 in
/-- **The inner loop.**  From the invariant at `k <= L-1` the loop runs in
`24 (L-1-k) + 1` steps and compares the whole windows. -/
theorem cntLoop_runs {L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L)
    (s p gb : ℕ) (hGenW : gb + L ≤ 2 ^ width n L) (fits : FhFits n L) (k : ℕ)
    (hk : k ≤ L - 1) (inv : CntJInv st L hL g s p k gb) :
    ∃ t K, Runs cntLoop st t K ∧ K = 24 * (L - 1 - k) + 1 ∧
      CntJInv t L hL g s p (L - 1) gb := by
  have aux : ∀ j k' : ℕ, k' = L - 1 - j → j ≤ L - 1 →
      ∀ (s' : State (width n L)), CntJInv s' L hL g s p k' gb →
      ∃ t K, Runs cntLoop s' t K ∧ K = 24 * j + 1 ∧
        CntJInv t L hL g s p (L - 1) gb := by
    intro j
    induction j with
    | zero =>
        intro k' hk' _ s' inv'
        have hJ0 : regVal s' rJ = 0 := by rw [inv'.hJ, hk']; omega
        exact ⟨s', 1, Runs.done hJ0, by omega, by simpa [show k' = L - 1 from by omega] using inv'⟩
    | succ j ih =>
        intro k' hk' hjle s' inv'
        have hjk : k' < L - 1 := by omega
        have hk'' : k' + 1 = L - 1 - j := by omega
        obtain ⟨hrun, invt⟩ := cntBody_runs s' hL g s p k' gb hGenW fits inv' hjk
        obtain ⟨t', K', hrest, hK', hfin⟩ := ih (k' + 1) hk'' (by omega)
          (execBlock cntBody s') invt
        exact ⟨t', 1 + 23 + K', Runs.more (by
          have h : (s'.get rJ).val = (L - 1) - k' := inv'.hJ
          rw [h]
          omega) hrun hrest, by omega, hfin⟩
  exact aux (L - 1 - k) k (by omega) (by omega) st inv

/-! ## 3. The outer loop over the starts -/

/-- Inner-loop setup for start `s`. -/
def cntSetup : List Instr :=
  [.mov rQ1 rS, .mov rQ2 rP, .imm rM 0, .mov rJ rL, .bin .sub rJ rJ rOne]

/-- After the inner loop: test a full match, add it to the count, advance. -/
def cntTail : List Instr :=
  [.mov rT2 rL,
   .bin .sub rT2 rT2 rOne,
   .bin .eq rT rM rT2,
   .bin .add rC rC rT,
   .bin .add rS rS rOne,
   .bin .sub rI rI rOne]

theorem cntSetup_length : cntSetup.length = 5 := rfl
theorem cntTail_length : cntTail.length = 6 := rfl

/-- Invariant of the outer loop: `i` starts remain, `s = L-i`, and `c`
counts the matching starts below `s`. -/
structure CntInv {w : ℕ} (st : State w) (L : ℕ) (hL : 2 ≤ L) (g : DNARead L)
    (p gb s i : ℕ) : Prop where
  hi : i ≤ L
  hs : s = L - i
  hS : regVal st rS = s
  hI : regVal st rI = i
  hC : regVal st rC = countStarts (by omega : 0 < L) g p s
  hP : regVal st rP = p
  hLr : regVal st rL = L
  hOne : regVal st rOne = 1
  hTwo : regVal st rTwo = 2
  hGb : regVal st rGb = gb
  hGenome : GenomeFlat st gb g

/-- One outer iteration: inner setup, the window comparison, the count. -/
def cntOuterBody : Code := .seq (block cntSetup) (.seq cntLoop (block cntTail))

/-- The setup leaves the inner counters at `k = 0`. -/
theorem cntSetup_spec {w : ℕ} (st : State w) (s p L : ℕ)
    (hS : regVal st rS = s) (hP : regVal st rP = p) (hL : regVal st rL = L)
    (hOne : regVal st rOne = 1) (h1w : 1 < 2 ^ w) :
    regVal (execBlock cntSetup st) rQ1 = s ∧
      regVal (execBlock cntSetup st) rQ2 = p ∧
      regVal (execBlock cntSetup st) rM = 0 ∧
      regVal (execBlock cntSetup st) rJ = L - 1 := by
  have e : execBlock cntSetup st = (Instr.bin .sub rJ rJ rOne).exec
      ((Instr.mov rJ rL).exec ((Instr.imm rM 0).exec ((Instr.mov rQ2 rP).exec
        ((Instr.mov rQ1 rS).exec st)))) := rfl
  rw [e]
  have h1 : regVal ((Instr.mov rQ1 rS).exec st) rQ1 = s := by
    rw [mov_val]
    exact hS
  have h2 : regVal ((Instr.mov rQ2 rP).exec ((Instr.mov rQ1 rS).exec st)) rQ2 = p := by
    rw [mov_val]
    exact hP
  have h0 : regVal ((Instr.imm rM 0).exec ((Instr.mov rQ2 rP).exec
      ((Instr.mov rQ1 rS).exec st))) rM = 0 := imm_val _ _ _ (by omega)
  have h3 : regVal ((Instr.mov rJ rL).exec ((Instr.imm rM 0).exec
      ((Instr.mov rQ2 rP).exec ((Instr.mov rQ1 rS).exec st)))) rJ = L := by
    rw [mov_val]
    exact hL
  have h4 : regVal ((Instr.mov rJ rL).exec ((Instr.imm rM 0).exec
      ((Instr.mov rQ2 rP).exec ((Instr.mov rQ1 rS).exec st)))) rOne = 1 := by
    simp (config := { decide := true }) [Instr.exec, at_put_other]
    exact hOne
  have h5 := bin_sub_val ((Instr.mov rJ rL).exec ((Instr.imm rM 0).exec
      ((Instr.mov rQ2 rP).exec ((Instr.mov rQ1 rS).exec st)))) rJ rJ rOne _ _ h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp (config := { decide := true }) [Instr.exec, at_put_other]
    exact h1
  · simp (config := { decide := true }) [Instr.exec, at_put_other]
    exact h2
  · rw [show regVal ((Instr.bin .sub rJ rJ rOne).exec ((Instr.mov rJ rL).exec
        ((Instr.imm rM 0).exec ((Instr.mov rQ2 rP).exec ((Instr.mov rQ1 rS).exec st))))) rM
        = regVal ((Instr.imm rM 0).exec ((Instr.mov rQ2 rP).exec ((Instr.mov rQ1 rS).exec st))) rM
      from by simp (config := { decide := true }) [Instr.exec, at_put_other]]
    exact h0
  · exact h5

/-- The tail turns the final match count into the indicator, adds it to the
count and advances the start. -/
theorem cntTail_spec {w : ℕ} (st : State w) (L m c s i : ℕ)
    (hL : regVal st rL = L) (hOne : regVal st rOne = 1)
    (hM : regVal st rM = m) (hC : regVal st rC = c) (hS : regVal st rS = s)
    (hI : regVal st rI = i) (h1w : 1 < 2 ^ w) (_hm : m ≤ L - 1)
    (hc : c ≤ s) (hs : s + 1 < 2 ^ w) :
    regVal (execBlock cntTail st) rT2 = L - 1 ∧
      regVal (execBlock cntTail st) rT = (if m = L - 1 then 1 else 0) ∧
      regVal (execBlock cntTail st) rC = c + (if m = L - 1 then 1 else 0) ∧
      regVal (execBlock cntTail st) rS = s + 1 ∧
      regVal (execBlock cntTail st) rI = i - 1 := by
  let t0 := st
  let t1 := (Instr.mov rT2 rL).exec t0
  let t2 := (Instr.bin .sub rT2 rT2 rOne).exec t1
  let t3 := (Instr.bin .eq rT rM rT2).exec t2
  let t4 := (Instr.bin .add rC rC rT).exec t3
  let t5 := (Instr.bin .add rS rS rOne).exec t4
  let t6 := (Instr.bin .sub rI rI rOne).exec t5
  have e : execBlock cntTail st = t6 := rfl
  have v1 : regVal t1 rT2 = L := by
    rw [show t1 = (Instr.mov rT2 rL).exec t0 from rfl, mov_val]
    exact hL
  have v1one : regVal t1 rOne = 1 := by
    simp (config := { decide := true }) [t1, t0, Instr.exec, at_put_other]
    exact hOne
  have v2 : regVal t2 rT2 = L - 1 := bin_sub_val t1 rT2 rT2 rOne _ _ v1 v1one
  have v2M : regVal t2 rM = m := by
    simp (config := { decide := true }) [t2, t1, t0, Instr.exec, at_put_other]
    exact hM
  have v3 : regVal t3 rT = (if m = L - 1 then 1 else 0) :=
    bin_eq_val t2 rT rM rT2 _ _ v2M v2 h1w
  have v3C : regVal t3 rC = c := by
    simp (config := { decide := true }) [t3, t2, t1, t0, Instr.exec, at_put_other]
    exact hC
  have v4 : regVal t4 rC = c + (if m = L - 1 then 1 else 0) :=
    bin_add_val t3 rC rC rT _ _ v3C v3 (by
      have ht : (if m = L - 1 then 1 else 0) ≤ 1 := by split <;> omega
      omega)
  have v4S : regVal t4 rS = s := by
    simp (config := { decide := true }) [t4, t3, t2, t1, t0, Instr.exec, at_put_other]
    exact hS
  have v4One : regVal t4 rOne = 1 := by
    simp (config := { decide := true }) [t4, t3, t2, t1, t0, Instr.exec, at_put_other]
    exact hOne
  have v5 : regVal t5 rS = s + 1 := bin_add_val t4 rS rS rOne _ _ v4S v4One (by
    omega)
  have v5I : regVal t5 rI = i := by
    simp (config := { decide := true }) [t5, t4, t3, t2, t1, t0, Instr.exec, at_put_other]
    exact hI
  have v5One : regVal t5 rOne = 1 := by
    simp (config := { decide := true }) [t5, t4, t3, t2, t1, t0, Instr.exec, at_put_other]
    exact hOne
  have v6 : regVal t6 rI = i - 1 := bin_sub_val t5 rI rI rOne _ _ v5I v5One
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e]
    simp (config := { decide := true }) [t6, t5, t4, t3, t2, Instr.exec, at_put_other]
    exact v2
  · rw [e]
    simp (config := { decide := true }) [t6, t5, t4, t3, Instr.exec, at_put_other]
    exact v3
  · rw [e]
    simp (config := { decide := true }) [t6, t5, Instr.exec, at_put_other]
    exact v4
  · rw [e]
    simp (config := { decide := true }) [t6, Instr.exec, at_put_other]
    exact v5
  · exact v6

set_option maxHeartbeats 800000 in
/-- **One outer iteration.**  From `i > 0` starts remaining the body compares
start `s = L-i`, adds the match to the count and advances, in `24 L + 3`
steps. -/
theorem cntOuterBody_runs {L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L)
    (p gb s i : ℕ) (hp : p < L) (hGenW : gb + L ≤ 2 ^ width n L)
    (fits : FhFits n L) (inv : CntInv st L hL g p gb s i) (hi0 : 0 < i) :
    ∃ t K, Runs cntOuterBody st t K ∧ K = 24 * L + 3 ∧
      CntInv t L hL g p gb (s + 1) (i - 1) := by
  have hsL : s < L := by have := inv.hs; have := inv.hi; omega
  obtain ⟨hQ1, hQ2, hM, hJ⟩ :=
    cntSetup_spec st s p L inv.hS inv.hP inv.hLr inv.hOne fits.hw1
  have hPset : regVal (execBlock cntSetup st) rP = p := by
    simp (config := { decide := true }) [cntSetup, execBlock, Instr.exec, at_put_other]
    exact inv.hP
  have hLset : regVal (execBlock cntSetup st) rL = L := by
    simp (config := { decide := true }) [cntSetup, execBlock, Instr.exec, at_put_other]
    exact inv.hLr
  have hOneSet : regVal (execBlock cntSetup st) rOne = 1 := by
    simp (config := { decide := true }) [cntSetup, execBlock, Instr.exec, at_put_other]
    exact inv.hOne
  have hTwoSet : regVal (execBlock cntSetup st) rTwo = 2 := by
    simp (config := { decide := true }) [cntSetup, execBlock, Instr.exec, at_put_other]
    exact inv.hTwo
  have hGbSet : regVal (execBlock cntSetup st) rGb = gb := by
    simp (config := { decide := true }) [cntSetup, execBlock, Instr.exec, at_put_other]
    exact inv.hGb
  have hmemSet : (execBlock cntSetup st).mem = st.mem :=
    AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq (block_runs cntSetup st)
      (AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide))
  have hGenSet : GenomeFlat (execBlock cntSetup st) gb g := by
    intro j; rw [hmemSet]; exact inv.hGenome j
  have inv0 : CntJInv (execBlock cntSetup st) L hL g s p 0 gb :=
    ⟨by omega,
     by rw [Nat.add_zero, Nat.mod_eq_of_lt hsL]; exact hQ1,
     by rw [Nat.add_zero, Nat.mod_eq_of_lt hp]; exact hQ2,
     by rw [Nat.sub_zero]; exact hJ,
     by rw [hM]; rfl,
     hLset, hOneSet, hTwoSet, hGbSet, hGenSet, hPset⟩
  obtain ⟨t1, K1, hrun1, hK1, inv1⟩ :=
    cntLoop_runs (execBlock cntSetup st) hL g s p gb hGenW fits 0 (by omega) inv0
  have hC1 : regVal t1 rC = regVal (execBlock cntSetup st) rC :=
    congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun1 (by
      unfold cntLoop
      exact cntBody_preserves (by decide)))
  have hS1 : regVal t1 rS = regVal (execBlock cntSetup st) rS :=
    congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun1 (by
      unfold cntLoop
      exact cntBody_preserves (by decide)))
  have hI1 : regVal t1 rI = regVal (execBlock cntSetup st) rI :=
    congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun1 (by
      unfold cntLoop
      exact cntBody_preserves (by decide)))
  have hCc : regVal t1 rC = countStarts (by omega : 0 < L) g p s := by
    rw [hC1]
    simp (config := { decide := true }) [cntSetup, execBlock, Instr.exec, at_put_other]
    exact inv.hC
  have hSs : regVal t1 rS = s := by
    rw [hS1]
    simp (config := { decide := true }) [cntSetup, execBlock, Instr.exec, at_put_other]
    exact inv.hS
  have hIi : regVal t1 rI = i := by
    rw [hI1]
    simp (config := { decide := true }) [cntSetup, execBlock, Instr.exec, at_put_other]
    exact inv.hI
  obtain ⟨hT2, hT, hC, hS, hI⟩ :=
    cntTail_spec t1 L (cmpMatch (by omega : 0 < L) g s p (L - 1))
      (countStarts (by omega : 0 < L) g p s) s i
      inv1.hLr inv1.hOne inv1.hM hCc hSs hIi fits.hw1
      ((cmpMatch_le (by omega) g s p (L - 1)).trans (by omega))
      (countStarts_le (by omega) g p s)
      (by have := fits.hLw; omega)
  have hstart : (if cmpMatch (by omega : 0 < L) g s p (L - 1) = L - 1 then 1 else 0) =
      startInd (by omega : 0 < L) g p s := by
    unfold startInd
    exact if_congr (cmpMatch_full_eq_iff (by omega) g s p) rfl rfl
  have hPtail : regVal (execBlock cntTail t1) rP = p := by
    simp (config := { decide := true }) [cntTail, execBlock, Instr.exec, at_put_other]
    exact inv1.hP
  have hLtail : regVal (execBlock cntTail t1) rL = L := by
    simp (config := { decide := true }) [cntTail, execBlock, Instr.exec, at_put_other]
    exact inv1.hLr
  have hOneTail : regVal (execBlock cntTail t1) rOne = 1 := by
    simp (config := { decide := true }) [cntTail, execBlock, Instr.exec, at_put_other]
    exact inv1.hOne
  have hTwoTail : regVal (execBlock cntTail t1) rTwo = 2 := by
    simp (config := { decide := true }) [cntTail, execBlock, Instr.exec, at_put_other]
    exact inv1.hTwo
  have hGbTail : regVal (execBlock cntTail t1) rGb = gb := by
    simp (config := { decide := true }) [cntTail, execBlock, Instr.exec, at_put_other]
    exact inv1.hGb
  have hmemTail : (execBlock cntTail t1).mem = t1.mem :=
    AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq (block_runs cntTail t1)
      (AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide))
  have hGenTail : GenomeFlat (execBlock cntTail t1) gb g := by
    intro j; rw [hmemTail]; exact inv1.hGenome j
  refine ⟨execBlock cntTail t1, 24 * L + 3, ?_, rfl, ?_⟩
  · have h := Runs.seq (block_runs cntSetup st) (Runs.seq hrun1 (block_runs cntTail t1))
    have hCtot : 1 + (2 * cntSetup.length + 1) + (1 + K1 + (2 * cntTail.length + 1)) =
        24 * L + 3 := by
      rw [hK1, cntSetup_length, cntTail_length]
      rw [Nat.sub_zero, Nat.mul_sub]
      omega
    rwa [hCtot] at h
  · refine ⟨?_, ?_, hS, hI, ?_, hPtail, hLtail, hOneTail, hTwoTail, hGbTail, hGenTail⟩
    · have := inv.hi; omega
    · have hi := inv.hi
      have hs := inv.hs
      show s + 1 = L - (i - 1)
      omega
    · rw [hC, hstart, countStarts_succ]

set_option maxHeartbeats 800000 in
/-- **The outer loop.**  From `i <= L` starts remaining the loop runs in
`i (24 L + 4) + 1` steps and counts every start. -/
theorem cntOuter_runs {L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L)
    (p gb s i : ℕ) (hp : p < L) (hGenW : gb + L ≤ 2 ^ width n L)
    (fits : FhFits n L) (inv : CntInv st L hL g p gb s i) :
    ∃ t K, Runs (.loop rI cntOuterBody) st t K ∧ K = i * (24 * L + 4) + 1 ∧
      CntInv t L hL g p gb L 0 := by
  have aux : ∀ i' : ℕ, i' ≤ L → ∀ (s' : State (width n L)),
      CntInv s' L hL g p gb (L - i') i' →
      ∃ t K, Runs (.loop rI cntOuterBody) s' t K ∧ K = i' * (24 * L + 4) + 1 ∧
        CntInv t L hL g p gb L 0 := by
    intro i'
    induction i' with
    | zero =>
        intro _ s' inv'
        have hs0 : L - 0 = L := rfl
        have hI0 : regVal s' rI = 0 := by rw [inv'.hI]
        refine ⟨s', 1, Runs.done hI0, by omega, ?_⟩
        refine ⟨by omega, by omega, ?_, inv'.hI, ?_, inv'.hP, inv'.hLr, inv'.hOne,
          inv'.hTwo, inv'.hGb, inv'.hGenome⟩
        · rw [inv'.hS, inv'.hs, hs0]
        · rw [inv'.hC, inv'.hs, hs0]
    | succ j ih =>
        intro hjle s' inv'
        have hi0 : 0 < j + 1 := by omega
        have hs' : L - (j + 1) + 1 = L - j := by omega
        obtain ⟨t, K, hrun, hK, invt⟩ :=
          cntOuterBody_runs s' hL g p gb (L - (j + 1)) (j + 1) hp hGenW fits inv' hi0
        have invt' : CntInv t L hL g p gb (L - j) j :=
          ⟨by omega, by omega, by rw [invt.hS, hs'], by rw [invt.hI]; omega,
           by rw [invt.hC, hs'], invt.hP, invt.hLr, invt.hOne, invt.hTwo, invt.hGb,
           invt.hGenome⟩
        obtain ⟨t', K', hrest, hK', hfin⟩ := ih (by omega) t invt'
        refine ⟨t', 1 + K + K', Runs.more (by
          show regVal s' rI ≠ 0
          rw [inv'.hI]; omega) hrun hrest, ?_, hfin⟩
        rw [hK, hK']
        ring
  have inv' : CntInv st L hL g p gb (L - i) i :=
    ⟨inv.hi, by omega, by rw [inv.hS, inv.hs], inv.hI, by rw [inv.hC, inv.hs],
     inv.hP, inv.hLr, inv.hOne, inv.hTwo, inv.hGb, inv.hGenome⟩
  exact aux i inv.hi st inv'

/-- Initialise the start counter, the remaining count and the match count. -/
def cntInit : List Instr := [.imm rS 0, .mov rI rL, .imm rC 0]

theorem cntInit_length : cntInit.length = 3 := rfl

/-- The counting stage: initialise then sweep the starts. -/
def cntCode : Code := .seq (block cntInit) (.loop rI cntOuterBody)

set_option maxHeartbeats 800000 in
/-- The initialisation block. -/
theorem cntInit_spec {L n : ℕ} (st : State (width n L)) (_hL : 2 ≤ L) (g : DNARead L)
    (p gb : ℕ) (ctx : CntIn st L g p gb) :
    regVal (execBlock cntInit st) rS = 0 ∧
      regVal (execBlock cntInit st) rI = L ∧
      regVal (execBlock cntInit st) rC = 0 ∧
      regVal (execBlock cntInit st) rP = p ∧
      regVal (execBlock cntInit st) rL = L ∧
      regVal (execBlock cntInit st) rOne = 1 ∧
      regVal (execBlock cntInit st) rTwo = 2 ∧
      regVal (execBlock cntInit st) rGb = gb ∧
      GenomeFlat (execBlock cntInit st) gb g := by
  let t0 := st
  let t1 := (Instr.imm rS 0).exec t0
  let t2 := (Instr.mov rI rL).exec t1
  let t3 := (Instr.imm rC 0).exec t2
  have e : execBlock cntInit st = t3 := rfl
  have hSS : regVal t3 rS = regVal t1 rS := by
    have h1 : regVal t3 rS = regVal t2 rS :=
      regVal_exec_of_preserves t2 (Instr.imm rC 0) rS (by decide)
    have h2 : regVal t2 rS = regVal t1 rS :=
      regVal_exec_of_preserves t1 (Instr.mov rI rL) rS (by decide)
    rw [h1, h2]
  have hS0 : regVal (execBlock cntInit st) rS = 0 := by
    rw [e, hSS]
    exact imm_val _ _ _ (by positivity)
  have hII : regVal t3 rI = regVal t2 rI :=
    regVal_exec_of_preserves t2 (Instr.imm rC 0) rI (by decide)
  have hI0 : regVal (execBlock cntInit st) rI = L := by
    rw [e, hII]
    rw [show t2 = (Instr.mov rI rL).exec t1 from rfl, mov_val]
    rw [show t1 = (Instr.imm rS 0).exec t0 from rfl]
    exact (regVal_exec_of_preserves t0 (Instr.imm rS 0) rL (by decide)).trans ctx.hLr
  have hC0 : regVal (execBlock cntInit st) rC = 0 := by
    rw [e]
    exact imm_val _ _ _ (by positivity)
  have hP0 : regVal (execBlock cntInit st) rP = p :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame (block_runs cntInit st)
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rP) (is := cntInit) (by decide)))).trans ctx.hP
  have hL0 : regVal (execBlock cntInit st) rL = L :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame (block_runs cntInit st)
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rL) (is := cntInit) (by decide)))).trans ctx.hLr
  have hOne0 : regVal (execBlock cntInit st) rOne = 1 :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame (block_runs cntInit st)
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rOne) (is := cntInit) (by decide)))).trans ctx.hOne
  have hTwo0 : regVal (execBlock cntInit st) rTwo = 2 :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame (block_runs cntInit st)
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rTwo) (is := cntInit) (by decide)))).trans ctx.hTwo
  have hGb0 : regVal (execBlock cntInit st) rGb = gb :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame (block_runs cntInit st)
      (AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (r := rGb) (is := cntInit) (by decide)))).trans ctx.hGb
  have hmem : (execBlock cntInit st).mem = st.mem :=
    AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq (block_runs cntInit st)
      (AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide))
  refine ⟨hS0, hI0, hC0, hP0, hL0, hOne0, hTwo0, hGb0, ?_⟩
  intro j
  rw [hmem]
  exact ctx.hGenome j

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- **The counting stage.**  From the flat genome region and the window start
the stage runs in `24 L^2 + 4 L + 9` steps, counts the multiplicity of the
window at `p`, and preserves the accumulators. -/
theorem cntStage_runs {L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L) (g : DNARead L)
    (p gb : ℕ) (hp : p < L) (hGenW : gb + L ≤ 2 ^ width n L) (fits : FhFits n L)
    (ctx : CntIn st L g p gb) :
    ∃ t K, Runs cntCode st t K ∧ K = 24 * L * L + 4 * L + 9 ∧
      regVal t rC = countSmall (by omega : 0 < L) g
        (nodeWindow (L := L) (by omega : 0 < L) g ⟨p, hp⟩) ∧
      regVal t rP = p ∧ regVal t rL = L ∧ regVal t rOne = 1 ∧
      regVal t rTwo = 2 ∧ regVal t rGb = gb ∧
      regVal t rAccP = regVal st rAccP ∧ regVal t rAccN = regVal st rAccN := by
  obtain ⟨hS0, hI0, hC0, hP0, hL0, hOne0, hTwo0, hGb0, hGen0⟩ :=
    cntInit_spec st hL g p gb ctx
  have inv0 : CntInv (execBlock cntInit st) L hL g p gb 0 L :=
    ⟨by omega, by omega, hS0, hI0, by rw [hC0]; rfl, hP0, hL0, hOne0, hTwo0, hGb0, hGen0⟩
  obtain ⟨t, K, hrun, hK, invt⟩ :=
    cntOuter_runs (execBlock cntInit st) hL g p gb 0 L hp hGenW fits inv0
  have hpresP : AssemblyP1.CleanRAMRegisterFrame.preserves rAccP cntOuterBody := by
    unfold cntOuterBody cntLoop
    exact ⟨AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide),
      ⟨cntBody_preserves (by decide),
        AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)⟩⟩
  have hpresN : AssemblyP1.CleanRAMRegisterFrame.preserves rAccN cntOuterBody := by
    unfold cntOuterBody cntLoop
    exact ⟨AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide),
      ⟨cntBody_preserves (by decide),
        AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)⟩⟩
  have hAccP : regVal t rAccP = regVal (execBlock cntInit st) rAccP :=
    congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun hpresP)
  have hAccN : regVal t rAccN = regVal (execBlock cntInit st) rAccN :=
    congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun hpresN)
  have hAccP0 : regVal (execBlock cntInit st) rAccP = regVal st rAccP := by
    simp (config := { decide := true }) [cntInit, execBlock, Instr.exec, at_put_other]
  have hAccN0 : regVal (execBlock cntInit st) rAccN = regVal st rAccN := by
    simp (config := { decide := true }) [cntInit, execBlock, Instr.exec, at_put_other]
  refine ⟨t, 24 * L * L + 4 * L + 9, ?_, rfl, ?_, invt.hP, invt.hLr, invt.hOne,
    invt.hTwo, invt.hGb, by rw [hAccP, hAccP0], by rw [hAccN, hAccN0]⟩
  · have h := Runs.seq (block_runs cntInit st) hrun
    have hC : 1 + (2 * cntInit.length + 1) + K = 24 * L * L + 4 * L + 9 := by
      rw [hK, cntInit_length]
      ring
    rwa [hC] at h
  · rw [invt.hC]
    exact countStarts_eq_countSmall (by omega) g p hp

/-! ## 4. The absolute numerator `d = |L fhatInt - c n B2|` -/

open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardCost (Pw gate_facts pw_pow_lt_width pow59_le_pw GateFacts)

/-- The prepared constant `2 * 56^(L-1)`. -/
abbrev rB2 : Reg := 23
/-- The numerator output. -/
abbrev rdD : Reg := 30
/-- The second term `L N + c n B2`. -/
abbrev rdE : Reg := 27
/-- Scratch. -/
abbrev rdX : Reg := 28
/-- Scratch. -/
abbrev rdY : Reg := 26

/-- The numerator block: `L P`, `L N + c n B2`, and the absolute difference. -/
def dCode : List Instr :=
  [.bin .mul rdD rAccP rL,
   .bin .mul rdE rAccN rL,
   .bin .mul rdX rC rN,
   .bin .mul rdX rdX rB2,
   .bin .add rdE rdE rdX,
   .bin .sub rdX rdD rdE,
   .bin .sub rdY rdE rdD,
   .bin .add rdD rdX rdY]

theorem dCode_length : dCode.length = 8 := rfl

/-- The absolute value of an integer difference of naturals is the sum of the
two truncated differences. -/
theorem natAbs_nat_sub (a b : ℕ) :
    ((a : ℤ) - (b : ℤ)).natAbs = (a - b) + (b - a) := by
  rcases le_total b a with h | h
  · have h1 : (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) := by omega
    rw [h1, Int.natAbs_natCast, Nat.sub_eq_zero_of_le h, Nat.add_zero]
  · have h1 : (a : ℤ) - (b : ℤ) = -(((b - a : ℕ)) : ℤ) := by omega
    rw [h1, Int.natAbs_neg, Int.natAbs_natCast, Nat.sub_eq_zero_of_le h, Nat.zero_add]

set_option maxHeartbeats 800000 in
/-- The first numerator term `P L` fits the word. -/
theorem mul_L_lt_widthW {n L u : ℕ} (hF : GateFacts n L u) (_hL : 2 ≤ L)
    (_hu : 3 ≤ u) (h17 : L ≤ 17) {P : ℕ} (hPle : P ≤ n * (2 * 59 ^ (L - 1))) :
    P * L < 2 ^ width n L := by
  have hg := hF.toTuple
  have hW := hg.1
  have hnP : n ≤ Pw n L := hg.2.2.1
  have hLP : L ≤ Pw n L := hg.2.2.2.1
  obtain ⟨h59, h56, h259⟩ := pow59_le_pw hW h17
  have hPw5 : P ≤ Pw n L ^ 5 := by
    calc P ≤ n * (2 * 59 ^ (L - 1)) := hPle
      _ ≤ Pw n L * Pw n L ^ 3 := Nat.mul_le_mul hnP h259
      _ = Pw n L ^ 4 := by ring
      _ ≤ Pw n L ^ 5 := Nat.pow_le_pow_right (by positivity) (by norm_num)
  have hlt : Pw n L ^ 6 < 2 ^ width n L :=
    pw_pow_lt_width (n := n) (L := L) (a := 6) (by norm_num) (by omega)
  calc P * L ≤ Pw n L ^ 5 * Pw n L := Nat.mul_le_mul hPw5 hLP
    _ = Pw n L ^ 6 := by ring
    _ < 2 ^ width n L := hlt

set_option maxHeartbeats 800000 in
/-- The second numerator term `N L + c n B2` fits the word. -/
theorem eTerm_lt_widthW {n L u : ℕ} (hF : GateFacts n L u) (_hL : 2 ≤ L)
    (_hu : 3 ≤ u) (h17 : L ≤ 17) {N c B2 : ℕ}
    (hNle : N ≤ n * (2 * 59 ^ (L - 1))) (hcL : c ≤ L)
    (hB2def : B2 = 2 * 56 ^ (L - 1)) :
    N * L + c * n * B2 < 2 ^ width n L := by
  have hg := hF.toTuple
  have hW := hg.1
  have hnP : n ≤ Pw n L := hg.2.2.1
  have hLP : L ≤ Pw n L := hg.2.2.2.1
  have hP35 : (2 : ℕ) ^ 35 ≤ Pw n L := hg.2.2.2.2.2.2
  have hP2 : 2 ≤ Pw n L := le_trans (by norm_num) hP35
  have hPP : 0 < Pw n L := by omega
  obtain ⟨h59, h56, h259⟩ := pow59_le_pw hW h17
  have hNw5 : N ≤ Pw n L ^ 5 := by
    calc N ≤ n * (2 * 59 ^ (L - 1)) := hNle
      _ ≤ Pw n L * Pw n L ^ 3 := Nat.mul_le_mul hnP h259
      _ = Pw n L ^ 4 := by ring
      _ ≤ Pw n L ^ 5 := Nat.pow_le_pow_right hPP (by norm_num)
  have h2 : c * n * B2 ≤ Pw n L ^ 5 := by
    rw [hB2def]
    calc c * n * (2 * 56 ^ (L - 1)) ≤ L * n * (2 * 56 ^ (L - 1)) := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_right n hcL
      _ ≤ Pw n L * Pw n L * Pw n L ^ 3 := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul hLP hnP
          · exact h56
      _ = Pw n L ^ 5 := by ring
  have h1 : N * L ≤ Pw n L ^ 6 := by
    calc N * L ≤ Pw n L ^ 5 * Pw n L := Nat.mul_le_mul hNw5 hLP
      _ = Pw n L ^ 6 := by ring
  have h2' : c * n * B2 ≤ Pw n L ^ 6 :=
    h2.trans (Nat.pow_le_pow_right hPP (by norm_num : 5 ≤ 6))
  have hsum : N * L + c * n * B2 ≤ Pw n L ^ 7 := by
    calc N * L + c * n * B2 ≤ Pw n L ^ 6 + Pw n L ^ 6 := Nat.add_le_add h1 h2'
      _ = 2 * Pw n L ^ 6 := by ring
      _ ≤ Pw n L * Pw n L ^ 6 := Nat.mul_le_mul_right _ hP2
      _ = Pw n L ^ 7 := by ring
  have hlt : Pw n L ^ 7 < 2 ^ width n L :=
    pw_pow_lt_width (n := n) (L := L) (a := 7) (by norm_num) (by omega)
  exact lt_of_le_of_lt hsum hlt

/-- The absolute difference of two words fits. -/
theorem absDiff_lt_width {W D E : ℕ} (hD : D < 2 ^ W) (hE : E < 2 ^ W) :
    (D - E) + (E - D) < 2 ^ W := by
  rcases le_total E D with h | h
  · have h0 : E - D = 0 := Nat.sub_eq_zero_of_le h
    have h1 : D - E ≤ D := Nat.sub_le _ _
    omega
  · have h0 : D - E = 0 := Nat.sub_eq_zero_of_le h
    have h1 : E - D ≤ E := Nat.sub_le _ _
    omega

set_option maxHeartbeats 800000 in
/-- **The numerator stage.**  From `P, N` with `(P : Z) - N = fhatInt`, the
multiplicity `c`, and the prepared `B2`, the eight-instruction block runs in
`17` steps and leaves `d = |L fhatInt - c n B2|`. -/
theorem dStage_runsW {L n u : ℕ} (st : State (width n L)) (hF : GateFacts n L u)
    (hL : 2 ≤ L) (hu : 3 ≤ u) (h17 : L ≤ 17) (P N c B2 : ℕ)
    (hP : regVal st rAccP = P) (hN : regVal st rAccN = N)
    (hC : regVal st rC = c) (hNn : regVal st rN = n) (hLr : regVal st rL = L)
    (hB2 : regVal st rB2 = B2) (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hPle : P ≤ n * (2 * 59 ^ (L - 1)))
    (hNle : N ≤ n * (2 * 59 ^ (L - 1))) (hcL : c ≤ L) :
    ∃ t, Runs (block dCode) st t 17 ∧
      regVal t rdD = ((L : ℤ) * ((P : ℤ) - (N : ℤ)) - (c : ℤ) * (n : ℤ) * (B2 : ℤ)).natAbs := by
  have hDlt := mul_L_lt_widthW hF hL hu h17 hPle
  have hElt := eTerm_lt_widthW hF hL hu h17 hNle hcL hB2def
  have hXYlt : (P * L - (N * L + c * n * B2)) + ((N * L + c * n * B2) - P * L) <
      2 ^ width n L := absDiff_lt_width hDlt hElt
  have hNLlt : N * L < 2 ^ width n L :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hElt
  have hB2pos : 0 < B2 := by rw [hB2def]; positivity
  have hcnB2lt : c * n * B2 < 2 ^ width n L :=
    lt_of_le_of_lt (Nat.le_add_left _ _) hElt
  have hcnlt : c * n < 2 ^ width n L :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hB2pos) hcnB2lt
  let b0 := st
  let b1 := (Instr.bin .mul rdD rAccP rL).exec b0
  let b2 := (Instr.bin .mul rdE rAccN rL).exec b1
  let b3 := (Instr.bin .mul rdX rC rN).exec b2
  let b4 := (Instr.bin .mul rdX rdX rB2).exec b3
  let b5 := (Instr.bin .add rdE rdE rdX).exec b4
  let b6 := (Instr.bin .sub rdX rdD rdE).exec b5
  let b7 := (Instr.bin .sub rdY rdE rdD).exec b6
  let b8 := (Instr.bin .add rdD rdX rdY).exec b7
  have hrun : Runs (block dCode) st b8 17 := by
    have h := block_runs dCode st
    have he : execBlock dCode st = b8 := rfl
    rw [he] at h
    rwa [dCode_length] at h
  have v1 : regVal b1 rdD = P * L := bin_mul_val b0 rdD rAccP rL _ _ hP hLr hDlt
  have v1N : regVal b1 rN = n := by
    simp (config := { decide := true }) [b1, b0, Instr.exec, at_put_other]
    exact hNn
  have v1C : regVal b1 rC = c := by
    simp (config := { decide := true }) [b1, b0, Instr.exec, at_put_other]
    exact hC
  have v1L : regVal b1 rL = L := by
    simp (config := { decide := true }) [b1, b0, Instr.exec, at_put_other]
    exact hLr
  have v1B2 : regVal b1 rB2 = B2 := by
    simp (config := { decide := true }) [b1, b0, Instr.exec, at_put_other]
    exact hB2
  have v2 : regVal b2 rdE = N * L := bin_mul_val b1 rdE rAccN rL _ _ (by
      exact regVal_exec_of_preserves b1 (Instr.bin .mul rdE rAccN rL) rAccN (by decide) ▸ hN)
      v1L hNLlt
  have v2D : regVal b2 rdD = P * L := by
    simp (config := { decide := true }) [b2, b1, b0, Instr.exec, at_put_other]
    exact v1
  have v2C : regVal b2 rC = c := by
    simp (config := { decide := true }) [b2, b1, b0, Instr.exec, at_put_other]
    exact v1C
  have v2N : regVal b2 rN = n := by
    have h : regVal b2 rN = regVal b1 rN :=
      regVal_exec_of_preserves b1 (Instr.bin .mul rdE rAccN rL) rN (by decide)
    rw [h]
    exact v1N
  have v2B2 : regVal b2 rB2 = B2 := by
    simp (config := { decide := true }) [b2, b1, b0, Instr.exec, at_put_other]
    exact v1B2
  have v3 : regVal b3 rdX = c * n := bin_mul_val b2 rdX rC rN _ _ v2C v2N (by
      exact hcnlt)
  have v3D : regVal b3 rdD = P * L := by
    simp (config := { decide := true }) [b3, b2, b1, b0, Instr.exec, at_put_other]
    exact v2D
  have v3E : regVal b3 rdE = N * L := by
    simp (config := { decide := true }) [b3, b2, b1, b0, Instr.exec, at_put_other]
    exact v2
  have v3B2 : regVal b3 rB2 = B2 := by
    simp (config := { decide := true }) [b3, b2, b1, b0, Instr.exec, at_put_other]
    exact v2B2
  have v4 : regVal b4 rdX = c * n * B2 := bin_mul_val b3 rdX rdX rB2 _ _ v3 v3B2 (by
      exact hcnB2lt)
  have v4D : regVal b4 rdD = P * L := by
    simp (config := { decide := true }) [b4, b3, b2, b1, b0, Instr.exec, at_put_other]
    exact v3D
  have v4E : regVal b4 rdE = N * L := by
    simp (config := { decide := true }) [b4, b3, b2, b1, b0, Instr.exec, at_put_other]
    exact v3E
  have v5 : regVal b5 rdE = N * L + c * n * B2 :=
    bin_add_val b4 rdE rdE rdX _ _ v4E v4 (by omega)
  have v5D : regVal b5 rdD = P * L := by
    simp (config := { decide := true }) [b5, b4, b3, b2, b1, b0, Instr.exec, at_put_other]
    exact v4D
  have v6 : regVal b6 rdX = P * L - (N * L + c * n * B2) :=
    bin_sub_val b5 rdX rdD rdE _ _ v5D v5
  have v6E : regVal b6 rdE = N * L + c * n * B2 := by
    simp (config := { decide := true }) [b6, b5, b4, b3, b2, b1, b0, Instr.exec, at_put_other]
    exact v5
  have v6D : regVal b6 rdD = P * L := by
    simp (config := { decide := true }) [b6, b5, b4, b3, b2, b1, b0, Instr.exec, at_put_other]
    exact v5D
  have v7 : regVal b7 rdY = (N * L + c * n * B2) - P * L :=
    bin_sub_val b6 rdY rdE rdD _ _ v6E v6D
  have v7X : regVal b7 rdX = P * L - (N * L + c * n * B2) := by
    simp (config := { decide := true }) [b7, b6, b5, b4, b3, b2, b1, b0, Instr.exec, at_put_other]
    exact v6
  refine ⟨b8, hrun, ?_⟩
  have v8 : regVal b8 rdD =
      (P * L - (N * L + c * n * B2)) + ((N * L + c * n * B2) - P * L) :=
    bin_add_val b7 rdD rdX rdY _ _ v7X v7 hXYlt
  rw [v8, ← natAbs_nat_sub (P * L) (N * L + c * n * B2)]
  congr 1
  push_cast
  ring



/-! ## 5. Composition with the `fhatInt` stage -/

open AssemblyP1.Noisy5BLGuardRAM13 (fhatCode winStage_preserves readTail initBlock initBlock_spec
  readLoop_runs RdInv fhatLSum_eq fhatLSum_ofFn posLSum negLSum posLSum_le negLSum_le WinIn
  initBlock_length rRb rC58 winStage0 winStage1)
open AssemblyP1.Noisy5BLGuardExact (fhatInt diffSmall)
open AssemblyP1.Noisy5BLGuardRAM12 (linD)

/-- The `fhatInt` stage also bounds both accumulators. -/
theorem fhatStage_bounds_runs {L n : ℕ} (st : State (width n L)) (hL : 2 ≤ L)
    (g : DNARead L) (rr : Fin n → DNARead L) (wv : Kmer L) (rb gb p : ℕ)
    (fits : FhFits n L) (hGenW : gb + L ≤ 2 ^ width n L)
    (hReadW : rb + n * L + L < 2 ^ width n L)
    (hp : p < L) (hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩)
    (ctx : WinIn st L n g rr rb gb) (hP : regVal st rP = p)
    (hN : regVal st rN = n) (hRb : regVal st rRb = rb) :
    ∃ t K, Runs fhatCode st t K ∧ K = n * (56 * L + 22) + 11 ∧
      regVal t rAccP ≤ n * (2 * 59 ^ (L - 1)) ∧
      regVal t rAccN ≤ n * (2 * 59 ^ (L - 1)) ∧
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
  have hP1 : regVal t rAccP = posLSum wv (List.ofFn rr) hL := by
    rw [inv1.hAccP, Nat.sub_zero, List.take_of_length_le (by simp)]
  have hN1 : regVal t rAccN = negLSum wv (List.ofFn rr) hL := by
    rw [inv1.hAccN, Nat.sub_zero, List.take_of_length_le (by simp)]
  refine ⟨t, n * (56 * L + 22) + 11, ?_, rfl, ?_, ?_, ?_⟩
  · have h := Runs.seq (block_runs initBlock st) hloop
    have hC : 1 + (2 * initBlock.length + 1) + K1 = n * (56 * L + 22) + 11 := by
      rw [hK1, initBlock_length]
      ring
    rwa [hC] at h
  · rw [hP1]
    have := posLSum_le hL wv (List.ofFn rr)
    rwa [List.length_ofFn] at this
  · rw [hN1]
    have := negLSum_le hL wv (List.ofFn rr)
    rwa [List.length_ofFn] at this
  · rw [hP1, hN1, ← fhatLSum_eq hL wv (List.ofFn rr), fhatLSum_ofFn hL wv rr]

/-- The counting stage preserves every register it does not write. -/
theorem cntCode_preserves {r : Reg}
    (h : r ∉ [rS, rI, rC, rAdr, rA, rB, rT, rM, rQ1, rQ2, rJ, rT2]) :
    AssemblyP1.CleanRAMRegisterFrame.preserves r cntCode := by
  have hBody : AssemblyP1.CleanRAMRegisterFrame.preserves r (block cntBody) := by
    apply AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests
    rw [List.all_eq_true]
    intro ii hii
    simp only [cntBody, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [decide_eq_true_iff]
       simp only [AssemblyP1.CleanRAMRegisterFrame.preservesInstr]
       exact fun hh => h (by rw [hh]; decide))
  have hTail : AssemblyP1.CleanRAMRegisterFrame.preserves r (block cntTail) := by
    apply AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests
    rw [List.all_eq_true]
    intro ii hii
    simp only [cntTail, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [decide_eq_true_iff]
       simp only [AssemblyP1.CleanRAMRegisterFrame.preservesInstr]
       exact fun hh => h (by rw [hh]; decide))
  have hSetup : AssemblyP1.CleanRAMRegisterFrame.preserves r (block cntSetup) := by
    apply AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests
    rw [List.all_eq_true]
    intro ii hii
    simp only [cntSetup, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl | rfl <;>
      (rw [decide_eq_true_iff]
       simp only [AssemblyP1.CleanRAMRegisterFrame.preservesInstr]
       exact fun hh => h (by rw [hh]; decide))
  have hOuter : AssemblyP1.CleanRAMRegisterFrame.preserves r cntOuterBody :=
    ⟨hSetup, ⟨hBody, hTail⟩⟩
  refine ⟨?_, hOuter⟩
  apply AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests
  rw [List.all_eq_true]
  intro ii hii
  simp only [cntInit, List.mem_cons, List.mem_nil_iff, or_false] at hii
  rcases hii with rfl | rfl | rfl <;>
    (rw [decide_eq_true_iff]
     simp only [AssemblyP1.CleanRAMRegisterFrame.preservesInstr]
     exact fun hh => h (by rw [hh]; decide))



/-- The `fhatInt` stage preserves every register it does not write. -/
theorem fhatCode_preserves {r : Reg}
    (h : r ∉ [AssemblyP1.Noisy5BLGuardRAM13.rXo, AssemblyP1.Noisy5BLGuardRAM13.rM,
      AssemblyP1.Noisy5BLGuardRAM13.rFp, AssemblyP1.Noisy5BLGuardRAM13.rF,
      AssemblyP1.Noisy5BLGuardRAM13.rOff, AssemblyP1.Noisy5BLGuardRAM13.rQ,
      AssemblyP1.Noisy5BLGuardRAM13.rJ, AssemblyP1.Noisy5BLGuardRAM13.rAdr,
      AssemblyP1.Noisy5BLGuardRAM13.rA, AssemblyP1.Noisy5BLGuardRAM13.rB,
      AssemblyP1.Noisy5BLGuardRAM13.rT, AssemblyP1.Noisy5BLGuardRAM13.rK,
      AssemblyP1.Noisy5BLGuardRAM13.rPar, AssemblyP1.Noisy5BLGuardRAM13.rTmp2,
      AssemblyP1.Noisy5BLGuardRAM13.rAccP, AssemblyP1.Noisy5BLGuardRAM13.rAccN,
      AssemblyP1.Noisy5BLGuardRAM13.rI, AssemblyP1.Noisy5BLGuardRAM13.rPtr]) :
    AssemblyP1.CleanRAMRegisterFrame.preserves r fhatCode := by
  have hW : r ∉ [AssemblyP1.Noisy5BLGuardRAM13.rXo, AssemblyP1.Noisy5BLGuardRAM13.rM,
      AssemblyP1.Noisy5BLGuardRAM13.rFp, AssemblyP1.Noisy5BLGuardRAM13.rF,
      AssemblyP1.Noisy5BLGuardRAM13.rOff, AssemblyP1.Noisy5BLGuardRAM13.rQ,
      AssemblyP1.Noisy5BLGuardRAM13.rJ, AssemblyP1.Noisy5BLGuardRAM13.rAdr,
      AssemblyP1.Noisy5BLGuardRAM13.rA, AssemblyP1.Noisy5BLGuardRAM13.rB,
      AssemblyP1.Noisy5BLGuardRAM13.rT, AssemblyP1.Noisy5BLGuardRAM13.rK,
      AssemblyP1.Noisy5BLGuardRAM13.rPar, AssemblyP1.Noisy5BLGuardRAM13.rTmp2,
      AssemblyP1.Noisy5BLGuardRAM13.rAccP, AssemblyP1.Noisy5BLGuardRAM13.rAccN] :=
    fun hh => h (List.mem_append_left _ hh)
  have hW0 : AssemblyP1.CleanRAMRegisterFrame.preserves r winStage0 :=
    winStage_preserves r hW
  have hW1 : AssemblyP1.CleanRAMRegisterFrame.preserves r winStage1 :=
    winStage_preserves r hW
  have hTail : AssemblyP1.CleanRAMRegisterFrame.preserves r (block readTail) :=
    AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by
      rw [List.all_eq_true]
      intro ii hii
      simp only [readTail, List.mem_cons, List.mem_nil_iff, or_false] at hii
      rcases hii with rfl | rfl <;>
        (rw [decide_eq_true_iff]
         simp only [AssemblyP1.CleanRAMRegisterFrame.preservesInstr]
         exact fun hh => h (by rw [hh]; decide)))
  have hInit : AssemblyP1.CleanRAMRegisterFrame.preserves r (block initBlock) := by
    apply AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests
    rw [List.all_eq_true]
    intro ii hii
    simp only [initBlock, List.mem_cons, List.mem_nil_iff, or_false] at hii
    rcases hii with rfl | rfl | rfl | rfl <;>
      (rw [decide_eq_true_iff]
       simp only [AssemblyP1.CleanRAMRegisterFrame.preservesInstr]
       exact fun hh => h (by rw [hh]; decide))
  exact ⟨hInit, ⟨hW0, ⟨hW1, hTail⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- **The composed multiplicity and numerator stage.**  From the flat read and
genome regions and the window start, the program runs the counting stage, the
`fhatInt` stage and the numerator stage in
`24 L^2 + 4 L + 9 + (n (56 L + 22) + 11) + 17 + 2` steps, leaving the
multiplicity `c` and the absolute numerator `d = |L fhatInt - c n B2|`. -/
theorem fhatCntDStage_runsW {L n u : ℕ} (st : State (width n L)) (hL : 2 ≤ L)
    (g : DNARead L) (rr : Fin n → DNARead L) (wv : Kmer L) (rb gb p : ℕ)
    (hn : 0 < n) (hF : GateFacts n L u) (hu : 3 ≤ u) (h17 : L ≤ 17) (hp : p < L)
    (hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩)
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (ctx : WinIn st L n g rr rb gb) (hP : regVal st rP = p)
    (hN : regVal st rN = n) (hRb : regVal st rRb = rb)
    (B2 : ℕ) (hB2 : regVal st rB2 = B2) (hB2def : B2 = 2 * 56 ^ (L - 1)) :
    ∃ t K, Runs (cntCode.seq (fhatCode.seq (block dCode))) st t K ∧
      K = (24 * L * L + 4 * L + 9) + (n * (56 * L + 22) + 11) + 17 + 2 ∧
      regVal t rC = countSmall (by omega : 0 < L) g
        (nodeWindow (L := L) (by omega : 0 < L) g ⟨p, hp⟩) ∧
      regVal t rdD = linD hn (by omega : 0 < L) hL g wv rr := by
  have fits : FhFits n L := AssemblyP1.Noisy5BLGuardRAM13.fhFits_of_gateFacts hF hL hu h17
  -- step 1: the counting stage
  obtain ⟨t1, K1, hrun1, hK1, hC1, hP1, hL1, hOne1, hTwo1, hGb1, _hAccP1, _hAccN1⟩ :=
    cntStage_runs st hL g p gb hp hGenW fits
      ⟨hP, ctx.hLr, ctx.hOne, ctx.hTwo, ctx.hGb, ctx.hGenome⟩
  have hC58_1 : regVal t1 rC58 = 58 :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun1
      (cntCode_preserves (r := rC58) (by decide)))).trans ctx.hC58
  have hmem1 : t1.mem = st.mem :=
    AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun1 (by
      unfold cntCode
      refine ⟨AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide), ?_⟩
      unfold cntOuterBody
      refine ⟨AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide), ?_, ?_⟩
      · unfold cntLoop
        exact AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide)
      · exact AssemblyP1.Noisy5BLGuardRAM6.memSafeCode_block (by decide))
  have hN1 : regVal t1 rN = n :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun1
      (cntCode_preserves (r := rN) (by decide)))).trans hN
  have hRb1 : regVal t1 rRb = rb :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun1
      (cntCode_preserves (r := rRb) (by decide)))).trans hRb
  have hB2_1 : regVal t1 rB2 = B2 :=
    (congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun1
      (cntCode_preserves (r := rB2) (by decide)))).trans hB2
  have hctx1 : WinIn t1 L n g rr rb gb :=
    ⟨hL1, hOne1, hTwo1, hC58_1, hGb1,
     by unfold ReadsFlat; intro i j; rw [hmem1]; exact ctx.hReads i j,
     by unfold GenomeFlat; intro j; rw [hmem1]; exact ctx.hGenome j⟩
  -- step 2: the fhatInt stage with bounds
  obtain ⟨t2, K2, hrun2, hK2, hPle, hNle, hdiff⟩ :=
    fhatStage_bounds_runs t1 hL g rr wv rb gb p fits hGenW hReadW hp hwv hctx1 hP1 hN1 hRb1
  have hC2 : regVal t2 rC = countSmall (by omega : 0 < L) g
      (nodeWindow (L := L) (by omega : 0 < L) g ⟨p, hp⟩) :=
    ((congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun2
      (fhatCode_preserves (r := rC) (by decide)))).trans hC1)
  have hL2 : regVal t2 rL = L :=
    ((congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun2
      (fhatCode_preserves (r := rL) (by decide)))).trans hL1)
  have hN2 : regVal t2 rN = n :=
    ((congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun2
      (fhatCode_preserves (r := rN) (by decide)))).trans hN1)
  have hB2_2 : regVal t2 rB2 = B2 :=
    ((congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun2
      (fhatCode_preserves (r := rB2) (by decide)))).trans hB2_1)
  have hcL : countSmall (by omega : 0 < L) g
      (nodeWindow (L := L) (by omega : 0 < L) g ⟨p, hp⟩) ≤ L :=
    AssemblyP1.Noisy5BLGuardCost.countSmall_le (by omega) g _
  -- step 3: the numerator stage
  obtain ⟨t3, hrun3, hD3⟩ :=
    dStage_runsW t2 hF hL hu h17 (regVal t2 rAccP) (regVal t2 rAccN)
      (countSmall (by omega : 0 < L) g (nodeWindow (L := L) (by omega : 0 < L) g ⟨p, hp⟩))
      B2 rfl rfl hC2 hN2 hL2 hB2_2 hB2def hPle hNle hcL
  refine ⟨t3, (24 * L * L + 4 * L + 9) + (n * (56 * L + 22) + 11) + 17 + 2, ?_, rfl, ?_, ?_⟩
  · have h := Runs.seq hrun1 (Runs.seq hrun2 hrun3)
    rw [hK1, hK2] at h
    have hcost : 1 + (24 * L * L + 4 * L + 9) + (1 + (n * (56 * L + 22) + 11) + 17) =
        (24 * L * L + 4 * L + 9) + (n * (56 * L + 22) + 11) + 17 + 2 := by ring
    rwa [hcost] at h
  · rw [show regVal t3 rC = regVal t2 rC from
        congrArg Fin.val (AssemblyP1.CleanRAMRegisterFrame.run_frame hrun3
          (by unfold dCode
              exact AssemblyP1.Noisy5BLGuardRAM5.preserves_of_dests (by decide)))]
    exact hC2
  · rw [hD3]
    unfold linD
    have harg : (↑L * (↑(regVal t2 rAccP) - ↑(regVal t2 rAccN)) -
          ↑(countSmall (by omega : 0 < L) g (nodeWindow (L := L) (by omega : 0 < L) g ⟨p, hp⟩)) *
            ↑n * ↑B2) =
        (diffSmall hn (by omega : 0 < L) hL g wv rr).num := by
      rw [hdiff, ← hwv]
      unfold diffSmall
      rw [hB2def]
    rw [harg]

/-! ## Strong-gate wrappers (statements preserved) -/

set_option maxHeartbeats 800000 in
theorem mul_L_lt_width {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L)
    (hu : 3 ≤ u) (h17 : L ≤ 17) {P : ℕ} (hPle : P ≤ n * (2 * 59 ^ (L - 1))) :
    P * L < 2 ^ width n L :=
  mul_L_lt_widthW (GateFacts.of_gate hgate hL hu) hL hu h17 hPle

set_option maxHeartbeats 800000 in
theorem eTerm_lt_width {n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L)
    (hu : 3 ≤ u) (h17 : L ≤ 17) {N c B2 : ℕ}
    (hNle : N ≤ n * (2 * 59 ^ (L - 1))) (hcL : c ≤ L)
    (hB2def : B2 = 2 * 56 ^ (L - 1)) :
    N * L + c * n * B2 < 2 ^ width n L :=
  eTerm_lt_widthW (GateFacts.of_gate hgate hL hu) hL hu h17 hNle hcL hB2def

set_option maxHeartbeats 800000 in
theorem dStage_runs {L n u : ℕ} (st : State (width n L)) (hgate : gate L u n = true)
    (hL : 2 ≤ L) (hu : 3 ≤ u) (h17 : L ≤ 17) (P N c B2 : ℕ)
    (hP : regVal st rAccP = P) (hN : regVal st rAccN = N)
    (hC : regVal st rC = c) (hNn : regVal st rN = n) (hLr : regVal st rL = L)
    (hB2 : regVal st rB2 = B2) (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hPle : P ≤ n * (2 * 59 ^ (L - 1)))
    (hNle : N ≤ n * (2 * 59 ^ (L - 1))) (hcL : c ≤ L) :
    ∃ t, Runs (block dCode) st t 17 ∧
      regVal t rdD = ((L : ℤ) * ((P : ℤ) - (N : ℤ)) - (c : ℤ) * (n : ℤ) * (B2 : ℤ)).natAbs :=
  dStage_runsW st (GateFacts.of_gate hgate hL hu) hL hu h17 P N c B2 hP hN hC hNn hLr hB2
    hB2def hPle hNle hcL

theorem fhatCntDStage_runs {L n u : ℕ} (st : State (width n L)) (hL : 2 ≤ L)
    (g : DNARead L) (rr : Fin n → DNARead L) (wv : Kmer L) (rb gb p : ℕ)
    (hn : 0 < n) (hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (hp : p < L)
    (hwv : wv = nodeWindow (by omega : 0 < L) g ⟨p, hp⟩)
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (ctx : WinIn st L n g rr rb gb) (hP : regVal st rP = p)
    (hN : regVal st rN = n) (hRb : regVal st rRb = rb)
    (B2 : ℕ) (hB2 : regVal st rB2 = B2) (hB2def : B2 = 2 * 56 ^ (L - 1)) :
    ∃ t K, Runs (cntCode.seq (fhatCode.seq (block dCode))) st t K ∧
      K = (24 * L * L + 4 * L + 9) + (n * (56 * L + 22) + 11) + 17 + 2 ∧
      regVal t rC = countSmall (by omega : 0 < L) g
        (nodeWindow (L := L) (by omega : 0 < L) g ⟨p, hp⟩) ∧
      regVal t rdD = linD hn (by omega : 0 < L) hL g wv rr :=
  fhatCntDStage_runsW st hL g rr wv rb gb p hn (GateFacts.of_gate hgate hL hu) hu h17 hp hwv
    hGenW hReadW ctx hP hN hRb B2 hB2 hB2def

end AssemblyP1.Noisy5BLGuardRAM14

