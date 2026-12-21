import AssemblyP1.Noisy5BLGuardRAM43

/-!
# Preprocessing the derived tables of the guard, part 9: the group body and
the group loop of the `(Q)` table (#506 milestone 3, exactly
`epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM43.lean` proved the group setup (`qPreCode_runs`,
cost `87`), the table invariant `QInv` with its step `QInv_step` and the
assembly `qTabMem_of_QInv`, and the read loop plus pointer advance of one
group (`qReadAdv_runs`, cost `(16 L + 136) * |qGroup j| + 7`).  This module
assembles them:

* `qBody_runs`: the group body `qBody = qPreCode; readLoop; qAdv` runs in
  `(16 L + 136) * |qGroup j| + 95` steps, advances `QInv` by one group,
  `rG` by one and `rGr` down by one, and preserves the read family and the
  zeroed count table;
* `qTabLoop_runs`: the loop `qTabLoop = loop rGr qBody` over all groups from
  a partial table `QInv j` runs in
  `(16 L + 136) * sum of the remaining group cardinalities + 96 * (GQ u - j)`
  steps and produces `QTabMem`;
* `qTabCode_runs`: the concrete builder from the bundle cells.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM44

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.CleanRAMRegisterFrame (preserves)
open AssemblyP1.Noisy5BLGuardRAM (rN rL rI rJ rPtr rBase rCnt rTmp rA rAdr rOne rTmp2
  rOK rA2 rAdr2 rSumBase rSqBase ReadsFlat ReadsMem CntMem AccMem outerBody)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw SBw_add_lt_width)
open AssemblyP1.Noisy5BLGuardRAM19 (cellRb ldList ldList_length ldList_spec ldList_preserves rLdTmp)
open AssemblyP1.Noisy5BLGuardRAM38 (zero4 zero4_runs)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val bin_add_val bin_mul_val regVal_execBlock_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM4 (mov_val)
open AssemblyP1.Noisy5BLGuardRAM14 (regVal_exec_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM6 (execBlock_append)
open AssemblyP1.Noisy5BLGuardRAM30 (GuardIn20W LayoutW cbW qBaseW gBaseW rbW gbW bndBaseW)
open AssemblyP1.Noisy5BLGuardRAM42 (rG rGptr rGr rGt rU2 rCard qTabMem_iff)
open AssemblyP1.Noisy5BLGuardRAM6 (QTabMem)
open AssemblyP1.Noisy5BLGuardRAM43 (rQBase rNine qBody qAdv QInv QInv_zero QInv_step
  qTabMem_of_QInv qtab_out qPreCode_runs qPreCode_written_sub qReadAdv_runs
  readsFlat_of_memEqExcept reads_disj_qtab regVal_of_run_frame preserves_of_subset
  mem_eq_of_memVal_eq MemEqExcept memEqExcept_trans memEqExcept_weaken)
open AssemblyP1.Noisy5BLGuardPsi (GQ qGroup qStart qStop)
open AssemblyP1.Noisy5BLGuardQ5 (qGroup_card sum_qGroup_card)
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.ResearchQuestions (DNARead)

/-! ## 1. The group body -/

/-- The invariant is carried across a memory frame that avoids the old table
words. -/
theorem QInv_frame {w n L u : ℕ} {s t : State w} {qbase : ℕ} {rr : Fin n → DNARead L}
    {j : ℕ} {P : ℕ → Prop} (hInv : QInv s qbase u rr j) (hFrame : MemEqExcept s t P)
    (hOut : ∀ k, k < 9 * j → qbase + k < 2 ^ w ∧ ¬ P (qbase + k)) :
    QInv t qbase u rr j := by
  intro k hk
  exact (mem_eq_of_memVal_eq (hFrame _ (hOut k hk).1 (hOut k hk).2)).trans (hInv k hk)

/-- **The group body.**  From the state at the start of group `j` (invariant
`QInv j`, `rG = j`, `rGr = GQ u - j`, the read family and the zeroed count
table), the body `qPreCode; readLoop; qAdv` runs in
`(16 L + 136) * |qGroup j| + 95` steps, advances the invariant to `j + 1`,
`rG` to `j + 1` and `rGr` down by one, and preserves the read family and the
zeroed count table. -/
theorem qBody_runs {n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u) (hL2 : 2 ≤ L)
    (s : State (width n L)) (rr : Fin n → DNARead L) (j : ℕ) (hj : j < GQ u)
    (hReads : ReadsFlat s (rbW n L u) rr)
    (hG : regVal s rG = j) (hGr : regVal s rGr = GQ u - j)
    (hGt : regVal s rGt = GQ u) (hQb : regVal s rQBase = qBaseW n L)
    (hNine : regVal s rNine = 9) (hBase : regVal s rBase = rbW n L u)
    (hLr : regVal s rL = L) (hNr : regVal s rN = n) (hOne : regVal s rOne = 1)
    (hCnt0 : CntMem s cbW (fun _ => 0))
    (hInv : QInv s (qBaseW n L) u rr j) :
    ∃ t, Runs qBody s t ((16 * L + 136) * (qGroup n (GQ u) j).card + 95) ∧
      QInv t (qBaseW n L) u rr (j + 1) ∧
      regVal t rG = j + 1 ∧ regVal t rGr = GQ u - (j + 1) ∧
      regVal t rGt = GQ u ∧ regVal t rQBase = qBaseW n L ∧
      regVal t rNine = 9 ∧ regVal t rBase = rbW n L u ∧
      regVal t rL = L ∧ regVal t rN = n ∧ regVal t rOne = 1 ∧
      ReadsFlat t (rbW n L u) rr ∧ CntMem t cbW (fun _ => 0) := by
  obtain ⟨s1, hPre, hI1, hPtr1, _hGptr1, _hAdr1, hCntR1, hSumB1, hSqB1, hCnt01, hAcc01,
      hCard01, hMemPre⟩ :=
    qPreCode_runs hF hLa hL2 s j hj hG hGt hQb hNine hBase hLr hNr hOne hCnt0
  have hReads1 : ReadsFlat s1 (rbW n L u) rr :=
    readsFlat_of_memEqExcept hReads hMemPre (by have := hLa.hRbW; omega)
      (fun x hx1 hx2 => reads_disj_qtab hLa j hj x hx1 hx2)
  have hkeep : ∀ r : Reg,
      r ∉ [rCard, rTmp, rTmp2, rPtr, rI, rGptr, rAdr, rCnt, rSumBase, rSqBase] →
      regVal s1 r = regVal s r :=
    fun r hr => regVal_of_run_frame hPre (preserves_of_subset qPreCode_written_sub hr)
  have hG1 : regVal s1 rG = j := (hkeep rG (by decide)).trans hG
  have hGr1 : regVal s1 rGr = GQ u - j := (hkeep rGr (by decide)).trans hGr
  have hGt1 : regVal s1 rGt = GQ u := (hkeep rGt (by decide)).trans hGt
  have hQb1 : regVal s1 rQBase = qBaseW n L := (hkeep rQBase (by decide)).trans hQb
  have hNine1 : regVal s1 rNine = 9 := (hkeep rNine (by decide)).trans hNine
  have hBase1 : regVal s1 rBase = rbW n L u := (hkeep rBase (by decide)).trans hBase
  have hLr1 : regVal s1 rL = L := (hkeep rL (by decide)).trans hLr
  have hNr1 : regVal s1 rN = n := (hkeep rN (by decide)).trans hNr
  have hOne1 : regVal s1 rOne = 1 := (hkeep rOne (by decide)).trans hOne
  have hInv1 : QInv s1 (qBaseW n L) u rr j :=
    QInv_frame hInv hMemPre (fun k hk => qtab_out hF hLa hL2 hj hk)
  obtain ⟨s2, hRead, hG2, hGr2, hGt2, hQb2, hNine2, hBase2, hLr2, hNr2, hOne2, _hAcc2,
      hCnt2, hCard2, hSum2, hSq2, hFrame2⟩ :=
    qReadAdv_runs hF hLa hL2 s1 rr j hj hReads1 hG1 hGr1 hGt1 hQb1 hNine1 hBase1 hLr1 hNr1
      hOne1 hCntR1 hSumB1 hSqB1 hCnt01 hAcc01 hCard01 hPtr1 hI1
  have hInv2 : QInv s2 (qBaseW n L) u rr (j + 1) :=
    QInv_step (P := fun y => (qBaseW n L + 9 * j ≤ y ∧ y < qBaseW n L + 9 * j + 9) ∨
      (cbW ≤ y ∧ y < cbW + 4)) hInv1 hFrame2 (fun k hk => qtab_out hF hLa hL2 hj hk)
      hCard2 hSum2 hSq2
  have hReads2 : ReadsFlat s2 (rbW n L u) rr :=
    readsFlat_of_memEqExcept hReads1 hFrame2 (by have := hLa.hRbW; omega)
      (fun x hx1 hx2 => reads_disj_qtab hLa j hj x hx1 hx2)
  refine ⟨s2, ?_, hInv2, hG2, hGr2, hGt2, hQb2, hNine2, hBase2, hLr2, hNr2, hOne2,
    hReads2, hCnt2⟩
  have hAll := Runs.seq hPre hRead
  have hcost : 1 + 87 + ((16 * L + 136) * (qGroup n (GQ u) j).card + 7) =
      (16 * L + 136) * (qGroup n (GQ u) j).card + 95 := by ring
  exact hcost ▸ hAll

/-! ## 2. The group loop -/

/-- The loop over the `(Q)` groups: `qBody` until `rGr` reaches `0`. -/
def qTabLoop : Code := .loop rGr qBody

/-- **The group loop, generalized.**  From group index `j` with `m` groups left
(`j + m = GQ u`), the loop runs in
`(16 L + 136) * (sum of the `m` group cardinalities) + 96 m + 1` steps,
finishes the invariant at `j + m`, and leaves `rG = j + m`, `rGr = 0`, the
read family and the zeroed count table. -/
theorem qTabLoop_aux {n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u) (hL2 : 2 ≤ L)
    (rr : Fin n → DNARead L) (m : ℕ) :
    ∀ (s : State (width n L)) (j : ℕ), j + m = GQ u →
      ReadsFlat s (rbW n L u) rr →
      regVal s rG = j → regVal s rGr = m →
      regVal s rGt = GQ u → regVal s rQBase = qBaseW n L →
      regVal s rNine = 9 → regVal s rBase = rbW n L u →
      regVal s rL = L → regVal s rN = n → regVal s rOne = 1 →
      CntMem s cbW (fun _ => 0) → QInv s (qBaseW n L) u rr j →
      ∃ t, Runs qTabLoop s t
          ((16 * L + 136) * (∑ i ∈ Finset.range m, (qGroup n (GQ u) (j + i)).card) +
            96 * m + 1) ∧
        QInv t (qBaseW n L) u rr (j + m) ∧
        regVal t rG = j + m ∧ regVal t rGr = 0 ∧
        regVal t rGt = GQ u ∧ regVal t rQBase = qBaseW n L ∧
        regVal t rNine = 9 ∧ regVal t rBase = rbW n L u ∧
        regVal t rL = L ∧ regVal t rN = n ∧ regVal t rOne = 1 ∧
        ReadsFlat t (rbW n L u) rr ∧ CntMem t cbW (fun _ => 0) := by
  induction m with
  | zero =>
      intro s j hj hReads hG hGr hGt hQb hNine hBase hLr hNr hOne hCnt hInv
      have hGr0 : regVal s rGr = 0 := by rw [hGr]
      refine ⟨s, ?_, ?_, ?_, hGr0, hGt, hQb, hNine, hBase, hLr, hNr, hOne,
        hReads, hCnt⟩
      · have hc : (16 * L + 136) * (∑ i ∈ Finset.range 0, (qGroup n (GQ u) (j + i)).card) +
            96 * 0 + 1 = 1 := by simp
        rw [hc]
        show Runs (.loop rGr qBody) s s 1
        exact Runs.done hGr0
      · rw [Nat.add_zero]; exact hInv
      · rw [Nat.add_zero]; exact hG
  | succ m ih =>
      intro s j hj hReads hG hGr hGt hQb hNine hBase hLr hNr hOne hCnt hInv
      have hjlt : j < GQ u := by omega
      have hGrQ : regVal s rGr = GQ u - j := by rw [hGr]; omega
      obtain ⟨t1, hBody, hInv1, hG1, hGr1, hGt1, hQb1, hNine1, hBase1, hLr1, hNr1, hOne1,
          hReads1, hCnt1⟩ :=
        qBody_runs hF hLa hL2 s rr j hjlt hReads hG hGrQ hGt hQb hNine hBase hLr hNr hOne hCnt hInv
      have hGr1' : regVal t1 rGr = m := by
        have : GQ u - (j + 1) = m := by omega
        rw [hGr1, this]
      obtain ⟨t2, hRest, hInv2, hG2, hGr2, hGt2, hQb2, hNine2, hBase2, hLr2, hNr2, hOne2,
          hReads2, hCnt2⟩ :=
        ih t1 (j + 1) (by omega) hReads1 hG1 hGr1' hGt1 hQb1 hNine1 hBase1 hLr1 hNr1 hOne1 hCnt1 hInv1
      have hne : regVal s rGr ≠ 0 := by rw [hGr]; omega
      have hsum : (∑ i ∈ Finset.range (m + 1), (qGroup n (GQ u) (j + i)).card) =
          (qGroup n (GQ u) j).card +
            ∑ i ∈ Finset.range m, (qGroup n (GQ u) (j + 1 + i)).card := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero]
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [show j + (i + 1) = j + 1 + i by omega]
      have hcost : 1 + ((16 * L + 136) * (qGroup n (GQ u) j).card + 95) +
          ((16 * L + 136) * (∑ i ∈ Finset.range m, (qGroup n (GQ u) (j + 1 + i)).card) +
            96 * m + 1) =
          (16 * L + 136) * (∑ i ∈ Finset.range (m + 1), (qGroup n (GQ u) (j + i)).card) +
            96 * (m + 1) + 1 := by
        rw [hsum]
        ring
      have hInv2' : QInv t2 (qBaseW n L) u rr (j + (m + 1)) := by
        rw [show j + (m + 1) = j + 1 + m by omega]
        exact hInv2
      have hG2' : regVal t2 rG = j + (m + 1) := by rw [hG2]; omega
      refine ⟨t2, ?_, hInv2', hG2', hGr2, hGt2, hQb2, hNine2, hBase2, hLr2, hNr2, hOne2,
        hReads2, hCnt2⟩
      exact hcost ▸ Runs.more hne hBody hRest

/-- **The group loop from a zeroed table.**  From `rG = 0`, `rGr = GQ u`,
`QInv 0` and the bundle registers, the loop runs in
`(16 L + 136) * n + 96 * GQ u + 1` steps and builds the whole `(Q)` table. -/
theorem qTabLoop_runs {n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u) (hL2 : 2 ≤ L)
    (s : State (width n L)) (rr : Fin n → DNARead L)
    (hReads : ReadsFlat s (rbW n L u) rr)
    (hG : regVal s rG = 0) (hGr : regVal s rGr = GQ u)
    (hGt : regVal s rGt = GQ u) (hQb : regVal s rQBase = qBaseW n L)
    (hNine : regVal s rNine = 9) (hBase : regVal s rBase = rbW n L u)
    (hLr : regVal s rL = L) (hNr : regVal s rN = n) (hOne : regVal s rOne = 1)
    (hCnt0 : CntMem s cbW (fun _ => 0))
    (hInv : QInv s (qBaseW n L) u rr 0) :
    ∃ t, Runs qTabLoop s t ((16 * L + 136) * n + 96 * GQ u + 1) ∧
      QTabMem t (qBaseW n L) n L u rr ∧
      regVal t rG = GQ u ∧ regVal t rGr = 0 ∧
      regVal t rGt = GQ u ∧ regVal t rQBase = qBaseW n L ∧
      regVal t rNine = 9 ∧ regVal t rBase = rbW n L u ∧
      regVal t rL = L ∧ regVal t rN = n ∧ regVal t rOne = 1 ∧
      ReadsFlat t (rbW n L u) rr ∧ CntMem t cbW (fun _ => 0) := by
  obtain ⟨t, hrun, hInv', hG', hGr', hGt', hQb', hNine', hBase', hLr', hNr', hOne',
      hReads', hCnt'⟩ :=
    qTabLoop_aux hF hLa hL2 rr (GQ u) s 0 (by omega) hReads hG hGr hGt hQb hNine hBase hLr hNr
      hOne hCnt0 hInv
  have hGQpos : 0 < GQ u := AssemblyP1.Noisy5BLGuardPsi.GQ_pos u
  have hsum : (∑ i ∈ Finset.range (GQ u), (qGroup n (GQ u) i).card) = n := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (qGroup n (GQ u) i).card) (GQ u)]
    exact sum_qGroup_card hGQpos
  have hsum0 : (∑ i ∈ Finset.range (GQ u), (qGroup n (GQ u) (0 + i)).card) = n := by
    simpa using hsum
  have hG0 : regVal t rG = GQ u := by
    rw [hG']; exact Nat.zero_add (GQ u)
  have hInv0 : QInv t (qBaseW n L) u rr (GQ u) := by
    rw [Nat.zero_add] at hInv'
    exact hInv'
  refine ⟨t, ?_, qTabMem_of_QInv hInv0, hG0, hGr', hGt', hQb', hNine', hBase', hLr', hNr',
    hOne', hReads', hCnt'⟩
  rw [hsum0] at hrun
  exact hrun



/-! ## 3. The concrete table builder -/

/-- The loads of the builder: the four bundle cells into their registers. -/
def qTabLoad (n L : ℕ) : List Instr :=
  ldList [(rQBase, SBw n L + 2), (rBase, cellRb), (rU2, SBw n L + 5), (rAdr, SBw n L + 0)]

/-- The arithmetic of the builder: constants and `GQ u = 6 (u + 2) + 13`. -/
def qTabArith : List Instr :=
  [.imm rOne 1, .imm rTmp 0, .imm rNine 9, .imm rG 0,
   .imm rTmp2 6, .bin .mul rGt rU2 rTmp2, .imm rTmp2 13, .bin .add rGt rGt rTmp2,
   .mov rGr rGt]

/-- The concrete `(Q)` table builder: load the cells, set the registers,
zero the count table and run the group loop. -/
def qTabCode (n L : ℕ) : Code :=
  .seq (.seq (block (qTabLoad n L)) (block qTabArith)) (.seq (block zero4) qTabLoop)

theorem qTabArith_length : qTabArith.length = 9 := rfl

/-- **The loads.**  The four cells land in their registers in `17` steps and
nothing else changes. -/
theorem qTabLoad_runs {n L u : ℕ} (s : State (width n L))
    (hQBase : memVal s (SBw n L + 2) = qBaseW n L)
    (hRbCell : memVal s cellRb = rbW n L u)
    (hU2 : memVal s (SBw n L + 5) = u + 2)
    (hCbCell : memVal s (SBw n L + 0) = cbW) :
    ∃ t, Runs (block (qTabLoad n L)) s t 17 ∧
      regVal t rQBase = qBaseW n L ∧ regVal t rBase = rbW n L u ∧
      regVal t rU2 = u + 2 ∧ regVal t rAdr = cbW ∧ t.mem = s.mem ∧
      regVal t rL = regVal s rL ∧ regVal t rN = regVal s rN := by
  let xs : List (Reg × ℕ) :=
    [(rQBase, SBw n L + 2), (rBase, cellRb), (rU2, SBw n L + 5), (rAdr, SBw n L + 0)]
  let v : Reg → ℕ := fun r =>
    if r = rQBase then qBaseW n L else if r = rBase then rbW n L u else
      if r = rU2 then u + 2 else cbW
  have hxs : qTabLoad n L = ldList xs := rfl
  have hfit : ∀ a, (∃ r, (r, a) ∈ xs) → a < 2 ^ width n L := by
    intro a ha
    obtain ⟨r, hr⟩ := ha
    simp only [xs, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact SBw_add_lt_width n L 2 (by norm_num)
    · exact lt_pow_width (n := n) (L := L) (c := 3) (by norm_num)
    · exact SBw_add_lt_width n L 5 (by norm_num)
    · exact SBw_add_lt_width n L 0 (by norm_num)
  have hm : ∀ r a, (r, a) ∈ xs → memVal s a = v r := by
    intro r a hr
    simp only [xs, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [v, ite_true]; exact hQBase
    · simp only [v, ite_true]; exact hRbCell
    · simp only [v]; exact hU2
    · simp only [v]; exact hCbCell
  obtain ⟨hval, hmem⟩ := ldList_spec s xs v
    (by simp only [xs]; show [rQBase, rBase, rU2, rAdr].Nodup; decide)
    (by simp only [xs]; show rLdTmp ∉ [rQBase, rBase, rU2, rAdr]; decide)
    hfit hm
  refine ⟨execBlock (ldList xs) s, ?_, ?_, ?_, ?_, ?_, hmem, ?_, ?_⟩
  · have h := block_runs (ldList xs) s
    rw [ldList_length] at h
    exact h
  · exact hval rQBase (SBw n L + 2) (by simp [xs])
  · exact hval rBase cellRb (by simp [xs])
  · exact hval rU2 (SBw n L + 5) (by simp [xs])
  · exact hval rAdr (SBw n L + 0) (by simp [xs])
  · exact regVal_of_run_frame (block_runs (ldList xs) s)
      (ldList_preserves xs (by decide) (by simp only [xs]; show rL ∉ [rQBase, rBase, rU2, rAdr]; decide))
  · exact regVal_of_run_frame (block_runs (ldList xs) s)
      (ldList_preserves xs (by decide) (by simp only [xs]; show rN ∉ [rQBase, rBase, rU2, rAdr]; decide))

/-- **The arithmetic.**  From `rU2 = u + 2` the block sets the constants and
`rGt = rGr = GQ u` in `19` steps, touching no memory. -/
theorem qTabArith_runs {n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u)
    (s : State (width n L)) (hU2 : regVal s rU2 = u + 2) :
    ∃ t, Runs (block qTabArith) s t 19 ∧
      regVal t rOne = 1 ∧ regVal t rTmp = 0 ∧ regVal t rNine = 9 ∧
      regVal t rG = 0 ∧ regVal t rGt = GQ u ∧ regVal t rGr = GQ u ∧
      regVal t rU2 = u + 2 ∧ t.mem = s.mem ∧
      (∀ r : Reg, r ∉ [rOne, rTmp, rNine, rG, rTmp2, rGt, rGr] → regVal t r = regVal s r) := by
  have hFQ := AssemblyP1.Noisy5BLGuardRAM5.qFits_of_gateFacts hF
  have hGQ : GQ u ≤ AssemblyP1.Noisy5BLGuardCost.Pw n L ^ 2 :=
    AssemblyP1.Noisy5BLGuardRAM6.GQ_le_pw2 hFQ
  have hGQeq : 6 * (u + 2) + 13 = GQ u := by unfold GQ; ring
  have hmul6 : (u + 2) * 6 < 2 ^ width n L := by
    have h1 : (u + 2) * 6 ≤ GQ u := by
      rw [mul_comm (u + 2) 6, ← hGQeq]
      omega
    exact lt_of_le_of_lt (le_trans h1 hGQ) hLa.hPw2W
  have hadd : (u + 2) * 6 + 13 < 2 ^ width n L := by
    have h1 : (u + 2) * 6 + 13 = GQ u := by rw [mul_comm (u + 2) 6]; exact hGQeq
    rw [h1]
    exact lt_of_le_of_lt hGQ hLa.hPw2W
  have h6w : 6 < 2 ^ width n L := by
    have : 6 < 2 ^ 128 := by norm_num
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num)
      (AssemblyP1.Noisy5BLGuardRAM15.width_ge_128 n L))
  have h9w : 9 < 2 ^ width n L := by
    have : 9 < 2 ^ 128 := by norm_num
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num)
      (AssemblyP1.Noisy5BLGuardRAM15.width_ge_128 n L))
  let a1 := (Instr.imm rOne 1).exec s
  let a2 := (Instr.imm rTmp 0).exec a1
  let a3 := (Instr.imm rNine 9).exec a2
  let a4 := (Instr.imm rG 0).exec a3
  let a5 := (Instr.imm rTmp2 6).exec a4
  let a6 := (Instr.bin .mul rGt rU2 rTmp2).exec a5
  let a7 := (Instr.imm rTmp2 13).exec a6
  let a8 := (Instr.bin .add rGt rGt rTmp2).exec a7
  let a9 := (Instr.mov rGr rGt).exec a8
  have hrun : Runs (block qTabArith) s a9 19 := by
    have h := block_runs qTabArith s
    have he : execBlock qTabArith s = a9 := rfl
    rw [he, qTabArith_length] at h
    exact h
  have h1one : regVal a1 rOne = 1 := imm_val s rOne 1 (by omega)
  have h2tmp : regVal a2 rTmp = 0 := imm_val a1 rTmp 0 (Nat.two_pow_pos _)
  have h3nine : regVal a3 rNine = 9 := imm_val a2 rNine 9 h9w
  have h4G : regVal a4 rG = 0 := imm_val a3 rG 0 (Nat.two_pow_pos _)
  have h5tmp2 : regVal a5 rTmp2 = 6 := imm_val a4 rTmp2 6 h6w
  have h5U2 : regVal a5 rU2 = u + 2 := by
    have h := regVal_execBlock_of_preserves
      [Instr.imm rOne 1, Instr.imm rTmp 0, Instr.imm rNine 9, Instr.imm rG 0,
        Instr.imm rTmp2 6] s rU2 (by decide)
    exact h.trans hU2
  have h6Gt : regVal a6 rGt = (u + 2) * 6 := by
    have h := bin_mul_val a5 rGt rU2 rTmp2 (u + 2) 6 h5U2 h5tmp2 hmul6
    show regVal a6 rGt = (u + 2) * 6
    rw [show a6 = (Instr.bin .mul rGt rU2 rTmp2).exec a5 from rfl, h]
  have h7tmp2 : regVal a7 rTmp2 = 13 := imm_val a6 rTmp2 13 (by omega)
  have h7Gt : regVal a7 rGt = (u + 2) * 6 := by
    rw [show regVal a7 rGt = regVal a6 rGt from
      regVal_exec_of_preserves a6 (Instr.imm rTmp2 13) rGt (by decide)]
    exact h6Gt
  have h8Gt : regVal a8 rGt = GQ u := by
    have h := bin_add_val a7 rGt rGt rTmp2 ((u + 2) * 6) 13 h7Gt h7tmp2 hadd
    show regVal a8 rGt = GQ u
    rw [show a8 = (Instr.bin .add rGt rGt rTmp2).exec a7 from rfl, h]
    rw [mul_comm (u + 2) 6]
    exact hGQeq
  have h9Gr : regVal a9 rGr = GQ u :=
    (mov_val a8 rGr rGt).trans h8Gt
  have h9Gt : regVal a9 rGt = GQ u := by
    rw [show regVal a9 rGt = regVal a8 rGt from
      regVal_exec_of_preserves a8 (Instr.mov rGr rGt) rGt (by decide)]
    exact h8Gt
  have h9U2 : regVal a9 rU2 = u + 2 := by
    have h := regVal_execBlock_of_preserves qTabArith s rU2 (by decide)
    exact h.trans hU2
  have hfinal (r : Reg) (hr : r ∉ [rOne, rTmp, rNine, rG, rTmp2, rGt, rGr]) :
      regVal a9 r = regVal s r :=
    regVal_of_run_frame hrun (preserves_of_subset (by decide) hr)
  have h9one : regVal a9 rOne = 1 := by
    rw [show regVal a9 rOne = regVal a1 rOne from
      (regVal_execBlock_of_preserves
        [Instr.imm rTmp 0, Instr.imm rNine 9, Instr.imm rG 0, Instr.imm rTmp2 6,
          Instr.bin .mul rGt rU2 rTmp2, Instr.imm rTmp2 13,
          Instr.bin .add rGt rGt rTmp2, Instr.mov rGr rGt] a1 rOne (by decide))]
    exact h1one
  have h9tmp : regVal a9 rTmp = 0 := by
    rw [show regVal a9 rTmp = regVal a2 rTmp from
      (regVal_execBlock_of_preserves
        [Instr.imm rNine 9, Instr.imm rG 0, Instr.imm rTmp2 6,
          Instr.bin .mul rGt rU2 rTmp2, Instr.imm rTmp2 13,
          Instr.bin .add rGt rGt rTmp2, Instr.mov rGr rGt] a2 rTmp (by decide))]
    exact h2tmp
  have h9nine : regVal a9 rNine = 9 := by
    rw [show regVal a9 rNine = regVal a3 rNine from
      (regVal_execBlock_of_preserves
        [Instr.imm rG 0, Instr.imm rTmp2 6,
          Instr.bin .mul rGt rU2 rTmp2, Instr.imm rTmp2 13,
          Instr.bin .add rGt rGt rTmp2, Instr.mov rGr rGt] a3 rNine (by decide))]
    exact h3nine
  have h9G : regVal a9 rG = 0 := by
    rw [show regVal a9 rG = regVal a4 rG from
      (regVal_execBlock_of_preserves
        [Instr.imm rTmp2 6, Instr.bin .mul rGt rU2 rTmp2, Instr.imm rTmp2 13,
          Instr.bin .add rGt rGt rTmp2, Instr.mov rGr rGt] a4 rG (by decide))]
    exact h4G
  exact ⟨a9, hrun, h9one, h9tmp, h9nine, h9G, h9Gt, h9Gr, h9U2, rfl, hfinal⟩

/-- **The concrete builder.**  From the four cells (and `rL = L`, `rN = n`),
the program loads the registers, zeroes the count table and builds the whole
`(Q)` table in `(16 L + 136) * n + 96 * GQ u + 55` steps. -/
theorem qTabCode_runs {n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u) (hL2 : 2 ≤ L)
    (s : State (width n L)) (rr : Fin n → DNARead L)
    (hReads : ReadsFlat s (rbW n L u) rr)
    (hQBase : memVal s (SBw n L + 2) = qBaseW n L)
    (hRbCell : memVal s cellRb = rbW n L u)
    (hU2 : memVal s (SBw n L + 5) = u + 2)
    (hCbCell : memVal s (SBw n L + 0) = cbW)
    (hLreg : regVal s rL = L) (hNreg : regVal s rN = n) :
    ∃ t, Runs (qTabCode n L) s t ((16 * L + 136) * n + 96 * GQ u + 55) ∧
      QTabMem t (qBaseW n L) n L u rr ∧
      regVal t rG = GQ u ∧ regVal t rGr = 0 ∧
      ReadsFlat t (rbW n L u) rr ∧ CntMem t cbW (fun _ => 0) := by
  obtain ⟨s1, hLoad, hQb1, hBase1, hU21, hAdr1, hMem1, hL1, hN1⟩ :=
    qTabLoad_runs (u := u) s hQBase hRbCell hU2 hCbCell
  obtain ⟨s2, hArith, hOne2, hTmp2, hNine2, hG2, hGt2, hGr2, hU22, hMem2, hkeep⟩ :=
    qTabArith_runs hF hLa s1 hU21
  have hL2' : regVal s2 rL = L := (hkeep rL (by decide)).trans (hL1.trans hLreg)
  have hN2' : regVal s2 rN = n := (hkeep rN (by decide)).trans (hN1.trans hNreg)
  have hAdr2 : regVal s2 rAdr = cbW := hkeep rAdr (by decide) |>.trans hAdr1
  have hQb2 : regVal s2 rQBase = qBaseW n L := hkeep rQBase (by decide) |>.trans hQb1
  have hBase2 : regVal s2 rBase = rbW n L u := hkeep rBase (by decide) |>.trans hBase1
  -- zeroing the count table
  obtain ⟨s3, hZero, hZeroVal, hAdr3, hOne3, hTmp3, hZeroFrame⟩ :=
    zero4_runs s2 cbW hAdr2 hOne2 hTmp2 (by have := hLa.hCb4; exact this)
  have hG3 : regVal s3 rG = 0 :=
    (regVal_of_run_frame hZero (by decide : preserves rG (block zero4))).trans hG2
  have hGr3 : regVal s3 rGr = GQ u :=
    (regVal_of_run_frame hZero (by decide : preserves rGr (block zero4))).trans hGr2
  have hGt3 : regVal s3 rGt = GQ u :=
    (regVal_of_run_frame hZero (by decide : preserves rGt (block zero4))).trans hGt2
  have hQb3 : regVal s3 rQBase = qBaseW n L :=
    (regVal_of_run_frame hZero (by decide : preserves rQBase (block zero4))).trans hQb2
  have hNine3 : regVal s3 rNine = 9 :=
    (regVal_of_run_frame hZero (by decide : preserves rNine (block zero4))).trans hNine2
  have hBase3 : regVal s3 rBase = rbW n L u :=
    (regVal_of_run_frame hZero (by decide : preserves rBase (block zero4))).trans hBase2
  have hL3 : regVal s3 rL = L :=
    (regVal_of_run_frame hZero (by decide : preserves rL (block zero4))).trans hL2'
  have hN3 : regVal s3 rN = n :=
    (regVal_of_run_frame hZero (by decide : preserves rN (block zero4))).trans hN2'
  have hCnt3 : CntMem s3 cbW (fun _ => 0) := by
    intro a
    apply Fin.ext
    exact hZeroVal a
  have hReads3 : ReadsFlat s3 (rbW n L u) rr := by
    have hFrameAll : MemEqExcept s s3 (fun x => cbW ≤ x ∧ x < cbW + 4) := by
      have h1 : MemEqExcept s s1 (fun _ => False) := by
        intro x hx _
        show memVal s1 x = memVal s x
        show (s1.mem (encode (width n L) x)).val = (s.mem (encode (width n L) x)).val
        rw [hMem1]
      have h2 : MemEqExcept s1 s2 (fun _ => False) := by
        intro x hx _
        show memVal s2 x = memVal s1 x
        show (s2.mem (encode (width n L) x)).val = (s1.mem (encode (width n L) x)).val
        rw [hMem2]
      have h12 : MemEqExcept s s2 (fun _ => False) :=
        memEqExcept_weaken (fun x hx => by rcases hx with h | h <;> exact h)
          (memEqExcept_trans h1 h2)
      exact memEqExcept_weaken (fun x hx => by
        rcases hx with h | h
        · exact False.elim h
        · exact h) (memEqExcept_trans h12 hZeroFrame)
    exact readsFlat_of_memEqExcept hReads hFrameAll (by have := hLa.hRbW; omega)
      (fun x hx1 hx2 hx => by
        have := AssemblyP1.Noisy5BLGuardRAM43.cb_le_rb hLa
        omega)
  obtain ⟨t, hLoop, hTab, hGT, hGrT, hGtT, hQbT, hNineT, hBaseT, hLrT, hNrT, hOneT, hReadsT,
      hCntT⟩ :=
    qTabLoop_runs hF hLa hL2 s3 rr hReads3 hG3 hGr3 hGt3 hQb3 hNine3 hBase3 hL3 hN3 hOne3 hCnt3
      (QInv_zero s3 (qBaseW n L) u rr)
  refine ⟨t, ?_, hTab, hGT, hGrT, hReadsT, hCntT⟩
  have hAll := Runs.seq (Runs.seq hLoad hArith) (Runs.seq hZero hLoop)
  have hcost : 1 + (1 + 17 + 19) + (1 + 15 + ((16 * L + 136) * n + 96 * GQ u + 1)) =
      (16 * L + 136) * n + 96 * GQ u + 55 := by ring
  exact hcost ▸ hAll

/-- **The builder from the bundle.**  From `GuardIn20W` at the concrete
layout, the concrete builder runs in `(16 L + 136) * n + 96 * GQ u + 55`
steps and produces the `(Q)` table, leaving the count table zeroed. -/
theorem qTab_pre_bundle_runs {n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u)
    (hL2 : 2 ≤ L) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (h : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) :
    ∃ t, Runs (qTabCode n L) st t ((16 * L + 136) * n + 96 * GQ u + 55) ∧
      QTabMem t (qBaseW n L) n L u rr ∧
      regVal t rG = GQ u ∧ regVal t rGr = 0 ∧
      ReadsFlat t (rbW n L u) rr ∧ CntMem t cbW (fun _ => 0) :=
  qTabCode_runs hF hLa hL2 st rr h.hReads h.hQBase h.hMemRb h.hU2 h.hCb h.hL h.hN

end AssemblyP1.Noisy5BLGuardRAM44


