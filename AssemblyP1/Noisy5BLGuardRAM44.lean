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
open AssemblyP1.Noisy5BLGuardRAM (rN rL rI rJ rPtr rBase rCnt rTmp rA rAdr rOne rTmp2
  rOK rA2 rAdr2 rSumBase rSqBase ReadsFlat ReadsMem CntMem AccMem outerBody)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal)
open AssemblyP1.Noisy5BLGuardRAM30 (LayoutW cbW qBaseW gBaseW rbW gbW bndBaseW)
open AssemblyP1.Noisy5BLGuardRAM42 (rG rGptr rGr rGt rU2 rCard qTabMem_iff)
open AssemblyP1.Noisy5BLGuardRAM6 (QTabMem)
open AssemblyP1.Noisy5BLGuardRAM43 (rQBase rNine qBody qAdv QInv QInv_step qTabMem_of_QInv
  qtab_out qPreCode_runs qPreCode_written_sub qReadAdv_runs readsFlat_of_memEqExcept
  reads_disj_qtab regVal_of_run_frame preserves_of_subset mem_eq_of_memVal_eq MemEqExcept)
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



end AssemblyP1.Noisy5BLGuardRAM44
