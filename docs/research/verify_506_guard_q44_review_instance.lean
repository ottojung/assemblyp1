import AssemblyP1.Noisy5BLGuardRAM38

/-!
# Kernel-checked non-vacuity instance for the q44 review (#506, E43)

This file inhabits the hypotheses of the new endpoint
`AssemblyP1.Noisy5BLGuardRAM38.letterPassAt_runs` at concrete small values
(`w = 8`, `n = 2`, `L = 2`, reads at `rb = 100`, count table at `cb = 17`,
sums at `sb = 30`, square sums at `qb = 40`), so the review's claim that the
hypothesis set is not vacuous is itself kernel-checked.

The values are deliberately tiny: the two reads have length two and every
register or memory cell is either zero or a small numeral, so no large
`Finset` card or `List.ofFn` is ever evaluated by the kernel.

No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe` or `opaque` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM38

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM (rN rL rBase rCnt rSumBase rSqBase rOne rI
  ReadsFlat CntMem AccMem letterPass)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum)
open AssemblyP1.ResearchQuestions (DNA DNARead)

/-- The concrete state: the six registers used by `letterPassAt_runs` hold
`2, 2, 100, 17, 30, 40`, the read region `[100, 104)` holds the letter
`1` and every other cell is `0`. -/
def instState : State 8 :=
  { regs := fun r =>
      encode 8 (if r = rN then 2 else if r = rL then 2
        else if r = rBase then 100 else if r = rCnt then 17
        else if r = rSumBase then 30 else if r = rSqBase then 40 else 0)
    mem := fun x => if 100 ≤ x.val ∧ x.val < 104 then encode 8 1 else 0
    bits := [] }

/-- Two length-two reads, all letters `1`. -/
def instReads : Fin 2 → DNARead 2 := fun _ _ => ⟨1, by norm_num⟩

theorem inst_regN : regVal instState rN = 2 := by decide

theorem inst_regL : regVal instState rL = 2 := by decide

theorem inst_regBase : regVal instState rBase = 100 := by decide

theorem inst_regCnt : regVal instState rCnt = 17 := by decide

theorem inst_regSumBase : regVal instState rSumBase = 30 := by decide

theorem inst_regSqBase : regVal instState rSqBase = 40 := by decide

theorem inst_reads : ReadsFlat instState 100 instReads := by
  intro i j
  have hi : i.val < 2 := i.isLt
  have hj : j.val < 2 := j.isLt
  have hlt : 100 + i.val * 2 + j.val < 256 := by omega
  have hge : 100 ≤ 100 + i.val * 2 + j.val := by omega
  have hle : 100 + i.val * 2 + j.val < 104 := by omega
  show (if 100 ≤ (encode 8 (100 + i.val * 2 + j.val)).val ∧
      (encode 8 (100 + i.val * 2 + j.val)).val < 104 then encode 8 1 else 0) =
    encode 8 (instReads i j).val
  rw [encode_exact 8 _ hlt]
  simp [hge, hle, instReads]

theorem inst_cnt0 : CntMem instState 17 (fun _ => 0) := by
  intro a
  have ha : a.val < 4 := a.isLt
  have hlt : 17 + a.val < 256 := by omega
  have hout : ¬ (100 ≤ 17 + a.val ∧ 17 + a.val < 104) := by omega
  show (if 100 ≤ (encode 8 (17 + a.val)).val ∧
      (encode 8 (17 + a.val)).val < 104 then encode 8 1 else 0) = encode 8 0
  rw [encode_exact 8 _ hlt]
  simp [hout]
  rfl

theorem inst_acc0 : AccMem instState 30 40 (fun _ => 0) (fun _ => 0) := by
  constructor
  · intro a
    have ha : a.val < 4 := a.isLt
    have hlt : 30 + a.val < 256 := by omega
    have hout : ¬ (100 ≤ 30 + a.val ∧ 30 + a.val < 104) := by omega
    show (if 100 ≤ (encode 8 (30 + a.val)).val ∧
        (encode 8 (30 + a.val)).val < 104 then encode 8 1 else 0) = encode 8 0
    rw [encode_exact 8 _ hlt]
    simp [hout]
    rfl
  · intro a
    have ha : a.val < 4 := a.isLt
    have hlt : 40 + a.val < 256 := by omega
    have hout : ¬ (100 ≤ 40 + a.val ∧ 40 + a.val < 104) := by omega
    show (if 100 ≤ (encode 8 (40 + a.val)).val ∧
        (encode 8 (40 + a.val)).val < 104 then encode 8 1 else 0) = encode 8 0
    rw [encode_exact 8 _ hlt]
    simp [hout]
    rfl

/-- The endpoint's hypotheses are all inhabited at these values, hence the
hypothesis set is not vacuous; this is the full conclusion of
`letterPassAt_runs` at the instance. -/
theorem letterPassAt_runs_instance :
    ∃ t, Runs letterPass instState t (16 * (2 * 2) + 136 * 2 + 13) ∧
      AccMem t 30 40 (letterSum instReads) (letterSqSum instReads) ∧
      CntMem t 17 (fun _ => 0) ∧ regVal t rOne = 1 ∧
      regVal t rCnt = 17 ∧ regVal t rSumBase = 30 ∧ regVal t rSqBase = 40 ∧
      regVal t rL = 2 ∧ regVal t rI = 0 ∧ regVal t rN = 2 :=
  letterPassAt_runs instState instReads 100 17 30 40
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (Or.inr (by norm_num)) (Or.inr (by norm_num)) (Or.inr (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    inst_regN inst_regL inst_regBase inst_regCnt inst_regSumBase inst_regSqBase
    inst_reads inst_cnt0 inst_acc0

end AssemblyP1.Noisy5BLGuardRAM38
