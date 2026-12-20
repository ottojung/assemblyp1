import AssemblyP1.Noisy5BLGuardRAM39

/-!
# Kernel-checked non-vacuity instances for the q45 review (#506, E43)

Two instances.

* The new endpoint `letterPassAt_runs_frame` at genuinely small values
  (`w = 8`, `n = 2`, `L = 2`, reads at `rb = 100`, count table at `cb = 17`,
  sums at `sb = 30`, square sums at `qb = 40`): the q44 instance plus the
  disjunction and ordering hypotheses of the frame, concluding the full
  statement including the memory frame.
* The assembled endpoint `letterAcc_runs` at the smallest values the gate
  admits (`L = 2`, `u = 6`, `n = 200000000`), which inhabits `LayoutW`,
  `UWordFits`, `17 <= n * L` and `GuardIn20W` at `guardState` jointly.  The
  `Runs` conclusion is only type-checked, never evaluated, and no `Finset`
  card or `List.ofFn` over the 200000000 reads is ever computed.

No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe` or `opaque` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM39

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM (rN rL rBase rCnt rSumBase rSqBase rOne rI
  ReadsFlat CntMem AccMem letterPass UWordFits)
open AssemblyP1.Noisy5BLGuardRAM30
  (GuardIn20W LayoutW cbW qBaseW gBaseW rbW gbW bndBaseW guardState)
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.ResearchQuestions (DNA DNARead)

/-! ## 1. The letter pass with a frame, at `w = 8`, `n = 2`, `L = 2` -/

/-- The concrete state: the six registers used by the pass hold
`2, 2, 100, 17, 30, 40`, the read region `[100, 104)` holds the letter `1`
and every other cell is `0`. -/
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

/-- The hypotheses of `letterPassAt_runs_frame` are all inhabited at these
values, and the endpoint's full conclusion (including the frame) follows. -/
theorem letterPassAt_runs_frame_instance :
    ∃ t, Runs letterPass instState t (16 * (2 * 2) + 136 * 2 + 13) ∧
      AccMem t 30 40 (letterSum instReads) (letterSqSum instReads) ∧
      CntMem t 17 (fun _ => 0) ∧ regVal t rOne = 1 ∧
      regVal t rCnt = 17 ∧ regVal t rSumBase = 30 ∧ regVal t rSqBase = 40 ∧
      regVal t rL = 2 ∧ regVal t rI = 0 ∧ regVal t rN = 2 ∧
      (∀ x : Word 8, (∀ b : DNA, x ≠ encode 8 (17 + b.val)) →
        (∀ b : DNA, x ≠ encode 8 (30 + b.val)) →
        (∀ b : DNA, x ≠ encode 8 (40 + b.val)) → t.mem x = instState.mem x) :=
  letterPassAt_runs_frame instState instReads 100 17 30 40
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (Or.inr (by norm_num)) (Or.inr (by norm_num)) (Or.inr (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    inst_regN inst_regL inst_regBase inst_regCnt inst_regSumBase inst_regSqBase
    inst_reads inst_cnt0 inst_acc0

/-! ## 2. The assembled endpoint at the smallest values the gate admits -/

/-- `LayoutW`, `UWordFits` and `17 <= n * L` hold jointly at `L = 2`,
`u = 6`, `n = 200000000`, and `GuardIn20W` holds at `guardState`; hence the
hypotheses of `letterAcc_runs` are inhabited and the endpoint applies. -/
example : True := by
  have hgate : gate 2 6 200000000 = true := by decide
  have hF : GateFacts 200000000 2 6 := GateFacts.of_gate hgate (by norm_num) (by norm_num)
  have hLa : LayoutW 200000000 2 6 :=
    AssemblyP1.Noisy5BLGuardRAM30.layoutW_facts hF (by norm_num)
  have hUF : UWordFits 200000000 2 :=
    AssemblyP1.Noisy5BLGuardRAM.uWordFits_of_gate hgate (by norm_num) (by norm_num)
  let g : DNARead 2 := fun _ => ⟨0, by norm_num⟩
  let rr : Fin 200000000 → DNARead 2 := fun _ _ => ⟨0, by norm_num⟩
  have hG : GuardIn20W (guardState 200000000 2 6 (2 * 56 ^ (2 - 1))
      (rbW 200000000 2 6) (gbW 200000000 2 6) cbW (gBaseW 200000000 2 6)
      (qBaseW 200000000 2) (bndBaseW 200000000 2 6) g rr) 2 200000000 6
      (2 * 56 ^ (2 - 1)) (rbW 200000000 2 6) (gbW 200000000 2 6) cbW
      (gBaseW 200000000 2 6) (qBaseW 200000000 2) (bndBaseW 200000000 2 6) g rr :=
    AssemblyP1.Noisy5BLGuardRAM32.guardIn20W_at hF (by norm_num)
  have h := letterAcc_runs hLa hUF (by norm_num) hG
  trivial

end AssemblyP1.Noisy5BLGuardRAM39
