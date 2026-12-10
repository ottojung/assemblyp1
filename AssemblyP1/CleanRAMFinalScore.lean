import AssemblyP1.CleanRAMSparseAccum
import AssemblyP1.CleanRAMNumeric
import AssemblyP1.CleanSparseCoverageScore
import AssemblyP1.CleanScoreWordBounds
import AssemblyP1.CleanRAMCallSites

/-! Final mass check and signed score for the clean sparse accumulator.

The scan (a separate module) leaves the unsigned covered mass and dot
product in registers 3 and 4. This module refines the remaining source
computation in `CleanSparseCoverageScore.sparseScore`:

* if the accumulated mass differs from the holdout read count `m`, the
  result is `none` (the ok flag stays zero);
* otherwise compute the penalty `m * logs h + 6 * h * logs 2` with exact
  unsigned word arithmetic, and return `dot - penalty` in sign-magnitude
  form (a sign flag plus a magnitude word).

All operations are fixed `Instr`s of `CleanRAMMachine`; `Arith`/`calculate`
in `CleanRAMNumeric` is only the refinement bookkeeping for straight-line
arithmetic. The full accumulation loop is a separate assignment.

Register map (chosen outside the scan's 0-10):

- 3 mass, 4 dot (produced by the scan);
- 11 `m`, 12 `h`, 13 `logs h`, 14 `logs 2` (supplied by the driver);
- 15 the fixed constant six, 16 `m * logs h`, 17 `6 * h`,
  18 `6 * h * logs 2`, 19 the penalty;
- 20 output magnitude, 21 output sign (1 means negative),
  22 ok flag (1 means `some`), 23 the comparison `dot < penalty`.
-/

set_option autoImplicit false
namespace AssemblyP1.CleanRAMFinalScore
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanSparseCoverageScore CleanScoreWordBounds CleanScoreWidth CleanCounterWidth
open CleanTableCost CleanRAMCallSites

/-- Mass check: register 22 becomes one exactly when the scanned mass
equals the holdout count `m`. -/
def check : List Arith := [.bin .eq 22 3 11]

/-- Penalty and sign comparison, run only when the mass check succeeded.
Register 19 is `m * logs h + 6 * h * logs 2`; register 23 is one exactly
when `dot` is smaller than the penalty. -/
def compute : List Arith :=
  [.bin .mul 16 11 13,
   .imm 15 6,
   .bin .mul 17 15 12,
   .bin .mul 18 17 14,
   .bin .add 19 16 18,
   .bin .lt 23 4 19]

/-- `dot < penalty`: the score is negative, magnitude `penalty - dot`. -/
def negative : List Arith := [.bin .sub 20 19 4, .imm 21 1]

/-- `penalty ≤ dot`: the score is nonnegative, magnitude `dot - penalty`. -/
def positive : List Arith := [.bin .sub 20 4 19, .imm 21 0]

/-- The fixed program: mass check, then penalty and sign-magnitude score.
On a failed mass check it does nothing and the ok flag remains zero. -/
def code : Code :=
  .seq (block (check.map Arith.instr))
    (.branch 22
      (.seq (block (compute.map Arith.instr))
        (.branch 23
          (block (negative.map Arith.instr))
          (block (positive.map Arith.instr))))
      .skip)

/-- The observable output: `none` when the ok flag is zero, otherwise the
sign-magnitude pair as an integer. Zero has both encodings. -/
def readOut {w : ℕ} (s : State w) : Option ℤ :=
  if (s.get 22).val = 1 then
    some (if (s.get 21).val = 1 then -((s.get 20).val : ℤ) else ((s.get 20).val : ℤ))
  else none

/-- The mass-check block is three charged steps and leaves every other
register unchanged. -/
theorem check_runs {w : ℕ} (s : State w) (mass m : ℕ)
    (h1 : 1 < 2^w) (h3 : regVal s 3 = mass) (h11 : regVal s 11 = m) :
    ∃ t, Runs (block (check.map Arith.instr)) s t 3 ∧
      regVal t 22 = (if mass = m then 1 else 0) ∧
      (∀ q, q ≠ 22 → regVal t q = regVal s q) ∧
      t.mem = s.mem ∧ t.bits = s.bits := by
  have hsafe : Safe w check (regVal s) := by
    simp [check, Safe, Arith.result, natEval, h3, h11]
    split_ifs <;> omega
  obtain ⟨t, hrun, hv, hmem, hbits⟩ := block_refines check s hsafe
  refine ⟨t, by simpa [check] using hrun, ?_, ?_, hmem, hbits⟩
  · rw [hv]
    simp [check, calculate, Arith.result, Arith.update, Arith.dst, natEval, h3, h11]
  · intro q hq
    rw [hv]
    simp [check, calculate, Arith.result, Arith.update, Arith.dst, hq]

/-- The penalty block: exact unsigned products and their sum, then the
sign comparison. Every intermediate has an explicit word fit. -/
theorem compute_runs {w : ℕ} (s : State w) (dot m h lh l2 : ℕ)
    (h4 : regVal s 4 = dot) (h11 : regVal s 11 = m) (h12 : regVal s 12 = h)
    (h13 : regVal s 13 = lh) (h14 : regVal s 14 = l2)
    (hmlh : m * lh < 2^w) (h6 : 6 < 2^w) (h6h : 6 * h < 2^w)
    (h6hl2 : 6 * h * l2 < 2^w) (hpen : m * lh + 6 * h * l2 < 2^w) :
    ∃ t, Runs (block (compute.map Arith.instr)) s t 13 ∧
      regVal t 19 = m * lh + 6 * h * l2 ∧
      regVal t 23 = (if dot < m * lh + 6 * h * l2 then 1 else 0) ∧
      regVal t 4 = dot ∧ regVal t 22 = regVal s 22 ∧
      regVal t 20 = regVal s 20 ∧
      t.mem = s.mem ∧ t.bits = s.bits := by
  have hsafe : Safe w compute (regVal s) := by
    simp [compute, Safe, Arith.result, Arith.update, Arith.dst, natEval,
      Function.update_self, Function.update_of_ne, h4, h11, h12, h13, h14]
    refine ⟨hmlh, h6, h6h, h6hl2, hpen, ?_⟩
    split_ifs <;> omega
  obtain ⟨t, hrun, hv, hmem, hbits⟩ := block_refines compute s hsafe
  refine ⟨t, by simpa [compute] using hrun, ?_, ?_, ?_, ?_, ?_, hmem, hbits⟩
  · rw [hv]
    simp [compute, calculate, Arith.result, Arith.update, Arith.dst, natEval,
      h4, h11, h12, h13, h14]
  · rw [hv]
    simp [compute, calculate, Arith.result, Arith.update, Arith.dst, natEval,
      h4, h11, h12, h13, h14]
  · rw [hv]
    simp [compute, calculate, Arith.result, Arith.update, Arith.dst, natEval,
      h4, h11, h12, h13, h14]
  · rw [hv]
    simp [compute, calculate, Arith.result, Arith.update, Arith.dst, natEval,
      h4, h11, h12, h13, h14]
  · rw [hv]
    simp [compute, calculate, Arith.result, Arith.update, Arith.dst, natEval,
      h4, h11, h12, h13, h14]

/-- Negative branch: `dot < penalty`, so the magnitude is `penalty - dot`
and the sign flag is one. -/
theorem negative_runs {w : ℕ} (s : State w) (dot pen : ℕ)
    (h4 : regVal s 4 = dot) (h19 : regVal s 19 = pen)
    (hlt : dot < pen) (h1 : 1 < 2^w) :
    ∃ t, Runs (block (negative.map Arith.instr)) s t 5 ∧
      regVal t 20 = pen - dot ∧ regVal t 21 = 1 ∧
      regVal t 22 = regVal s 22 ∧ t.mem = s.mem ∧ t.bits = s.bits := by
  have hpen : pen < 2 ^ w := h19 ▸ (s.get 19).isLt
  have hsafe : Safe w negative (regVal s) := by
    simp [negative, Safe, Arith.result, natEval, h4, h19]
    refine ⟨by omega, ?_⟩
    intro hz; subst w; simp at h1
  obtain ⟨t, hrun, hv, hmem, hbits⟩ := block_refines negative s hsafe
  refine ⟨t, by simpa [negative] using hrun, ?_, ?_, ?_, hmem, hbits⟩
  · rw [hv]
    simp [negative, calculate, Arith.result, Arith.update, Arith.dst, natEval, h4, h19]
  · rw [hv]
    simp [negative, calculate, Arith.result, Arith.update, Arith.dst, natEval,
      h4, h19]
  · rw [hv]
    simp [negative, calculate, Arith.result, Arith.update, Arith.dst, natEval, h4, h19]

/-- Positive branch: `penalty ≤ dot`, so the magnitude is `dot - penalty`
and the sign flag is zero. -/
theorem positive_runs {w : ℕ} (s : State w) (dot pen : ℕ)
    (h4 : regVal s 4 = dot) (h19 : regVal s 19 = pen)
    (hle : pen ≤ dot) (_h1 : 1 < 2^w) :
    ∃ t, Runs (block (positive.map Arith.instr)) s t 5 ∧
      regVal t 20 = dot - pen ∧ regVal t 21 = 0 ∧
      regVal t 22 = regVal s 22 ∧ t.mem = s.mem ∧ t.bits = s.bits := by
  have hdot : dot < 2 ^ w := h4 ▸ (s.get 4).isLt
  have hsafe : Safe w positive (regVal s) := by
    simp [positive, Safe, Arith.result, natEval, h4, h19]
    omega
  obtain ⟨t, hrun, hv, hmem, hbits⟩ := block_refines positive s hsafe
  refine ⟨t, by simpa [positive] using hrun, ?_, ?_, ?_, hmem, hbits⟩
  · rw [hv]
    simp [positive, calculate, Arith.result, Arith.update, Arith.dst, natEval, h4, h19]
  · rw [hv]
    simp [positive, calculate, Arith.result, Arith.update, Arith.dst, natEval, h4, h19]
  · rw [hv]
    simp [positive, calculate, Arith.result, Arith.update, Arith.dst, natEval, h4, h19]

/-- Reading a negative sign-magnitude output gives the exact source value. -/
theorem readOut_negative {w : ℕ} (t : State w) (logs : ℕ → ℕ) (m h : ℕ)
    (xs : List (ℕ × ℕ)) (dot pen : ℕ)
    (h22 : regVal t 22 = 1) (h21 : regVal t 21 = 1)
    (h20 : regVal t 20 = pen - dot)
    (hdot : (dot : ℤ) = (accumulate logs xs).2)
    (hmass : (accumulate logs xs).1 = m)
    (hpen : (pen : ℤ) = (m : ℤ) * (logs h : ℤ) + 6 * (h : ℤ) * (logs 2 : ℤ))
    (hlt : dot < pen) :
    readOut t = sparseScore logs m h xs := by
  have hout : readOut t =
      some ((dot : ℤ) - (m : ℤ) * (logs h : ℤ) - 6 * (h : ℤ) * (logs 2 : ℤ)) := by
    have h22' : (t.get 22).val = 1 := h22
    have h21' : (t.get 21).val = 1 := h21
    have h20' : (t.get 20).val = pen - dot := h20
    simp [readOut, h22', h21', h20']
    rw [Nat.cast_sub hlt.le, hpen]
    ring
  rw [hout]
  have hs : sparseScore logs m h xs =
      some ((dot : ℤ) - (m : ℤ) * (logs h : ℤ) - 6 * (h : ℤ) * (logs 2 : ℤ)) := by
    unfold sparseScore
    simp only
    simp [hmass, hdot]
  rw [hs]

/-- Reading a nonnegative sign-magnitude output gives the exact source
value. -/
theorem readOut_positive {w : ℕ} (t : State w) (logs : ℕ → ℕ) (m h : ℕ)
    (xs : List (ℕ × ℕ)) (dot pen : ℕ)
    (h22 : regVal t 22 = 1) (h21 : regVal t 21 = 0)
    (h20 : regVal t 20 = dot - pen)
    (hdot : (dot : ℤ) = (accumulate logs xs).2)
    (hmass : (accumulate logs xs).1 = m)
    (hpen : (pen : ℤ) = (m : ℤ) * (logs h : ℤ) + 6 * (h : ℤ) * (logs 2 : ℤ))
    (hle : pen ≤ dot) :
    readOut t = sparseScore logs m h xs := by
  have hout : readOut t =
      some ((dot : ℤ) - (m : ℤ) * (logs h : ℤ) - 6 * (h : ℤ) * (logs 2 : ℤ)) := by
    have h22' : (t.get 22).val = 1 := h22
    have h21' : (t.get 21).val = 0 := h21
    have h20' : (t.get 20).val = dot - pen := h20
    simp [readOut, h22', h21', h20']
    rw [Nat.cast_sub hle, hpen]
    ring
  rw [hout]
  have hs : sparseScore logs m h xs =
      some ((dot : ℤ) - (m : ℤ) * (logs h : ℤ) - 6 * (h : ℤ) * (logs 2 : ℤ)) := by
    unfold sparseScore
    simp only
    simp [hmass, hdot]
  rw [hs]

/-- The fixed program refines `sparseScore` exactly: the ok flag decides
`some`/`none` and the sign-magnitude pair carries the score. The five
fits are the actual arithmetic bounds; `dot` is a register word, so its
own fit is automatic. -/
theorem code_score {w : ℕ} (s : State w) (logs : ℕ → ℕ) (m h : ℕ)
    (xs : List (ℕ × ℕ))
    (hMass : regVal s 3 = (accumulate logs xs).1)
    (hDot : (regVal s 4 : ℤ) = (accumulate logs xs).2)
    (hM : regVal s 11 = m) (hH : regVal s 12 = h)
    (hLh : regVal s 13 = logs h) (hL2 : regVal s 14 = logs 2)
    (hmlh : m * logs h < 2 ^ w) (h6 : 6 < 2 ^ w) (h6h : 6 * h < 2 ^ w)
    (h6hl2 : 6 * h * logs 2 < 2 ^ w)
    (hpen : m * logs h + 6 * h * logs 2 < 2 ^ w) :
    ∃ t k, Runs code s t k ∧ readOut t = sparseScore logs m h xs ∧
      t.mem = s.mem ∧ t.bits = s.bits ∧
      k = (if (accumulate logs xs).1 = m then 25 else 6) := by
  have h1 : 1 < 2 ^ w := by omega
  obtain ⟨u, hu, h22u, hpresu, hmemu, hbitsu⟩ :=
    check_runs s (accumulate logs xs).1 m h1 hMass hM
  have hu4 : regVal u 4 = regVal s 4 := hpresu 4 (by decide)
  have hu11 : regVal u 11 = m := (hpresu 11 (by decide)).trans hM
  have hu12 : regVal u 12 = h := (hpresu 12 (by decide)).trans hH
  have hu13 : regVal u 13 = logs h := (hpresu 13 (by decide)).trans hLh
  have hu14 : regVal u 14 = logs 2 := (hpresu 14 (by decide)).trans hL2
  by_cases hm : (accumulate logs xs).1 = m
  · have h22u1 : regVal u 22 = 1 := by rw [h22u]; simp [hm]
    obtain ⟨v, hv, h19v, h23v, h4v, h22v, _h20v, hmemv, hbitsv⟩ :=
      compute_runs u (regVal s 4) m h (logs h) (logs 2) hu4 hu11 hu12 hu13 hu14
        hmlh h6 h6h h6hl2 hpen
    have h22v1 : regVal v 22 = 1 := h22v.trans h22u1
    have hpenZ : ((m * logs h + 6 * h * logs 2 : ℕ) : ℤ) =
        (m : ℤ) * (logs h : ℤ) + 6 * (h : ℤ) * (logs 2 : ℤ) := by
      push_cast
      ring
    by_cases hlt : regVal s 4 < m * logs h + 6 * h * logs 2
    · have h23v1 : regVal v 23 = 1 := by rw [h23v]; simp [hlt]
      obtain ⟨t, ht, h20t, h21t, h22t, hmemt, hbitst⟩ :=
        negative_runs v (regVal s 4) (m * logs h + 6 * h * logs 2) h4v h19v hlt h1
      have h22t1 : regVal t 22 = 1 := h22t.trans h22v1
      have hout : readOut t = sparseScore logs m h xs :=
        readOut_negative t logs m h xs (regVal s 4) (m * logs h + 6 * h * logs 2)
          h22t1 h21t h20t hDot hm hpenZ hlt
      have hinner : Runs (.branch 23 (block (negative.map Arith.instr))
          (block (positive.map Arith.instr))) v t 6 :=
        Runs.yes (by change regVal v 23 ≠ 0; rw [h23v1]; decide) ht
      have hyes : Runs (.seq (block (compute.map Arith.instr))
          (.branch 23 (block (negative.map Arith.instr))
            (block (positive.map Arith.instr)))) u t 20 :=
        Runs.seq hv hinner
      have hbranch : Runs (.branch 22
          (.seq (block (compute.map Arith.instr))
            (.branch 23 (block (negative.map Arith.instr))
              (block (positive.map Arith.instr)))) .skip) u t 21 :=
        Runs.yes (by change regVal u 22 ≠ 0; rw [h22u1]; decide) hyes
      refine ⟨t, 25, ?_, hout, hmemt.trans (hmemv.trans hmemu),
        hbitst.trans (hbitsv.trans hbitsu), ?_⟩
      · have hrun := Runs.seq hu hbranch
        simpa [code] using hrun
      · simp [hm]
    · have h23v0 : regVal v 23 = 0 := by rw [h23v]; simp [hlt]
      have hle : m * logs h + 6 * h * logs 2 ≤ regVal s 4 := by omega
      obtain ⟨t, ht, h20t, h21t, h22t, hmemt, hbitst⟩ :=
        positive_runs v (regVal s 4) (m * logs h + 6 * h * logs 2) h4v h19v hle h1
      have h22t1 : regVal t 22 = 1 := h22t.trans h22v1
      have hout : readOut t = sparseScore logs m h xs :=
        readOut_positive t logs m h xs (regVal s 4) (m * logs h + 6 * h * logs 2)
          h22t1 h21t h20t hDot hm hpenZ hle
      have hinner : Runs (.branch 23 (block (negative.map Arith.instr))
          (block (positive.map Arith.instr))) v t 6 :=
        Runs.no (by change regVal v 23 = 0; rw [h23v0]) ht
      have hyes : Runs (.seq (block (compute.map Arith.instr))
          (.branch 23 (block (negative.map Arith.instr))
            (block (positive.map Arith.instr)))) u t 20 :=
        Runs.seq hv hinner
      have hbranch : Runs (.branch 22
          (.seq (block (compute.map Arith.instr))
            (.branch 23 (block (negative.map Arith.instr))
              (block (positive.map Arith.instr)))) .skip) u t 21 :=
        Runs.yes (by change regVal u 22 ≠ 0; rw [h22u1]; decide) hyes
      refine ⟨t, 25, ?_, hout, hmemt.trans (hmemv.trans hmemu),
        hbitst.trans (hbitsv.trans hbitsu), ?_⟩
      · have hrun := Runs.seq hu hbranch
        simpa [code] using hrun
      · simp [hm]
  · have h22u0 : regVal u 22 = 0 := by rw [h22u]; simp [hm]
    refine ⟨u, 6, ?_, ?_, hmemu, hbitsu, ?_⟩
    · have hbranch : Runs (.branch 22
          (.seq (block (compute.map Arith.instr))
            (.branch 23 (block (negative.map Arith.instr))
              (block (positive.map Arith.instr)))) .skip) u u 2 :=
        Runs.no (by change regVal u 22 = 0; rw [h22u0]) (Runs.skip u)
      have hrun := Runs.seq hu hbranch
      simpa [code] using hrun
    · unfold readOut
      change (if regVal u 22 = 1 then some (if regVal u 21 = 1 then -((u.get 20).val : ℤ) else ((u.get 20).val : ℤ)) else none) = sparseScore logs m h xs
      rw [h22u0]
      simp [sparseScore, hm]
    · simp [hm]

#print axioms code_score
end AssemblyP1.CleanRAMFinalScore
