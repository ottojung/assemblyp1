import AssemblyP1.CleanRAMMachine
import AssemblyP1.CleanRAMSparseAccum
import AssemblyP1.CleanArrayBalance
import AssemblyP1.CleanRAMCallSites
import AssemblyP1.CleanGuardWordBounds
import AssemblyP1.CleanCounterWidth

/-!
# Fixed word-RAM graph balance update

Issue #506, clean model only.  This module proves the unsigned memory effect needed for a dense balance
update of the observed graph.  The source-level dense balance is
`CleanArrayBalance.updateTwo`: add the edge weight at the prefix endpoint and
subtract it at the suffix endpoint.

This is an operational refinement statement for the clean RAM model only.
It proves one fixed 6-instruction body performs the two-endpoint update on
flat addressed memory, with an exact frame (all other addresses unchanged).
It also records the signed magnitude bounds for rejected candidates.
A signed-offset encoding relation, and full scan are still required.

It does not claim a compiler correctness theorem for Lean, a full graph
balance loop, or a full end-to-end graph-prep proof, and it does not touch the
statistical estimator or the noisy model.
-/

set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphBalance

open CleanRAMMachine CleanRAMArithmetic
open CleanRAMSparseAccum CleanArrayBalance

/-! ## Registers -/

def rI : Reg := 0      -- first endpoint index / address
def rJ : Reg := 1      -- second endpoint index / address
def rW : Reg := 2      -- edge weight
def rVal : Reg := 3    -- loaded / updated cell value

/-! ## Fixed code -/

def updateInstrs : List Instr :=
  [.load rVal rI,
   .bin .add rVal rVal rW,
   .store rI rVal,
   .load rVal rJ,
   .bin .sub rVal rVal rW,
   .store rJ rVal]

def updateCode : Code := block updateInstrs

theorem updateInstrs_length : updateInstrs.length = 6 := by decide

theorem exec_update_mem {w : ℕ} (s : State w) :
    (execBlock updateInstrs s).mem =
      Function.update
        (Function.update s.mem (s.get rI)
          (encode w ((s.mem (s.get rI)).val + (s.get rW).val)))
        (s.get rJ)
        (encode w (((Function.update s.mem (s.get rI)
          (encode w ((s.mem (s.get rI)).val + (s.get rW).val))) (s.get rJ)).val
          - (s.get rW).val)) := by
  simp [execBlock, updateInstrs, Instr.exec, State.put, State.write, State.get,
    Bin.eval, rI,rJ,rW,rVal, CleanRAMArithmetic.add, CleanRAMArithmetic.sub]
  split_ifs with h
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
  · rfl


/-- One fixed 6-instruction body performs the two-endpoint balance update on
flat addressed memory when the two endpoints are distinct.  This is the unsigned memory operation needed to refine `updateTwo`: `+wt` at `i`, then `-wt` at `j`, with a frame
for all other memory cells. -/
theorem update_runs_distinct {w : ℕ} (s : State w) (i j wt vi vj : ℕ)
    (hij : i ≠ j)
    (hiw : i < 2^w) (hjw : j < 2^w) (hwt : wt < 2^w)
    (hvi : vi < 2^w) (hvj : vj < 2^w)
    (hi : regVal s rI = i)
    (hj : regVal s rJ = j)
    (hw : regVal s rW = wt)
    (hmi : s.mem (encode w i) = encode w vi)
    (hmj : s.mem (encode w j) = encode w vj)
    (_hadd : vi + wt < 2^w) (_hsub : wt ≤ vj) :
    ∃ t, Runs updateCode s t (2 * updateInstrs.length + 1) ∧
      t.mem (encode w i) = encode w (vi + wt) ∧
      t.mem (encode w j) = encode w (vj - wt) ∧
      (∀ addr, addr ≠ encode w i → addr ≠ encode w j → t.mem addr = s.mem addr) := by
  have hI : s.get rI = encode w i := get_of_regVal s rI i hi hiw
  have hJ : s.get rJ = encode w j := get_of_regVal s rJ j hj hjw
  have hW : s.get rW = encode w wt := get_of_regVal s rW wt hw hwt
  let t := execBlock updateInstrs s
  have hrun : Runs updateCode s t (2 * updateInstrs.length + 1) :=
    block_runs updateInstrs s
  have hencNe : encode w i ≠ encode w j := by
    intro h
    apply hij
    have hv := congrArg Fin.val h
    rwa [encode_exact _ _ hiw, encode_exact _ _ hjw] at hv
  have hmem : t.mem =
      Function.update
        (Function.update s.mem (encode w i) (encode w (vi + wt)))
        (encode w j) (encode w (vj - wt)) := by
    simp only [t, exec_update_mem, hI, hJ, hW, hmi]
    have hviwt : (encode w vi).val + (encode w wt).val = vi + wt := by
      rw [encode_exact _ _ hvi, encode_exact _ _ hwt]
    have hmid : (Function.update s.mem (encode w i) (encode w ((encode w vi).val + (encode w wt).val)))
        (encode w j) = encode w vj := by
      rw [hviwt, Function.update_of_ne hencNe.symm, hmj]
    rw [hmid, hviwt]
    have hvjwt : (encode w vj).val - (encode w wt).val = vj - wt := by
      rw [encode_exact _ _ hvj, encode_exact _ _ hwt]
    rw [hvjwt]
  refine ⟨t, hrun, ?_, ?_, ?_⟩
  · rw [hmem, Function.update_of_ne hencNe, Function.update_self]
  · rw [hmem, Function.update_self]
  · intro addr hAi hAj
    rw [hmem, Function.update_of_ne hAj, Function.update_of_ne hAi]

/-- A self-loop adds and subtracts the same weight at one cell. The
intermediate addition must fit; the final memory is exactly unchanged. -/
theorem update_runs_same {w : ℕ} (s : State w) (i wt vi : ℕ)
    (hiw : i < 2^w) (hwt : wt < 2^w) (hvi : vi < 2^w)
    (hi : regVal s rI = i) (hj : regVal s rJ = i)
    (hw : regVal s rW = wt) (hm : s.mem (encode w i) = encode w vi)
    (hadd : vi + wt < 2^w) :
    ∃ t, Runs updateCode s t (2 * updateInstrs.length + 1) ∧ t.mem = s.mem := by
  have hI := get_of_regVal s rI i hi hiw
  have hJ := get_of_regVal s rJ i hj hiw
  have hW := get_of_regVal s rW wt hw hwt
  refine ⟨execBlock updateInstrs s,block_runs updateInstrs s,?_⟩
  rw [exec_update_mem,hI,hJ,hW,hm,encode_exact _ _ hvi,encode_exact _ _ hwt]
  rw [Function.update_self,encode_exact _ _ hadd]
  rw [Nat.add_sub_cancel]
  funext a
  by_cases he : a=encode w i
  · subst a
    rw [Function.update_self,hm]
  · rw [Function.update_of_ne he,Function.update_of_ne he]

/-- Actual word-fit for one graph balance update at an actual (possibly
rejected) candidate.  The bound comes from
`CleanRAMCallSites.balance_step_fits`, which is stated to include rejected
candidates and uses `filter_bound_fit` for the full n*h+h magnitude. -/
theorem actual_update_fits (L n h : ℕ) (vi : ℤ)
    (hL : 2 ≤ L) (hh : h ≤ n)
    (hviAbs : |vi| ≤ (n * h : ℕ)) :
    |vi + (h : ℤ)| < (2 ^ CleanRAMArithmetic.width n L : ℕ) ∧
    |vi - (h : ℤ)| < (2 ^ CleanRAMArithmetic.width n L : ℕ) := by
  refine ⟨?_, ?_⟩
  · have := (CleanRAMCallSites.balance_step_fits n L h vi (h : ℤ) hL hh hviAbs (by
      simp [abs_of_nonneg (by positivity : (0 : ℤ) ≤ (h : ℤ))])).1
    exact this
  · have := (CleanRAMCallSites.balance_step_fits n L h vi (h : ℤ) hL hh hviAbs (by
      simp [abs_of_nonneg (by positivity : (0 : ℤ) ≤ (h : ℤ))])).2
    exact this

#print axioms update_runs_distinct
#print axioms update_runs_same
#print axioms actual_update_fits

end AssemblyP1.CleanRAMGraphBalance
