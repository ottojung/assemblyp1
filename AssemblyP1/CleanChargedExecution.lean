import AssemblyP1.CleanEndToEndVisits

/-! Source-level charged execution of the concrete rule. The result field
is exactly the executable estimator; the cost field is a ghost charge,
not an additional pass required by the estimator. A phase charge may
overcount early exits (and candidate realizations not selected).
This is not a semantics of Lean's compiler or garbage collector. -/
set_option autoImplicit false
namespace AssemblyP1.CleanChargedExecution
open SourceFaithfulIs ResearchQuestions
open CleanConcreteComposition CleanExplicitOutput CleanEndToEndVisits
open CleanMainComposition CleanNearIndex CleanRealizableGuard CleanWeightedRealizer
open CleanBinaryInput CleanExecutableShortcut CleanExecutableContract
open CleanLinearRuntime CleanFullEstimator CleanTripleSplit CleanACRotation
open CleanFullLength CleanWorkAccounting

structure Charged (α : Type) where
  val : α
  visits : ℕ

/-- The base stage, including the capped decoder and the real main guard. -/
def baseTrace (L n : ℕ) (bs : List Bool) (r : Fin n → DNARead L) :
    Charged DNAGenome :=
  let d := decodeCapped n bs
  if MainGuard L n d.1 then
    let rr := resize (splitLen_eq n) r
    let x := block1 rr
    let y := block2 rr
    let z := block3 rr
    ⟨main (indexer minStart) (guarded graphPrep) realize L n (d.1+4) x y z,
      d.2+mainVisits L n (d.1+4) x y z⟩
  else ⟨CleanStatisticalTheorem.fallback L,d.2⟩

theorem baseTrace_val (L n : ℕ) (bs : List Bool) (r : Fin n → DNARead L) :
    (baseTrace L n bs r).val=baseBits (main (indexer minStart)
      (guarded graphPrep) realize) L n bs r := by
  unfold baseTrace baseBits baseRuleExec runMain
  dsimp only
  split_ifs <;> rfl

theorem baseTrace_cost (L n : ℕ) (bs : List Bool) (r : Fin n → DNARead L) :
    (baseTrace L n bs r).visits=
      (decodeCapped n bs).2+
        if MainGuard L n (decodeCapped n bs).1 then
          let rr := resize (splitLen_eq n) r
          mainVisits L n ((decodeCapped n bs).1+4) (block1 rr) (block2 rr) (block3 rr)
        else 0 := by
  unfold baseTrace
  dsimp only
  split_ifs <;> simp

theorem baseTrace_resize (L a b : ℕ) (bs : List Bool)
    (h : a=b) (r : Fin b → DNARead L) :
    baseTrace L a bs (resize h r)=baseTrace L b bs r := by
  subst a
  rfl

/-- Use the same shortcut predicate and data split as completeBits.
The shortcut returns the first read without decoding confidence. -/
def genomeTrace (L n : ℕ) (bs : List Bool) (r : Fin n → DNARead L) :
    Charged DNAGenome :=
  if hL : 0<L then
    if hn : 0<n then
      let rr := resize (by omega : 1+(n-1)=n) r
      let u := rr (Fin.castAdd (n-1) 0)
      if allRotate hL u (fun i : Fin (n-1) => rr (Fin.natAdd 1 i)) then
        ⟨readGenome hL u,shortcutVisits L n r⟩
      else
        let b := baseTrace L (1+(n-1)) bs rr
        ⟨b.val,shortcutVisits L n r+b.visits⟩
    else ⟨CleanStatisticalTheorem.fallback L,shortcutVisits L n r⟩
  else ⟨CleanStatisticalTheorem.fallback L,shortcutVisits L n r⟩

theorem genomeTrace_val (L n : ℕ) (bs : List Bool) (r : Fin n → DNARead L) :
    (genomeTrace L n bs r).val=concreteClean L n bs r := by
  unfold genomeTrace concreteClean concreteIndexed concrete completeBits
  split_ifs with hL hn
  · unfold CleanACRotation.compose
    dsimp only
    split_ifs <;> try rfl
    exact baseTrace_val _ _ _ _
  · rfl
  · rfl

/-- The trace carries the true main and shortcut control flow. The cost
bound does not assume that the shortcut or any subsequent test succeeds. -/
theorem genomeTrace_cost (L n : ℕ) (bs : List Bool) (r : Fin n → DNARead L) :
    (genomeTrace L n bs r).visits ≤ shortcutVisits L n r+
      (if 0<n then (decodeCapped n bs).2 else 0)+
      (if MainGuard L n (decodeCapped n bs).1 then
        let rr := resize (splitLen_eq n) r
        mainVisits L n ((decodeCapped n bs).1+4) (block1 rr) (block2 rr) (block3 rr)
      else 0) := by
  unfold genomeTrace
  by_cases hL : 0<L
  · rw [dite_eq_left hL]
    by_cases hn : 0<n
    · rw [dite_eq_left hn]
      simp only [hn,ite_true]
      try dsimp only
      split
      · change shortcutVisits L n r ≤ _
        omega
      · have he : 1+(n-1)=n := by omega
        change shortcutVisits L n r+
          (baseTrace L (1+(n-1)) bs (resize he r)).visits ≤ _
        rw [baseTrace_resize,baseTrace_cost]
        try dsimp only
        omega
    · rw [dite_eq_right hn]
      change shortcutVisits L n r ≤ _
      omega
  · rw [dite_eq_right hL]
    change shortcutVisits L n r ≤ _
    omega

def execute (L n : ℕ) (bs : List Bool) (r : Input n L) : Charged (Array DNA) :=
  let g := genomeTrace L n bs (readAt r)
  let a := Array.ofFn g.val.sym
  ⟨a,g.visits+n*L+n+a.size+16⟩

theorem execute_val (L n : ℕ) (bs : List Bool) (r : Input n L) :
    (execute L n bs r).val=output bs r := by
  unfold execute output
  dsimp only
  rw [genomeTrace_val]

theorem execute_cost_le (L n : ℕ) (bs : List Bool) (r : Input n L) :
    (execute L n bs r).visits≤totalVisits L n bs r := by
  unfold execute totalVisits
  dsimp only
  have h := genomeTrace_cost L n bs (readAt r)
  dsimp only at h
  have hv := execute_val L n bs r
  unfold execute at hv
  dsimp only at hv
  rw [hv]
  omega

theorem execute_linear (L n : ℕ) (bs : List Bool) (r : Input n L)
    (hL : 2≤L) (hbs : bs=[] ∨ ∃ rest,bs=true::rest) :
    (execute L n bs r).visits≤20096*(n*L+L) := by
  have h := totalVisits_le L n bs r hL hbs
  exact (execute_cost_le _ _ _ _).trans h

#print axioms execute_val
#print axioms execute_cost_le
#print axioms execute_linear
end AssemblyP1.CleanChargedExecution
