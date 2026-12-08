import AssemblyP1.CleanIndexedEuler

/-! Executable one-pass balance accumulation (partial).

One left fold over an explicit edge list updates both endpoints of each
edge. The fold lemma below is kernel-checked: the accumulated value at a
vertex is the weighted sum of incident out-edges minus that of in-edges.

Remaining gap: bridging `List` sums to `Finset` sums and the stack-based
Hierholzer transition are not yet formalized here. -/

namespace AssemblyP1.CleanIndexedBalance

open Finset SourceFaithfulIs ResearchQuestions
open PopulationReduction OrientedRigidity CleanIndexedEuler
open scoped Classical BigOperators

variable {L : ℕ}

/-- One edge updates the balance at its two endpoints. -/
def updateBalance (q : DNARead L → ℕ) (acc : DNARead (L - 1) → ℤ)
    (e : DNARead L) : DNARead (L - 1) → ℤ :=
  fun v => acc v + (if winPrefix e = v then (q e : ℤ) else 0) -
    (if winSuffix e = v then (q e : ℤ) else 0)

/-- Executable single-pass balance array over an explicit edge list. -/
def balanceList (l : List (DNARead L)) (q : DNARead L → ℕ) :
    DNARead (L - 1) → ℤ :=
  l.foldl (updateBalance q) (fun _ => 0)

/-- Weighted sum over a filtered list. -/
def filterSum (f : DNARead L → ℤ) (p : DNARead L → Prop) [DecidablePred p]
    (l : List (DNARead L)) : ℤ :=
  ((l.filter p).map f).sum

/-- The one-pass fold computes the out-minus-in weighted sums at every
vertex. -/
theorem fold_balance_from (l : List (DNARead L)) (q : DNARead L → ℕ)
    (acc : DNARead (L - 1) → ℤ) (v : DNARead (L - 1)) :
    (l.foldl (updateBalance q) acc) v = acc v +
      filterSum (fun e => (q e : ℤ)) (fun e => winPrefix e = v) l -
      filterSum (fun e => (q e : ℤ)) (fun e => winSuffix e = v) l := by
  induction l generalizing acc with
  | nil => simp [filterSum]
  | cons e l ih =>
      rw [List.foldl_cons, ih (updateBalance q acc e)]
      unfold updateBalance filterSum
      by_cases hp : winPrefix e = v <;> by_cases hs : winSuffix e = v <;>
        simp [hp, hs] <;> ring

#print axioms fold_balance_from

end AssemblyP1.CleanIndexedBalance
