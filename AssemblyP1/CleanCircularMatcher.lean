import AssemblyP1.CleanMatcherCorrect
import AssemblyP1.CleanCertifiedScore

/-! Exact circular-window reporting using a single scan of length
G+L-1. Input reads and genome windows are represented by the same
fixed-alphabet list conversion. -/
namespace AssemblyP1.CleanCircularMatcher
open SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open CleanFixedTrie CleanACBuild CleanDictionaryMatcher CleanMatcherCorrect

def readWord {L : ℕ} (w : DNARead L) : List Letter := List.ofFn w

@[simp] theorem readWord_len {L : ℕ} (w : DNARead L) :
    (readWord w).length=L := List.length_ofFn

theorem readWord_injective (L : ℕ) : Function.Injective (@readWord L) :=
  List.ofFn_injective

def circularText (D : DNAGenome) (L : ℕ) : List Letter :=
  List.ofFn (fun i : Fin (D.len+L-1) => D.cycl i.val)

@[simp] theorem circularText_len (D : DNAGenome) (L : ℕ) :
    (circularText D L).length=D.len+L-1 := List.length_ofFn

/-- No equality oracle for circular words is needed: the window is the
length-L suffix of the scanned prefix ending at its final base. -/
theorem circular_slice (D : DNAGenome) (L : ℕ) (hL : 0< L)
    (r : Fin D.len) :
    ((circularText D L).take (r.val+L)).drop r.val=readWord (D.window L r) := by
  have hcap : r.val+L≤(circularText D L).length := by
    rw [circularText_len]
    have := r.isLt
    omega
  apply List.ext_getElem
  · rw [List.length_drop,List.length_take,Nat.min_eq_left hcap,readWord_len]
    omega
  · intro i hi hj
    rw [List.getElem_drop,List.getElem_take]
    simp [circularText,readWord,List.getElem_ofFn,Genome.window]

def reportCircular (m : Matcher) (D : DNAGenome) (L : ℕ) : List (Option Entry) :=
  (run m (circularText D L)).drop (L-1)

theorem reportCircular_length (m : Matcher) (D : DNAGenome) (L : ℕ) (hL : 0<L) :
    (reportCircular m D L).length=D.len := by
  unfold reportCircular
  rw [List.length_drop,run_length,circularText_len]
  have := D.len_pos
  omega

/-- Precisely one report for each start around the genome. The shared
dictionary can miss a window; that absence is represented by none. -/
theorem reportCircular_at (xs : List (Block × List Letter)) (L : ℕ)
    (hL : 0< L) (hlen : ∀ x∈xs,x.2.length=L)
    (D : DNAGenome) (r : Fin D.len) :
    (reportCircular (fromDictionary (build xs)) D L)[r.val]! =
      lookup (build xs).root (readWord (D.window L r)) := by
  have hr : r.val<(reportCircular (fromDictionary (build xs)) D L).length := by
    rw [reportCircular_length _ _ _ hL]
    exact r.isLt
  rw [getElem!_pos (reportCircular (fromDictionary (build xs)) D L) r.val hr]
  unfold reportCircular at hr ⊢
  rw [List.getElem_drop]
  have hi : L-1+r.val<(circularText D L).length := by
    rw [circularText_len]
    have := r.isLt
    omega
  have hi' : L-1+r.val<(run (fromDictionary (build xs)) (circularText D L)).length := by
    rw [run_length]
    exact hi
  rw [←getElem!_pos (run (fromDictionary (build xs)) (circularText D L)) (L-1+r.val) hi',match_at xs L hlen _ _ hi,ite_eq_left (by omega)]
  have h1 : L-1+r.val+1=r.val+L := by omega
  rw [h1,show r.val+L-L=r.val by omega,circular_slice D L hL r]

/-- The scan text has at most two genome lengths when L≤ G. -/
theorem circular_scan_bound (D : DNAGenome) (L : ℕ) (hL : L≤ D.len) :
    (circularText D L).length≤2*D.len := by rw [circularText_len]; omega

#print axioms readWord_injective
#print axioms circular_slice
#print axioms reportCircular_at
#print axioms circular_scan_bound
end AssemblyP1.CleanCircularMatcher
