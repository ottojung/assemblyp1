import AssemblyP1.FixedLConfidence
import AssemblyP1.HeavyCycleSpectrum

/-! One-read clean boundary. The output is the read itself as a
circular word; no genome length is passed to this output function. -/
namespace AssemblyP1.CleanFullLength

open SourceFaithfulIs ResearchQuestions ResearchPopulation
open FiniteReadRecovery FiniteReadRecoveryGenome ExactReadLikelihood
open scoped Classical BigOperators

def readGenome {α : Type} {L : ℕ} (hL : 0<L) (w : Fin L → α) : Genome α :=
  ⟨L,hL,w⟩

theorem full_window_rotation {α : Type} [DecidableEq α]
    (S : Genome α) (r : Fin S.len) :
    IsRotation (readGenome S.len_pos (S.window S.len r)) S := by
  refine ⟨rfl,S.len-r.val,?_⟩
  intro i
  change S.cycl (r.val+(i.val+(S.len-r.val))%S.len)=S.sym i
  unfold Genome.cycl
  congr 1
  apply Fin.ext
  change (r.val+(i.val+(S.len-r.val))%S.len)%S.len=i.val
  rw [Nat.add_mod_mod]
  have h : r.val+(i.val+(S.len-r.val))=i.val+S.len := by
    have := r.isLt
    omega
  rw [h,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

theorem supported_full_read_rotation (S : DNAGenome) (w : DNARead S.len)
    (hw : 0<readLaw S S.len w) :
    IsRotation (readGenome S.len_pos w) S := by
  have hc : 0<readCount S S.len w := by
    change 0<circularReadPMF S S.len w at hw
    rw [circularReadPMF_eq_count] at hw
    have hn : (0:ℝ)<(S.len:ℝ) := by exact_mod_cast S.len_pos
    have h := (div_pos_iff.mp hw).resolve_right (fun h => not_lt_of_ge hn.le h.2)
    exact_mod_cast h.1
  obtain ⟨r,hr⟩ := HeavyCycleSpectrum.exists_window_of_readCount_pos hc
  rw [← hr]
  exact full_window_rotation S r

/-- The length-blind output function that simply returns the first read
has zero error at the full-length clean boundary. This does not assert
it is correct outside that boundary. -/
theorem first_read_zero_error (S : DNAGenome) (n : ℕ) [NeZero n] :
    eventProb (readLaw S S.len) n
      (fun r => ¬ IsRotation (readGenome S.len_pos (r 0)) S)=0 := by
  have hzero : ∀ r : Fin n → DNARead S.len,
      ¬ IsRotation (readGenome S.len_pos (r 0)) S → tupleLikelihood (readLaw S S.len) n r=0 := by
    intro r hbad
    have hp := (circularReadPMF_isPmf S S.len).1 (r 0)
    have hz : readLaw S S.len (r 0)=0 := by
      by_contra hn
      exact hbad (supported_full_read_rotation S (r 0)
        (lt_of_le_of_ne hp (Ne.symm hn)))
    unfold tupleLikelihood
    exact Finset.prod_eq_zero (Finset.mem_univ (0:Fin n)) hz
  convert EmpiricalDivergence.zero_mass_event (readLaw S S.len) n _ hzero using 1
  apply EmpiricalDivergence.event_dec_eq

#print axioms full_window_rotation
#print axioms first_read_zero_error
end AssemblyP1.CleanFullLength
