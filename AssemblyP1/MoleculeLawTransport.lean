import AssemblyP1.PhysicalUnitOverlap
import AssemblyP1.CountTupleFibre
import AssemblyP1.Section62SpelledFlowAdapter

/-! The canonical molecule spectrum used by the finite molecule likelihood
is exactly the pushforward of the uniform-start probability experiment.
This theorem uses the same canonical representatives for palindromes and
nonpalindromes and counts each start once. -/
namespace AssemblyP1.MoleculeLawTransport
open ResearchQuestions SourceFaithfulIs DNAMolecules StrandCollapsedIdentifiability
open ResearchMolecules PhysicalUnitOverlap FiniteReadRecovery PopulationGibbs
open scoped Classical BigOperators

theorem spectrum_eq_classCount (D : DNAGenome) (L : ℕ) (v : DNARead L) :
    (encoding L).spectrum D v=classCount D L v := by
  unfold MoleculeEncoding.spectrum classCount
  change ((List.finRange D.len).filter
    (fun i => decide (representative (D.window L i)=v))).length=_
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange D.len))]
  rw [← List.filter_toFinset,List.toFinset_finRange,Finset.card_filter]

theorem counts_eq_observed {S : DNAGenome} {L n : ℕ}
    (R : IndexedReadSample S L n) (v : DNARead L) :
    (encoding L).counts R v=CountTupleFibre.count (fun i => representative (R.reads i)) v := by
  unfold MoleculeEncoding.counts CountTupleFibre.count
  rw [List.ofFn_eq_map,← List.countP_eq_length_filter,List.countP_map]
  change (List.finRange n).countP
    (fun i => decide (representative (R.reads i)=v))=_
  rw [List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange n))]
  rw [← List.filter_toFinset,List.toFinset_finRange]

theorem law_eq_count (D : DNAGenome) (L : ℕ) (v : DNARead L) :
    moleculeReadLaw D L v=(classCount D L v:ℝ)/D.len := by
  unfold moleculeReadLaw classCount
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem law_eq_spectrum (D : DNAGenome) (L : ℕ) (v : DNARead L) :
    moleculeReadLaw D L v=((encoding L).spectrum D v:ℝ)/D.len := by
  rw [law_eq_count,spectrum_eq_classCount]

/-- The exact unordered molecule likelihood is literally the probability
of the observed canonical count-vector event under a candidate genome. -/
theorem likelihood_eq_count_event {S : DNAGenome} {L n : ℕ}
    (R : IndexedReadSample S L n) (D : DNAGenome) :
    (moleculeLikelihood R D:ℝ) =
      eventProb (moleculeReadLaw D L) n
        (fun t => ∀ v, CountTupleFibre.count t v=(encoding L).counts R v) := by
  have hsum : ∑ v, (encoding L).counts R v=n := by
    simp_rw [counts_eq_observed,CountTupleFibre.count,Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  rw [CountTupleFibre.count_event_probability _ _ _ hsum]
  unfold moleculeLikelihood MoleculeEncoding.exactLikelihood
  push_cast
  congr 1
  simp_rw [law_eq_spectrum,div_pow]
  rw [Finset.prod_div_distrib]
  rw [Finset.prod_pow_eq_pow_sum,hsum]

/-- The truth always maximizes population expected log likelihood in the
canonical molecule experiment, even without a length constraint. -/
theorem population_maximal (S D : DNAGenome) (L : ℕ) :
    PopLogLik (moleculeReadLaw S L) (moleculeReadLaw D L) ≤
      PopLogLik (moleculeReadLaw S L) (moleculeReadLaw S L) :=
  popLogLik_le_self' (moleculeReadLaw_isPmf S L) (moleculeReadLaw_isPmf D L)

/-- Population ties are exactly equal physical molecule-frequency laws. -/
theorem population_tie_iff (S D : DNAGenome) (L : ℕ) :
    PopLogLik (moleculeReadLaw S L) (moleculeReadLaw D L) =
      PopLogLik (moleculeReadLaw S L) (moleculeReadLaw S L) ↔
        moleculeReadLaw D L=moleculeReadLaw S L := by
  exact popTie_iff' (moleculeReadLaw_isPmf S L) (moleculeReadLaw_isPmf D L)

#print axioms likelihood_eq_count_event
#print axioms population_tie_iff
end AssemblyP1.MoleculeLawTransport
