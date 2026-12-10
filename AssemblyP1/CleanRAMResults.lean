import AssemblyP1.CleanRAMMinimax

/-! Dedicated research endpoints for the clean milestone. Keep these outside
the manuscript-linked interface until both clean and 5% milestones are ready. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMResults
open SourceFaithfulIs ResearchQuestions GenomeSpectrumFibre FiniteReadRecovery FiniteReadRecoveryGenome
open CleanBoundaryL CleanGenomeSelection
open scoped Classical BigOperators

/-! ## Clean, unknown-length, statistically competitive assembly -/

/-- A single fixed word-RAM program reconstructs a primitive singleton-spectrum
genome with a uniform constant-factor sample guarantee against unrestricted
randomized reconstruction, using time linear in the total input size.
The estimator receives no genome length or length ceiling.
Zero reads have a verified fallback of linear cost in L. -/
theorem clean_length_blind_linear_competitive :
    ∃ (program : CleanRAMMachine.Code) (C : ℕ), 0<C ∧
      (∀ (n L : ℕ) (bs : List Bool) (r : CleanExplicitOutput.Input n L),
        2≤L → CleanRAMConfidence.Normalized bs →
        ∃ t k,CleanRAMMachineStep.advance k ([program],CleanRAMEndToEnd.initial r bs)=some ([],t) ∧
          k≤C*max 1 n*L ∧
          CleanRAMVerified.runState program C bs r=some t ∧
          CleanRAMDecode.regVal t 27=(CleanRAMVerified.estimate program C bs r).len ∧
          CleanRAMOutput.OutputAt t 0 (Array.ofFn (CleanRAMVerified.estimate program C bs r).sym)) ∧
      (∀ (B L m n : ℕ) (δ : ℝ),
        2≤L → L≤B → 0<δ → δ≤1/8 → CleanUnrestrictedComparator.Feasible B L m δ →
        10000000000*m≤n →
        ∀ (S : DNAGenome), S.IsPrimitive → L≤S.len → S.len≤B →
          spectrumFibreCard S L=1 →
          FiniteReadRecovery.eventProb (FiniteReadRecoveryGenome.circularReadPMF S L) n (fun r=>
            ¬IsRotation (CleanRAMVerified.estimate program C
              (CleanRAMConfidence.encode (CleanMinimaxDefinition.exponent δ)) (CleanExplicitOutput.materialize r)) S)≤δ) := by
  obtain ⟨program,C,hC,hRuntime,hStat⟩ := CleanRAMMinimax.uniform_clean_machine
  refine ⟨program,C,hC,hRuntime,?_⟩
  intro B L m n δ hL hLB hδ0 hδ hm hn S hprim hSL hSB hfibre
  exact hStat B L m n δ hL hLB hδ0 hδ hm hn S ⟨hprim,hSL,hSB,hfibre⟩

/-- Sharp all-length clean minimax sample order, with unrestricted randomized
output distributions. At the full-length boundary, one read suffices. -/
theorem clean_minimax_sample_bounds (B L : ℕ) (δ : ℝ)
    (hL : 2≤L) (hLB : L≤B) (hδ0 : 0<δ) (hδ : δ≤1/8) :
    ∃ he : ∃ m,CleanUnrestrictedComparator.Feasible B L m δ,
      (B=L → CleanRAMMinimax.Nstar B L δ he=1) ∧
      (L<B →
        ((B:ℝ)^2*((B-L:ℕ):ℝ)/L)*Real.log (1/δ)/24≤CleanRAMMinimax.Nstar B L δ he ∧
        CleanRAMMinimax.Nstar B L δ he≤
          ⌈360000000*((B:ℝ)^2*((B-L:ℕ):ℝ)/L)*Real.log (1/δ)⌉₊+1) := by
  let he := CleanRAMMinimax.feasible_exists B L δ hL hδ0 hδ
  refine ⟨he,?_,?_⟩
  · intro h
    subst B
    exact CleanRAMMinimax.boundary_one L δ hL hδ0 hδ he
  · intro h
    simpa only [CleanGenomeSelection.scale] using
      CleanRAMMinimax.minimax_bounds B L δ hL h hδ0 hδ he


#print axioms clean_length_blind_linear_competitive
#print axioms clean_minimax_sample_bounds
end AssemblyP1.CleanRAMResults
