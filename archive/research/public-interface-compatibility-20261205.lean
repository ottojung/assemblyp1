import AssemblyP1.MainResults

/-! Historical API compatibility audit against cc4279d. All 30 changed public theorem types follow from the new interface; this is not the reader-facing theorem index. Reproduce with lake env lean -DautoImplicit=false -DwarningAsError=true archive/research/public-interface-compatibility-20261205.lean. -/
namespace AssemblyP1.LegacyInterfaceAudit
open SourceFaithfulIs ResearchQuestions ResearchPopulation ResearchStatistics
open ResearchRecovery ResearchOrientedRigidity ExactReadLikelihood
open DNAReadModel DNAMolecules StrandCollapsedIdentifiability DNABoundedReadModel
open FiniteReadRecovery FiniteReadRecoveryGenome OneSidedMomentBound
open GenomeSpectrumFibre SpectrumFibreBurnside
open OrientedRigidity RationalBalancedDensity UnrestrictedRationalFlowMax UnrestrictedFlowSupremum
open PhysicalOrbitGraph PhysicalFlowML Section62PhysicalEdgeOrbit
open BidirectedEulerian.SignedBiGraph BidirectedWeightedEuler
open Filter MeasureTheory IidStreamMeasure
open scoped Classical BigOperators Topology

theorem legacy_original_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood S) :=
  by
  intro h
  apply Headlines.original_conjecture_false
  intro S L R hL hLG
  exact h S L R.size R.indexed hL hLG R.size_pos


theorem legacy_known_length_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) :=
  by
  intro h
  apply Headlines.known_length_conjecture_false
  intro S L R hL hLG
  exact h S L R.size R.indexed hL hLG R.size_pos


theorem legacy_complete_support_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      R.observed = readSupport S L →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) :=
  by
  intro h
  apply Headlines.complete_support_conjecture_false
  intro S L R hL hLG
  exact h S L R.size R.indexed hL hLG R.size_pos


theorem legacy_primitive_complete_support_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → PopulationReduction.IsPrimitive S.sym →
      R.HistoricallyBridged → R.observed = readSupport S L →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) :=
  by
  intro h
  apply Headlines.primitive_complete_support_conjecture_false
  intro S L R hL hLG
  exact h S L R.size R.indexed hL hLG R.size_pos


theorem legacy_partial_support_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      R.observed ⊂ readSupport S L →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) :=
  by
  intro h
  apply Headlines.partial_support_conjecture_false
  intro S L R hL hLG
  exact h S L R.size R.indexed hL hLG R.size_pos


theorem legacy_known_length_binomial_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.binomialScore D ≤ R.binomialScore S) :=
  by
  intro h
  apply Headlines.known_length_binomial_conjecture_false
  intro S L R hL hLG
  exact h S L R.size R.indexed hL hLG R.size_pos


theorem legacy_raw_overlap_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      RawOverlapCandidate R S →
      ∀ D : DNAGenome, D.len = S.len → RawOverlapCandidate R D →
        R.likelihood D ≤ R.likelihood S) :=
  by
  intro h
  apply Headlines.raw_overlap_conjecture_false
  intro S L R hL hLG
  exact h S L R.size R.indexed hL hLG R.size_pos


theorem legacy_placement_known_length_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.PlacementBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) :=
  by
  intro h
  apply Headlines.placement_known_length_conjecture_false
  intro S L R hL hLG
  exact h S L R.size R.indexed hL hLG R.size_pos


theorem legacy_placement_binomial_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.PlacementBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.binomialScore D ≤ R.binomialScore S) :=
  by
  intro h
  apply Headlines.placement_binomial_conjecture_false
  intro S L R hL hLG
  exact h S L R.size R.indexed hL hLG R.size_pos


theorem legacy_infinite_variable_length_failure :
    ∃ (S D : DNAGenome) (L : ℕ), 2 ≤ L ∧ L ≤ S.len ∧ D.len = S.len+1 ∧
      (∀ w, readCount D L w ≤ S.len) ∧
      ∀ M : ℕ, 0 < M → ∃ R : IndexedReadSample S L (M+S.len),
        R.PlacementBridged ∧ R.observed = readSupport S L ∧
        RawOverlapCandidate R S ∧ RawOverlapCandidate R D ∧
        R.likelihood S < R.likelihood D ∧ R.binomialScore S < R.binomialScore D ∧
        ∃ E : DNAGenome, E.len = M+S.len ∧ RawOverlapCandidate R E ∧
          (∀ w, readCount E L w = observedCount R.reads w) ∧
          R.likelihood S < R.likelihood E ∧
          ∀ C : DNAGenome, R.likelihood C ≤ R.likelihood E :=
  by
  obtain ⟨S,D,L,hL,hLG,hd,hc,hfamily⟩ := Headlines.infinite_variable_length_failure
  refine ⟨S,D,L,hL,hLG,hd,hc,?_⟩
  intro M hM
  obtain ⟨R,hsize,hR⟩ := hfamily M hM
  cases R with
  | mk size starts size_pos =>
    change size = M+S.len at hsize
    subst size
    exact ⟨⟨starts⟩,hR⟩


theorem legacy_bridging_predicates_incomparable :
    (¬ ∀ (S : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n →
      R.HistoricallyBridged → R.PlacementBridged) ∧
    (¬ ∀ (S : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n →
      R.PlacementBridged → R.HistoricallyBridged) :=
  by
  obtain ⟨h1,h2⟩ := Headlines.bridging_predicates_incomparable
  constructor
  · intro h
    apply h1
    intro S L R hL hLG
    exact h S L R.size R.indexed hL hLG R.size_pos
  · intro h
    apply h2
    intro S L R hL hLG
    exact h S L R.size R.indexed hL hLG R.size_pos


theorem legacy_observed_only_recovery
    (S D : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hn : 0 < n)
    (hbridge : R.HistoricallyBridged)
    (hlen : D.len = S.len) (hsupport : readSupport D L = R.observed) :
    R.observed = readSupport S L ∧
    (∀ w, readCount D L w = readCount S L w) ∧ IsRotation D S :=
  Headlines.observed_only_recovery S D L (PublicReadModel.ReadSample.ofIndexed R hn) hL hLG hbridge hlen hsupport


theorem legacy_historical_connected_support_complete
    (S : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hn : 0 < n)
    (hbridge : R.HistoricallyBridged)
    (hconnected : ResearchAnswers.ObservedGraphConnected R) :
    R.observed = readSupport S L :=
  Headlines.historical_connected_support_complete S L (PublicReadModel.ReadSample.ofIndexed R hn) hL hLG hbridge hconnected


theorem legacy_oriented_circuit_recovery
    (S D : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n) (minimumOverlap : ℕ)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hn : 0 < n)
    (hbridge : R.PlacementBridged) (hlen : D.len = S.len)
    (hcandidates : CommonOrientedCircuitCandidates R D minimumOverlap) :
    (∀ w, readCount D L w = readCount S L w) ∧
    R.likelihood D = R.likelihood S ∧ R.binomialScore D = R.binomialScore S ∧
    IsRotation D S :=
  Headlines.oriented_circuit_recovery S D L (PublicReadModel.ReadSample.ofIndexed R hn) minimumOverlap hL hLG hbridge hlen hcandidates


theorem legacy_molecule_per_occurrence_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      D.len = S.len →
      MoleculeCircuitCandidate R S → MoleculeCircuitCandidate R D →
      PerOccurrenceFeasible R S → PerOccurrenceFeasible R D →
      moleculeLikelihood R D ≤ moleculeLikelihood R S) :=
  by
  intro h
  apply Headlines.molecule_per_occurrence_conjecture_false
  intro S D L R hL hLG
  exact h S D L R.size R.indexed hL hLG R.size_pos


theorem legacy_molecule_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      D.len = S.len →
      MoleculeCircuitCandidate R S → MoleculeCircuitCandidate R D →
      moleculeLikelihood R D ≤ moleculeLikelihood R S) :=
  by
  intro h
  apply Headlines.molecule_conjecture_false
  intro S D L R hL hLG
  exact h S D L R.size R.indexed hL hLG R.size_pos


theorem legacy_molecule_per_occurrence_binomial_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      D.len = S.len →
      MoleculeCircuitCandidate R S → MoleculeCircuitCandidate R D →
      PerOccurrenceFeasible R S → PerOccurrenceFeasible R D →
      moleculeBinomialScore R D ≤ moleculeBinomialScore R S) :=
  by
  intro h
  apply Headlines.molecule_per_occurrence_binomial_conjecture_false
  intro S D L R hL hLG
  exact h S D L R.size R.indexed hL hLG R.size_pos


theorem legacy_molecule_binomial_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      D.len = S.len →
      MoleculeCircuitCandidate R S → MoleculeCircuitCandidate R D →
      moleculeBinomialScore R D ≤ moleculeBinomialScore R S) :=
  by
  intro h
  apply Headlines.molecule_binomial_conjecture_false
  intro S D L R hL hLG
  exact h S D L R.size R.indexed hL hLG R.size_pos


theorem legacy_variable_length_molecule_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.PlacementBridged →
      MoleculeCircuitCandidate R S → MoleculeCircuitCandidate R D →
      moleculeLikelihood R D ≤ moleculeLikelihood R S) :=
  by
  intro h
  apply Headlines.variable_length_molecule_conjecture_false
  intro S D L R hL hLG
  exact h S D L R.size R.indexed hL hLG R.size_pos


theorem legacy_variable_length_molecule_binomial_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.PlacementBridged →
      MoleculeCircuitCandidate R S → MoleculeCircuitCandidate R D →
      MoleculeBinomialDomain S D L →
      moleculeBinomialScore R D ≤ moleculeBinomialScore R S) :=
  by
  intro h
  apply Headlines.variable_length_molecule_binomial_conjecture_false
  intro S D L R hL hLG
  exact h S D L R.size R.indexed hL hLG R.size_pos


theorem legacy_population_truth_maximizes (S D : DNAGenome) (L : ℕ) :
    populationLikelihood S D L ≤ populationLikelihood S S L :=
  Headlines.population_truth_maximizes S D L PublicReadModel.Population.generated


theorem legacy_population_tie_iff_same_read_law (S D : DNAGenome) (L : ℕ) :
    populationLikelihood S D L = populationLikelihood S S L ↔
      readLaw D L = readLaw S L :=
  Headlines.population_tie_iff_same_read_law S D L PublicReadModel.Population.generated


theorem legacy_historical_full_support_iff_p2 (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hLG : L ≤ S.len)
    (hprim : PopulationReduction.IsPrimitive S.sym) :
    HistoricalSharedEndpoint.Feasible S L (readSupport S L) ↔
      PrimitiveP2 S L :=
  Headlines.historical_full_support_iff_p2 S L PublicReadModel.Population.generated hL hLG hprim


theorem legacy_primitive_p2_population_theorem (S D : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (hD : PrimitiveP2 D L) :
    populationLikelihood S D L ≤ populationLikelihood S S L ∧
    (populationLikelihood S D L = populationLikelihood S S L → IsRotation D S) :=
  Headlines.primitive_p2_population_theorem S D L PublicReadModel.Population.generated hL hS hD


theorem legacy_historical_bridgeable_likelihood_recovery (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hLG : L ≤ S.len)
    (hprim : PopulationReduction.IsPrimitive S.sym)
    (hbridge : HistoricalSharedEndpoint.Feasible S L (readSupport S L)) :
    (∀ n : ℕ, probability S L n (fun r => ¬ BridgingEvent S L n r) ≤
      (S.len:ℝ)*(1-1/(S.len:ℝ))^n) ∧
    (∀ n : ℕ, 0 < n →
      probability S L n (fun r => BridgingEvent S L n r ∧
        ∃ D : DNAGenome, D.len = S.len ∧ ¬ IsRotation D S ∧
          readLikelihood S r ≤ readLikelihood D r) ≤
        (n+1:ℝ)^(readSupport S L).card * Real.exp (-(n:ℝ)/(S.len:ℝ))) ∧
    (∀ (B : ℕ) (hG : S.len ≤ B), B < 2*S.len →
      (∀ (n : ℕ) (r : DNAReadTuple L n), ∃ M : BoundedGenomeClass B,
        ∀ D : BoundedGenomeClass B,
          boundedClassLikelihood D r ≤ boundedClassLikelihood M r) ∧
      (∀ n : ℕ, probability S L n (fun r => ∃ D : BoundedGenomeClass B,
        D ≠ boundedRotationClass S B hG ∧
        boundedClassLikelihood (boundedRotationClass S B hG) r ≤
          boundedClassLikelihood D r) ≤
        ((boundedClassCount B-1:ℕ):ℝ) *
          Real.exp (-(n:ℝ)/(8*(S.len:ℝ)^2*(B:ℝ)^2))) ∧
      (∀ᵐ x ∂readStream S L, ∃ N, ∀ n ≥ N, ∀ D : BoundedGenomeClass B,
        D ≠ boundedRotationClass S B hG →
        boundedClassLikelihood D (readPrefix n x) <
          boundedClassLikelihood (boundedRotationClass S B hG) (readPrefix n x))) ∧
    (Tendsto (fun n => probability S L n (fun r =>
      ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r)) atTop
      (𝓝 (if Function.Injective (S.window (L-1)) then (1:ℝ) else 0))) ∧
    (¬ Function.Injective (S.window (L-1)) → Tendsto (fun n => probability S L n (fun r =>
      BridgingEvent S L n r ∧ ¬ (∀ D : DNAGenome,
        readLikelihood D r ≤ readLikelihood S r))) atTop (𝓝 1)) ∧
    (∀ β : ℝ, 0 < β → β < geometricPriorLimit →
      (∀ (n : ℕ) (r : DNAReadTuple L n),
        0 < ∑' D : GenomeClass, geometricScore β r D →
        ∃ M : GenomeClass, 0 < geometricScore β r M ∧
          ∀ D : GenomeClass, geometricPosterior β r D ≤ geometricPosterior β r M) ∧
      (∀ᵐ x ∂readStream S L,
        (∀ n, 0 < ∑' D : GenomeClass, geometricScore β (readPrefix n x) D) ∧
        ∃ N : ℕ, ∀ n ≥ N, ∀ D : GenomeClass, D ≠ rotationClass S →
          geometricPosterior β (readPrefix n x) D <
            geometricPosterior β (readPrefix n x) (rotationClass S))) :=
  by
    obtain ⟨hb,he,hB,hu,hf,hm⟩ := Headlines.historical_bridgeable_likelihood_recovery S L PublicReadModel.Population.generated hL hLG hprim hbridge
    refine ⟨hb,he,hB,?_,hf,hm⟩
    by_cases hi : Function.Injective (S.window (L-1))
    · have hi' : S.HasDistinctOverlapWindows L := hi
      simpa only [PublicReadModel.Population.ProbabilityTendsTo, PublicReadModel.Population.probability, PublicReadModel.IsMaximizer, PublicReadModel.likelihoodOf, hi, hi', ite_true] using hu
    · have hi' : ¬ S.HasDistinctOverlapWindows L := hi
      simpa only [PublicReadModel.Population.ProbabilityTendsTo, PublicReadModel.Population.probability, PublicReadModel.IsMaximizer, PublicReadModel.likelihoodOf, hi, hi', ite_false] using hu


theorem legacy_unrestricted_likelihood_supremum (S : DNAGenome) (L n : ℕ)
    (hL : 2 ≤ L) (R : IndexedReadSample S L n) :
    ∃ p : DNARead L → ℝ, RealBalancedLaw L p ∧
      (∀ q : DNARead L → ℝ, RealBalancedLaw L q →
        (∏ i, q (R.reads i)) ≤ ∏ i, p (R.reads i)) ∧
      0 < (∏ i, p (R.reads i)) ∧
      IsLUB (Set.range fun D : DNAGenome => (R.likelihood D : ℝ))
        ((multinomialFactor L n R.reads : ℝ) * ∏ i, p (R.reads i)) :=
  Headlines.unrestricted_likelihood_supremum S L hL (PublicReadModel.PossiblyEmptyReadSample.ofIndexed R)


theorem legacy_unrestricted_ml_attainment_iff (S : DNAGenome) (L n : ℕ)
    (hL : 2 ≤ L) (R : IndexedReadSample S L n) :
    (∃ M : DNAGenome, ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood M) ↔
    (∃ q : DNARead L → ℚ, BalancedLaw L q ∧
      (∀ p : DNARead L → ℝ, RealBalancedLaw L p →
        (∏ i, p (R.reads i)) ≤ ∏ i, (q (R.reads i):ℝ)) ∧
      PopulationReduction.WeakConn winPrefix winSuffix
        (Finset.univ.filter fun w => 0 < q w)) :=
  Headlines.unrestricted_ml_attainment_iff S L hL (PublicReadModel.PossiblyEmptyReadSample.ofIndexed R)


theorem legacy_unrestricted_ml_not_always_attained :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → PopulationReduction.IsPrimitive S.sym →
      ∃ M : DNAGenome, ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood M) :=
  by
  intro h
  apply Headlines.unrestricted_ml_not_always_attained
  intro S L R hL hLG
  exact h S L R.size R.indexed hL hLG R.size_pos


theorem legacy_molecule_likelihood_is_count_probability {S : DNAGenome} {L n : ℕ}
    (R : IndexedReadSample S L n) (D : DNAGenome) :
    (moleculeLikelihood R D:ℝ) =
      eventProb (moleculeReadLaw D L) n
        (fun t => ∀ v, CountTupleFibre.count t v=(encoding L).counts R v) :=
  Headlines.molecule_likelihood_is_count_probability (PublicReadModel.PossiblyEmptyReadSample.ofIndexed R) D


theorem legacy_physical_reduced_flow_exact_likelihood {S : DNAGenome} (L n minimumOverlap : ℕ)
    (R : IndexedReadSample S L n) (verts : List (DNARead L))
    (hv : ∀ v ∈ verts, representative v=v)
    (hR : ∀ v : DNARead L, 0 < (encoding L).counts R v → v ∈ verts)
    (f : PhysicalReducedGraph.OrbitID L minimumOverlap verts → ℕ)
    (hn : 0 < ∑ e,f e)
    (hb : ∀ v : DNARead L, (∑ e,f e*physPos (v,false) e.val) =
      ∑ e,f e*physNeg (v,false) e.val)
    (hc : (PhysicalReducedGraph.physicalGraph L minimumOverlap verts).SupportConnected
      (positiveEdges f)) :
    ∃ D : DNAGenome, D.len=PhysicalReducedRealization.flowLength f ∧
      (∀ v ∈ verts, (encoding L).spectrum D v=∑ e,f e*physPos (v,false) e.val) ∧
      moleculeLikelihood R D=PhysicalReducedRealization.reducedFlowLikelihood R f :=
  Headlines.physical_reduced_flow_exact_likelihood L minimumOverlap (PublicReadModel.PossiblyEmptyReadSample.ofIndexed R) verts hv hR f hn hb hc


end AssemblyP1.LegacyInterfaceAudit
