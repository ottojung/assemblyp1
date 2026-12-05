import AssemblyP1.ResearchAnswers
import AssemblyP1.DNAMolecules
import AssemblyP1.ResearchStatistics

/-!
# Certificates over the common four-nucleotide alphabet

All public DNA claims use the same alphabet. The old witness files, some
using separate alphabet representations or binary subalphabets, remain
valid supporting proofs. Here the selected finite instances are verified
again in the public model, including the canonical molecule quotient.
-/
namespace AssemblyP1.DNARefutations
open SourceFaithfulIs ResearchQuestions DNAMolecules ResearchMolecules
open Section62Flow ExactReadLikelihood
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Placement
private abbrev S : DNAGenome := ⟨5,by decide,![0,0,0,1,1]⟩
private abbrev D : DNAGenome := ⟨5,by decide,![0,0,0,0,1]⟩
private def R : IndexedReadSample S 3 3 := ⟨![0,1,4]⟩

private theorem valid : R.Valid := by unfold IndexedReadSample.Valid; decide
private theorem bridged : R.PlacementBridged := by unfold IndexedReadSample.PlacementBridged; decide
private theorem exact_strict : R.likelihood S < R.likelihood D := by
  unfold IndexedReadSample.likelihood exactMultinomialLikelihood
  apply mul_lt_mul_of_pos_left _ (HistoricalOrientedWitnesses.multinomialFactor_pos R.reads)
  have hs : ∀ i : Fin 3, readCount S 3 (R.reads i) = 1 := by decide
  have hd : ∀ i : Fin 3, readCount D 3 (R.reads i) = (![2,1,1] : Fin 3 → ℕ) i := by decide
  simp only [iidLikelihood,readMass,hs,hd]
  norm_num [Fin.prod_univ_succ]

private def relevant : List (DNARead 3) := [![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1], ![1,0,0], ![1,1,0]]
private theorem relevant_nodup : relevant.Nodup := by decide
private theorem zeroS : ∀ w, w ∉ relevant.toFinset →
    readCount S 3 w = 0 ∧ observedCount R.reads w = 0 := by decide
private theorem scoreS : R.binomialScore S = 452984832/30517578125 := by
  unfold IndexedReadSample.binomialScore
  rw [HistoricalOrientedWitnesses.binomial_eq_list_product S R.reads relevant relevant_nodup zeroS]
  have h0 : binomialMarginal S 3 3 5 R.reads ![0,0,0] = 48/125 := by
    have hc : readCount S 3 ![0,0,0] = 1 := by decide
    have ho : observedCount R.reads ![0,0,0] = 1 := by decide
    rw [binomialMarginal,hc,ho]
    norm_num [Nat.choose]
  have h1 : binomialMarginal S 3 3 5 R.reads ![0,0,1] = 48/125 := by
    have hc : readCount S 3 ![0,0,1] = 1 := by decide
    have ho : observedCount R.reads ![0,0,1] = 1 := by decide
    rw [binomialMarginal,hc,ho]
    norm_num [Nat.choose]
  have h2 : binomialMarginal S 3 3 5 R.reads ![0,1,0] = 1/1 := by
    have hc : readCount S 3 ![0,1,0] = 0 := by decide
    have ho : observedCount R.reads ![0,1,0] = 0 := by decide
    rw [binomialMarginal,hc,ho]
    norm_num [Nat.choose]
  have h3 : binomialMarginal S 3 3 5 R.reads ![0,1,1] = 64/125 := by
    have hc : readCount S 3 ![0,1,1] = 1 := by decide
    have ho : observedCount R.reads ![0,1,1] = 0 := by decide
    rw [binomialMarginal,hc,ho]
    norm_num [Nat.choose]
  have h4 : binomialMarginal S 3 3 5 R.reads ![1,0,0] = 48/125 := by
    have hc : readCount S 3 ![1,0,0] = 1 := by decide
    have ho : observedCount R.reads ![1,0,0] = 1 := by decide
    rw [binomialMarginal,hc,ho]
    norm_num [Nat.choose]
  have h5 : binomialMarginal S 3 3 5 R.reads ![1,1,0] = 64/125 := by
    have hc : readCount S 3 ![1,1,0] = 1 := by decide
    have ho : observedCount R.reads ![1,1,0] = 0 := by decide
    rw [binomialMarginal,hc,ho]
    norm_num [Nat.choose]
  norm_num [relevant, List.map, List.prod_cons,h0,h1,h2,h3,h4,h5]

private theorem zeroD : ∀ w, w ∉ relevant.toFinset →
    readCount D 3 w = 0 ∧ observedCount R.reads w = 0 := by decide
private theorem scoreD : R.binomialScore D = 7962624/244140625 := by
  unfold IndexedReadSample.binomialScore
  rw [HistoricalOrientedWitnesses.binomial_eq_list_product D R.reads relevant relevant_nodup zeroD]
  have h0 : binomialMarginal D 3 3 5 R.reads ![0,0,0] = 54/125 := by
    have hc : readCount D 3 ![0,0,0] = 2 := by decide
    have ho : observedCount R.reads ![0,0,0] = 1 := by decide
    rw [binomialMarginal,hc,ho]
    norm_num [Nat.choose]
  have h1 : binomialMarginal D 3 3 5 R.reads ![0,0,1] = 48/125 := by
    have hc : readCount D 3 ![0,0,1] = 1 := by decide
    have ho : observedCount R.reads ![0,0,1] = 1 := by decide
    rw [binomialMarginal,hc,ho]
    norm_num [Nat.choose]
  have h2 : binomialMarginal D 3 3 5 R.reads ![0,1,0] = 64/125 := by
    have hc : readCount D 3 ![0,1,0] = 1 := by decide
    have ho : observedCount R.reads ![0,1,0] = 0 := by decide
    rw [binomialMarginal,hc,ho]
    norm_num [Nat.choose]
  have h3 : binomialMarginal D 3 3 5 R.reads ![0,1,1] = 1/1 := by
    have hc : readCount D 3 ![0,1,1] = 0 := by decide
    have ho : observedCount R.reads ![0,1,1] = 0 := by decide
    rw [binomialMarginal,hc,ho]
    norm_num [Nat.choose]
  have h4 : binomialMarginal D 3 3 5 R.reads ![1,0,0] = 48/125 := by
    have hc : readCount D 3 ![1,0,0] = 1 := by decide
    have ho : observedCount R.reads ![1,0,0] = 1 := by decide
    rw [binomialMarginal,hc,ho]
    norm_num [Nat.choose]
  have h5 : binomialMarginal D 3 3 5 R.reads ![1,1,0] = 1/1 := by
    have hc : readCount D 3 ![1,1,0] = 0 := by decide
    have ho : observedCount R.reads ![1,1,0] = 0 := by decide
    rw [binomialMarginal,hc,ho]
    norm_num [Nat.choose]
  norm_num [relevant, List.map, List.prod_cons,h0,h1,h2,h3,h4,h5]

private theorem binomial_strict : R.binomialScore S < R.binomialScore D := by
  rw [scoreS,scoreD]
  norm_num

theorem exact_conjecture_false : ¬ PlacementBridgingImpliesKnownLengthML DNA := by
  intro h
  exact (not_le_of_gt exact_strict) (h S 3 3 R valid bridged D rfl)

theorem binomial_conjecture_false : ¬ PlacementBridgingImpliesKnownLengthBinomial DNA := by
  intro h
  exact (not_le_of_gt binomial_strict) (h S 3 3 R valid bridged D rfl)

end Placement

/-- Finite certificates of a candidate's actual spelling in the canonical
model. Each mathematical condition of the graph model is checked. -/
private theorem circuit_from_checks {S D : DNAGenome} {L n : ℕ}
    (R : IndexedReadSample S L n)
    (hv : VisitsObserved representative ((encoding L).spelling D) (observedVertices R))
    (he : StepsInGraph representative L ((encoding L).spelling D)
      (overlapEdges DNA (DNARead L) List.ofFn representative reverseComplement L
        (L-1) (observedVertices R)))
    (hr : StepsSurviveReduction DNA (DNARead L) List.ofFn representative
      reverseComplement L (observedVertices R) ((encoding L).spelling D)
      (overlapEdges DNA (DNARead L) List.ofFn representative reverseComplement L
        (L-1) (observedVertices R)))
    (hc : BidirectedCircuit representative L ((encoding L).spelling D))
    (hf : Admissible DNA (DNARead L) 0 1 representative (observedVertices R)
      (overlapEdges DNA (DNARead L) List.ofFn representative reverseComplement L
        (L-1) (observedVertices R))
      (((encoding L).spelling D).flow representative L)
      (noTerminals (DNARead L)) (fun w => (encoding L).spectrum D (representative w))) :
    MoleculeCircuitCandidate R D :=
  ⟨hv,he,hr,hc,hf,noTerminals_usage_zero _⟩

private theorem prod_eq_list {L : ℕ} (f : DNARead L → ℚ)
    (ws : List (DNARead L)) (hn : ws.Nodup)
    (h : ∀ w, w ∉ ws.toFinset → f w = 1) :
    (∏ w, f w) = (ws.map f).prod := by
  rw [← List.prod_toFinset _ hn]
  symm
  exact Finset.prod_subset (Finset.subset_univ _) (fun w _ hw => h w hw)

private def moleculePower {S : DNAGenome} {L n : ℕ} (R : IndexedReadSample S L n)
    (D : DNAGenome) (w : DNARead L) : ℚ :=
  ((encoding L).spectrum D w : ℚ) ^ (encoding L).counts R w

private def moleculeMarginal {S : DNAGenome} {L n : ℕ} (R : IndexedReadSample S L n)
    (D : DNAGenome) (w : DNARead L) : ℚ :=
  (Nat.choose n ((encoding L).counts R w) : ℚ) *
  (((encoding L).spectrum D w : ℚ)/S.len)^((encoding L).counts R w) *
  (1-((encoding L).spectrum D w : ℚ)/S.len)^(n-(encoding L).counts R w)

private theorem power_eq_list {S : DNAGenome} {L n : ℕ} (R : IndexedReadSample S L n)
    (D : DNAGenome) (ws : List (DNARead L)) (hn : ws.Nodup)
    (hz : ∀ w, w ∉ ws.toFinset → (encoding L).counts R w = 0) :
    (∏ w, moleculePower R D w) = (ws.map (moleculePower R D)).prod :=
  prod_eq_list _ ws hn (fun w hw => by simp [moleculePower,hz w hw])

private theorem binomial_eq_list {S : DNAGenome} {L n : ℕ} (R : IndexedReadSample S L n)
    (D : DNAGenome) (ws : List (DNARead L)) (hn : ws.Nodup)
    (hz : ∀ w, w ∉ ws.toFinset →
      (encoding L).counts R w = 0 ∧ (encoding L).spectrum D w = 0) :
    moleculeBinomialScore R D = (ws.map (moleculeMarginal R D)).prod := by
  unfold moleculeBinomialScore MoleculeEncoding.binomialScore
  apply prod_eq_list _ ws hn
  intro w hw
  obtain ⟨h₁,h₂⟩ := hz w hw
  simp [h₁,h₂]

private theorem molecule_exact_lt {S : DNAGenome} {L n : ℕ} (R : IndexedReadSample S L n)
    (D : DNAGenome)
    (h : (∏ w, moleculePower R S w) / (S.len:ℚ)^n <
      (∏ w, moleculePower R D w) / (D.len:ℚ)^n) :
    moleculeLikelihood R S < moleculeLikelihood R D := by
  unfold moleculeLikelihood MoleculeEncoding.exactLikelihood
  apply mul_lt_mul_of_pos_left h
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (Finset.prod_pos (fun w _ => Nat.cast_pos.mpr (Nat.factorial_pos ((encoding L).counts R w))))

namespace HistoricalMolecule
-- ATATACAC and ATACACAC; A=0, C=1, G=2, T=3.
private abbrev S : DNAGenome := ⟨8,by decide,![0,3,0,3,0,1,0,1]⟩
private abbrev D : DNAGenome := ⟨8,by decide,![0,3,0,1,0,1,0,1]⟩
private def R : IndexedReadSample S 3 6 := ⟨![1,3,4,5,6,7]⟩

private theorem valid : R.Valid := by unfold IndexedReadSample.Valid; decide

local instance (S : DNAGenome) (L : ℕ) (R : Finset (Fin S.len))
    (e : ℕ) (a b : Fin S.len) : Decidable (BridgesRepeat S L R e a b) := by
  unfold BridgesRepeat
  infer_instance

open HistoricalCovers HistoricalSharedEndpoint in
private theorem bridged : R.HistoricallyBridged := by
  apply feasible_of_certificates S 3 R.observed
  · decide
  · decide
  · decide
  · have hlong : ∀ (e : Fin 8) (a b : Fin 8), S.IsRepeat e.val a b →
        3 < e.val + 2 → (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
          (a = 4 ∧ b = 6) ∨ (a = 6 ∧ b = 4) := by decide
    intro e f a b c d he hf hle hlf
    rcases hlong e a b he hle with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hlong f c d hf hlf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

private theorem candidateS : MoleculeCircuitCandidate R S := by
  apply circuit_from_checks
  · unfold VisitsObserved; decide
  · unfold StepsInGraph; decide
  · unfold StepsSurviveReduction; decide
  · unfold BidirectedCircuit OppositeAtInterior; decide
  · unfold Admissible; decide

private theorem candidateD : MoleculeCircuitCandidate R D := by
  apply circuit_from_checks
  · unfold VisitsObserved; decide
  · unfold StepsInGraph; decide
  · unfold StepsSurviveReduction; decide
  · unfold BidirectedCircuit OppositeAtInterior; decide
  · unfold Admissible; decide

private theorem perS : PerOccurrenceFeasible R S := by
  unfold PerOccurrenceFeasible MoleculeEncoding.PerOccurrence
  decide
private theorem perD : PerOccurrenceFeasible R D := by
  unfold PerOccurrenceFeasible MoleculeEncoding.PerOccurrence
  decide

private def relevant : List (DNARead 3) := [![0,1,0], ![0,3,0], ![0,3,2], ![1,0,1], ![2,3,0]]
private theorem relevant_nodup : relevant.Nodup := by decide
private theorem count_zero : ∀ w, w ∉ relevant.toFinset → (encoding 3).counts R w = 0 := by decide

private theorem zeroS : ∀ w, w ∉ relevant.toFinset →
    (encoding 3).counts R w = 0 ∧ (encoding 3).spectrum S w = 0 := by decide
private theorem powerS : (∏ w, moleculePower R S w) = 12 := by
  rw [power_eq_list R S relevant relevant_nodup count_zero]
  have h0 : moleculePower R S ![0,1,0] = 4 := by
    have hc : (encoding 3).spectrum S ![0,1,0] = 2 := by decide
    have ho : (encoding 3).counts R ![0,1,0] = 2 := by decide
    unfold moleculePower
    rw [hc,ho]
    norm_num
  have h1 : moleculePower R S ![0,3,0] = 3 := by
    have hc : (encoding 3).spectrum S ![0,3,0] = 3 := by decide
    have ho : (encoding 3).counts R ![0,3,0] = 1 := by decide
    unfold moleculePower
    rw [hc,ho]
    norm_num
  have h2 : moleculePower R S ![0,3,2] = 1 := by
    have hc : (encoding 3).spectrum S ![0,3,2] = 1 := by decide
    have ho : (encoding 3).counts R ![0,3,2] = 1 := by decide
    unfold moleculePower
    rw [hc,ho]
    norm_num
  have h3 : moleculePower R S ![1,0,1] = 1 := by
    have hc : (encoding 3).spectrum S ![1,0,1] = 1 := by decide
    have ho : (encoding 3).counts R ![1,0,1] = 1 := by decide
    unfold moleculePower
    rw [hc,ho]
    norm_num
  have h4 : moleculePower R S ![2,3,0] = 1 := by
    have hc : (encoding 3).spectrum S ![2,3,0] = 1 := by decide
    have ho : (encoding 3).counts R ![2,3,0] = 1 := by decide
    unfold moleculePower
    rw [hc,ho]
    norm_num
  norm_num [relevant,List.map,List.prod_cons,h0,h1,h2,h3,h4]

private theorem scoreS : moleculeBinomialScore R S = 4380293118759753234375/1208925819614629174706176 := by
  rw [binomial_eq_list R S relevant relevant_nodup zeroS]
  have h0 : moleculeMarginal R S ![0,1,0] = 1215/4096 := by
    have hc : (encoding 3).spectrum S ![0,1,0] = 2 := by decide
    have ho : (encoding 3).counts R ![0,1,0] = 2 := by decide
    unfold moleculeMarginal
    rw [hc,ho]
    norm_num [Nat.choose]
  have h1 : moleculeMarginal R S ![0,3,0] = 28125/131072 := by
    have hc : (encoding 3).spectrum S ![0,3,0] = 3 := by decide
    have ho : (encoding 3).counts R ![0,3,0] = 1 := by decide
    unfold moleculeMarginal
    rw [hc,ho]
    norm_num [Nat.choose]
  have h2 : moleculeMarginal R S ![0,3,2] = 50421/131072 := by
    have hc : (encoding 3).spectrum S ![0,3,2] = 1 := by decide
    have ho : (encoding 3).counts R ![0,3,2] = 1 := by decide
    unfold moleculeMarginal
    rw [hc,ho]
    norm_num [Nat.choose]
  have h3 : moleculeMarginal R S ![1,0,1] = 50421/131072 := by
    have hc : (encoding 3).spectrum S ![1,0,1] = 1 := by decide
    have ho : (encoding 3).counts R ![1,0,1] = 1 := by decide
    unfold moleculeMarginal
    rw [hc,ho]
    norm_num [Nat.choose]
  have h4 : moleculeMarginal R S ![2,3,0] = 50421/131072 := by
    have hc : (encoding 3).spectrum S ![2,3,0] = 1 := by decide
    have ho : (encoding 3).counts R ![2,3,0] = 1 := by decide
    unfold moleculeMarginal
    rw [hc,ho]
    norm_num [Nat.choose]
  norm_num [relevant,List.map,List.prod_cons,h0,h1,h2,h3,h4]

private theorem zeroD : ∀ w, w ∉ relevant.toFinset →
    (encoding 3).counts R w = 0 ∧ (encoding 3).spectrum D w = 0 := by decide
private theorem powerD : (∏ w, moleculePower R D w) = 18 := by
  rw [power_eq_list R D relevant relevant_nodup count_zero]
  have h0 : moleculePower R D ![0,1,0] = 9 := by
    have hc : (encoding 3).spectrum D ![0,1,0] = 3 := by decide
    have ho : (encoding 3).counts R ![0,1,0] = 2 := by decide
    unfold moleculePower
    rw [hc,ho]
    norm_num
  have h1 : moleculePower R D ![0,3,0] = 1 := by
    have hc : (encoding 3).spectrum D ![0,3,0] = 1 := by decide
    have ho : (encoding 3).counts R ![0,3,0] = 1 := by decide
    unfold moleculePower
    rw [hc,ho]
    norm_num
  have h2 : moleculePower R D ![0,3,2] = 1 := by
    have hc : (encoding 3).spectrum D ![0,3,2] = 1 := by decide
    have ho : (encoding 3).counts R ![0,3,2] = 1 := by decide
    unfold moleculePower
    rw [hc,ho]
    norm_num
  have h3 : moleculePower R D ![1,0,1] = 2 := by
    have hc : (encoding 3).spectrum D ![1,0,1] = 2 := by decide
    have ho : (encoding 3).counts R ![1,0,1] = 1 := by decide
    unfold moleculePower
    rw [hc,ho]
    norm_num
  have h4 : moleculePower R D ![2,3,0] = 1 := by
    have hc : (encoding 3).spectrum D ![2,3,0] = 1 := by decide
    have ho : (encoding 3).counts R ![2,3,0] = 1 := by decide
    unfold moleculePower
    rw [hc,ho]
    norm_num
  norm_num [relevant,List.map,List.prod_cons,h0,h1,h2,h3,h4]

private theorem scoreD : moleculeBinomialScore R D = 7884527613767555821875/1208925819614629174706176 := by
  rw [binomial_eq_list R D relevant relevant_nodup zeroD]
  have h0 : moleculeMarginal R D ![0,1,0] = 84375/262144 := by
    have hc : (encoding 3).spectrum D ![0,1,0] = 3 := by decide
    have ho : (encoding 3).counts R ![0,1,0] = 2 := by decide
    unfold moleculeMarginal
    rw [hc,ho]
    norm_num [Nat.choose]
  have h1 : moleculeMarginal R D ![0,3,0] = 50421/131072 := by
    have hc : (encoding 3).spectrum D ![0,3,0] = 1 := by decide
    have ho : (encoding 3).counts R ![0,3,0] = 1 := by decide
    unfold moleculeMarginal
    rw [hc,ho]
    norm_num [Nat.choose]
  have h2 : moleculeMarginal R D ![0,3,2] = 50421/131072 := by
    have hc : (encoding 3).spectrum D ![0,3,2] = 1 := by decide
    have ho : (encoding 3).counts R ![0,3,2] = 1 := by decide
    unfold moleculeMarginal
    rw [hc,ho]
    norm_num [Nat.choose]
  have h3 : moleculeMarginal R D ![1,0,1] = 729/2048 := by
    have hc : (encoding 3).spectrum D ![1,0,1] = 2 := by decide
    have ho : (encoding 3).counts R ![1,0,1] = 1 := by decide
    unfold moleculeMarginal
    rw [hc,ho]
    norm_num [Nat.choose]
  have h4 : moleculeMarginal R D ![2,3,0] = 50421/131072 := by
    have hc : (encoding 3).spectrum D ![2,3,0] = 1 := by decide
    have ho : (encoding 3).counts R ![2,3,0] = 1 := by decide
    unfold moleculeMarginal
    rw [hc,ho]
    norm_num [Nat.choose]
  norm_num [relevant,List.map,List.prod_cons,h0,h1,h2,h3,h4]

private theorem exact_strict : moleculeLikelihood R S < moleculeLikelihood R D := by
  apply molecule_exact_lt
  rw [powerS,powerD]
  norm_num

private theorem binomial_strict : moleculeBinomialScore R S < moleculeBinomialScore R D := by
  rw [scoreS,scoreD]
  norm_num


/-- General same-length exact ML implication, with stronger per-occurrence
feasibility, refuted in the canonical DNA model. -/
theorem exact_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      R.Valid → R.HistoricallyBridged → D.len = S.len →
      MoleculeCircuitCandidate R S → MoleculeCircuitCandidate R D →
      PerOccurrenceFeasible R S → PerOccurrenceFeasible R D →
      moleculeLikelihood R D ≤ moleculeLikelihood R S) := by
  intro h
  exact (not_le_of_gt exact_strict)
    (h S D 3 6 R valid bridged rfl candidateS candidateD perS perD)

theorem binomial_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      R.Valid → R.HistoricallyBridged → D.len = S.len →
      MoleculeCircuitCandidate R S → MoleculeCircuitCandidate R D →
      PerOccurrenceFeasible R S → PerOccurrenceFeasible R D →
      moleculeBinomialScore R D ≤ moleculeBinomialScore R S) := by
  intro h
  exact (not_le_of_gt binomial_strict)
    (h S D 3 6 R valid bridged rfl candidateS candidateD perS perD)

end HistoricalMolecule

namespace VariableMolecule
private abbrev S : DNAGenome := ⟨5,by decide,![0,0,0,3,3]⟩
private abbrev D : DNAGenome := ⟨6,by decide,![0,0,0,0,3,3]⟩
private def R : IndexedReadSample S 3 3 := ⟨![0,1,4]⟩

private theorem valid : R.Valid := by unfold IndexedReadSample.Valid; decide
private theorem bridged : R.PlacementBridged := by unfold IndexedReadSample.PlacementBridged; decide

private theorem candidateS : MoleculeCircuitCandidate R S := by
  apply circuit_from_checks
  · unfold VisitsObserved; decide
  · unfold StepsInGraph; decide
  · unfold StepsSurviveReduction; decide
  · unfold BidirectedCircuit OppositeAtInterior; decide
  · unfold Admissible; decide

private theorem candidateD : MoleculeCircuitCandidate R D := by
  apply circuit_from_checks
  · unfold VisitsObserved; decide
  · unfold StepsInGraph; decide
  · unfold StepsSurviveReduction; decide
  · unfold BidirectedCircuit OppositeAtInterior; decide
  · unfold Admissible; decide

private theorem domain : MoleculeBinomialDomain S D 3 := by
  unfold MoleculeBinomialDomain
  decide

private def relevant : List (DNARead 3) := [![0,0,0], ![0,0,3], ![3,0,0]]
private theorem relevant_nodup : relevant.Nodup := by decide
private theorem count_zero : ∀ w, w ∉ relevant.toFinset → (encoding 3).counts R w = 0 := by decide

private theorem zeroS : ∀ w, w ∉ relevant.toFinset →
    (encoding 3).counts R w = 0 ∧ (encoding 3).spectrum S w = 0 := by decide
private theorem powerS : (∏ w, moleculePower R S w) = 4 := by
  rw [power_eq_list R S relevant relevant_nodup count_zero]
  have h0 : moleculePower R S ![0,0,0] = 1 := by
    have hc : (encoding 3).spectrum S ![0,0,0] = 1 := by decide
    have ho : (encoding 3).counts R ![0,0,0] = 1 := by decide
    unfold moleculePower
    rw [hc,ho]
    norm_num
  have h1 : moleculePower R S ![0,0,3] = 2 := by
    have hc : (encoding 3).spectrum S ![0,0,3] = 2 := by decide
    have ho : (encoding 3).counts R ![0,0,3] = 1 := by decide
    unfold moleculePower
    rw [hc,ho]
    norm_num
  have h2 : moleculePower R S ![3,0,0] = 2 := by
    have hc : (encoding 3).spectrum S ![3,0,0] = 2 := by decide
    have ho : (encoding 3).counts R ![3,0,0] = 1 := by decide
    unfold moleculePower
    rw [hc,ho]
    norm_num
  norm_num [relevant,List.map,List.prod_cons,h0,h1,h2]

private theorem scoreS : moleculeBinomialScore R S = 139968/1953125 := by
  rw [binomial_eq_list R S relevant relevant_nodup zeroS]
  have h0 : moleculeMarginal R S ![0,0,0] = 48/125 := by
    have hc : (encoding 3).spectrum S ![0,0,0] = 1 := by decide
    have ho : (encoding 3).counts R ![0,0,0] = 1 := by decide
    unfold moleculeMarginal
    rw [hc,ho]
    norm_num [Nat.choose]
  have h1 : moleculeMarginal R S ![0,0,3] = 54/125 := by
    have hc : (encoding 3).spectrum S ![0,0,3] = 2 := by decide
    have ho : (encoding 3).counts R ![0,0,3] = 1 := by decide
    unfold moleculeMarginal
    rw [hc,ho]
    norm_num [Nat.choose]
  have h2 : moleculeMarginal R S ![3,0,0] = 54/125 := by
    have hc : (encoding 3).spectrum S ![3,0,0] = 2 := by decide
    have ho : (encoding 3).counts R ![3,0,0] = 1 := by decide
    unfold moleculeMarginal
    rw [hc,ho]
    norm_num [Nat.choose]
  norm_num [relevant,List.map,List.prod_cons,h0,h1,h2]

private theorem zeroD : ∀ w, w ∉ relevant.toFinset →
    (encoding 3).counts R w = 0 ∧ (encoding 3).spectrum D w = 0 := by decide
private theorem powerD : (∏ w, moleculePower R D w) = 8 := by
  rw [power_eq_list R D relevant relevant_nodup count_zero]
  have h0 : moleculePower R D ![0,0,0] = 2 := by
    have hc : (encoding 3).spectrum D ![0,0,0] = 2 := by decide
    have ho : (encoding 3).counts R ![0,0,0] = 1 := by decide
    unfold moleculePower
    rw [hc,ho]
    norm_num
  have h1 : moleculePower R D ![0,0,3] = 2 := by
    have hc : (encoding 3).spectrum D ![0,0,3] = 2 := by decide
    have ho : (encoding 3).counts R ![0,0,3] = 1 := by decide
    unfold moleculePower
    rw [hc,ho]
    norm_num
  have h2 : moleculePower R D ![3,0,0] = 2 := by
    have hc : (encoding 3).spectrum D ![3,0,0] = 2 := by decide
    have ho : (encoding 3).counts R ![3,0,0] = 1 := by decide
    unfold moleculePower
    rw [hc,ho]
    norm_num
  norm_num [relevant,List.map,List.prod_cons,h0,h1,h2]

private theorem scoreD : moleculeBinomialScore R D = 157464/1953125 := by
  rw [binomial_eq_list R D relevant relevant_nodup zeroD]
  have h0 : moleculeMarginal R D ![0,0,0] = 54/125 := by
    have hc : (encoding 3).spectrum D ![0,0,0] = 2 := by decide
    have ho : (encoding 3).counts R ![0,0,0] = 1 := by decide
    unfold moleculeMarginal
    rw [hc,ho]
    norm_num [Nat.choose]
  have h1 : moleculeMarginal R D ![0,0,3] = 54/125 := by
    have hc : (encoding 3).spectrum D ![0,0,3] = 2 := by decide
    have ho : (encoding 3).counts R ![0,0,3] = 1 := by decide
    unfold moleculeMarginal
    rw [hc,ho]
    norm_num [Nat.choose]
  have h2 : moleculeMarginal R D ![3,0,0] = 54/125 := by
    have hc : (encoding 3).spectrum D ![3,0,0] = 2 := by decide
    have ho : (encoding 3).counts R ![3,0,0] = 1 := by decide
    unfold moleculeMarginal
    rw [hc,ho]
    norm_num [Nat.choose]
  norm_num [relevant,List.map,List.prod_cons,h0,h1,h2]

private theorem exact_strict : moleculeLikelihood R S < moleculeLikelihood R D := by
  apply molecule_exact_lt
  rw [powerS,powerD]
  norm_num

private theorem binomial_strict : moleculeBinomialScore R S < moleculeBinomialScore R D := by
  rw [scoreS,scoreD]
  norm_num


/-- General unrestricted-length molecule ML conjecture with placement
bridging, refuted over the full DNA alphabet. -/
theorem exact_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      R.Valid → R.PlacementBridged →
      MoleculeCircuitCandidate R S → MoleculeCircuitCandidate R D →
      moleculeLikelihood R D ≤ moleculeLikelihood R S) := by
  intro h
  exact (not_le_of_gt exact_strict) (h S D 3 3 R valid bridged candidateS candidateD)

theorem binomial_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L n : ℕ) (R : IndexedReadSample S L n),
      R.Valid → R.PlacementBridged →
      MoleculeCircuitCandidate R S → MoleculeCircuitCandidate R D →
      MoleculeBinomialDomain S D L →
      moleculeBinomialScore R D ≤ moleculeBinomialScore R S) := by
  intro h
  exact (not_le_of_gt binomial_strict)
    (h S D 3 3 R valid bridged candidateS candidateD domain)

end VariableMolecule

#print axioms Placement.exact_conjecture_false
#print axioms Placement.binomial_conjecture_false
#print axioms HistoricalMolecule.exact_conjecture_false
#print axioms HistoricalMolecule.binomial_conjecture_false
#print axioms VariableMolecule.exact_conjecture_false
#print axioms VariableMolecule.binomial_conjecture_false
end AssemblyP1.DNARefutations
