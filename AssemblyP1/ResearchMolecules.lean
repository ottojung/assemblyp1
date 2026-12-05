import AssemblyP1.ResearchQuestions
import AssemblyP1.Section62BidirectedFlow
import AssemblyP1.HistoricalCoverageSameLengthWitnesses
import AssemblyP1.Section62BridgingCounterexample

/-!
# Molecule research questions

This layer concerns full-overlap spelled bidirected circuits, not arbitrary
feasible signed flows. Reverse-complement read classes are distinct from
oriented read strings. Historical bridging uses the common matched-string predicate, including
the shared-middle-endpoint convention. Both historical witnesses are
checked against this predicate, not merely its older strict-interleaving version.
-/
namespace AssemblyP1.ResearchMolecules
open SourceFaithfulIs ResearchQuestions Section62Flow
open scoped BigOperators

variable {α W C : Type} [DecidableEq α] [DecidableEq W] [DecidableEq C] [Fintype C]

/-- An encoding of actual length-L strands, together with the class map and
canonical representatives used by the bidirected overlap graph. -/
structure MoleculeEncoding (α W C : Type) (L : ℕ) where
  encode : (Fin L → α) → W
  letters : W → List α
  complement : α → α
  rc : W → W
  rep : W → W
  cls : W → C

namespace MoleculeEncoding
variable {L : ℕ} (M : MoleculeEncoding α W C L)

/-- Actual DNA reverse complement on an oriented word. -/
def reverseWord (w : Fin L → α) : Fin L → α :=
  fun i => M.complement (w i.rev)

/-- The representation is faithful on length-L strands: letters, reverse
complement, the representative and class code all describe the same
reverse-complement pairs. No condition on irrelevant non-read words is needed. -/
def Faithful : Prop :=
  Function.Involutive M.complement ∧
  (∀ w, M.letters (M.encode w) = List.ofFn w) ∧
  (∀ w, M.rc (M.encode w) = M.encode (M.reverseWord w)) ∧
  (∀ w, M.rep (M.encode w) = M.encode w ∨
    M.rep (M.encode w) = M.rc (M.encode w)) ∧
  (∀ w v, M.cls (M.encode w) = M.cls (M.encode v) ↔
    w = v ∨ w = M.reverseWord v) ∧
  (∀ w v, M.rep (M.encode w) = M.rep (M.encode v) ↔
    M.cls (M.encode w) = M.cls (M.encode v))

/-- Class multiplicities counted directly from a genuine circular genome. -/
def spectrum (D : Genome α) (c : C) : ℕ :=
  ((List.finRange D.len).filter (fun i => decide (M.cls (M.encode (D.window L i)) = c))).length

/-- Class multiplicities in the actual generated sample, including repeated starts. -/
def counts {S : Genome α} {n : ℕ} (R : IndexedReadSample S L n) (c : C) : ℕ :=
  ((List.ofFn R.starts).filter (fun i => decide (M.cls (M.encode (S.window L i)) = c))).length

/-- The observed vertices are exactly the representative read molecules, each
listed once. Their order is immaterial to the mathematical problem. -/
def ObservedVertices {S : Genome α} {n : ℕ} (R : IndexedReadSample S L n) (verts : List W) : Prop :=
  verts.Nodup ∧ verts.toFinset = Finset.univ.image (fun i => M.rep (M.encode (R.reads i)))

/-- The circular full-overlap spelling induced by the candidate itself. -/
def spelling (D : Genome α) : Spelling α W D.len :=
  ⟨fun i => M.encode (D.window L i),D.len_pos⟩

/-- A real candidate circuit, with its own walk flow, no terminals, and
throughput equal to its own class multiplicities. -/
def CircuitCandidate (verts : List W) (D : Genome α) : Prop :=
  SpelledFeasible62 α W M.letters M.rep M.rc L (L-1) verts
    (M.spelling D) ((M.spelling D).flow M.rep L) (noTerminals W)
    (fun w => M.spectrum D (M.cls w))

/-- Exact multinomial likelihood. The observation-only multinomial
coefficient is included; the normalization uses the candidate length. -/
def exactLikelihood {S : Genome α} {n : ℕ} (R : IndexedReadSample S L n) (D : Genome α) : ℚ :=
  ((n.factorial : ℚ) / ∏ c : C, ((M.counts R c).factorial : ℚ)) *
    ((∏ c : C, (M.spectrum D c : ℚ) ^ M.counts R c) / (D.len : ℚ)^n)

/-- The source product-binomial surrogate, using the true external length.
Same-length candidates automatically use valid binomial probabilities. -/
def binomialScore {S : Genome α} {n : ℕ} (R : IndexedReadSample S L n) (D : Genome α) : ℚ :=
  ∏ c : C, (Nat.choose n (M.counts R c) : ℚ) *
    ((M.spectrum D c : ℚ) / S.len) ^ M.counts R c *
    (1 - (M.spectrum D c : ℚ) / S.len) ^ (n - M.counts R c)

/-- The strengthened (non-source) per-occurrence constraint. -/
def PerOccurrence {S : Genome α} {n : ℕ} (R : IndexedReadSample S L n) (D : Genome α) : Prop :=
  ∀ c, M.counts R c ≤ M.spectrum D c

end MoleculeEncoding

/-- Literal historical bridging used for the source-model molecule witnesses.
This predicate retains the four-distinct-endpoint convention. -/
def LiteralHistoricallyBridged {S : Genome α} {L n : ℕ} (R : IndexedReadSample S L n) : Prop :=
  HistoricalCovers.HistoricalInformationFeasibleLiteral S L R.placements

/-- The same-length historical molecule conjecture, even with both candidates
satisfying the strengthened per-occurrence constraint. Universal in genomes,
sample length, read length, encodings and observed graph. -/
def HistoricalMoleculePerOccurrenceImpliesML : Prop :=
  ∀ (α W C : Type) [DecidableEq α] [DecidableEq W] [DecidableEq C] [Fintype C]
    (L n : ℕ) (M : MoleculeEncoding α W C L) (S D : Genome α)
    (R : IndexedReadSample S L n) (verts : List W),
    M.Faithful → R.Valid → R.HistoricallyBridged →
    M.ObservedVertices R verts → D.len = S.len →
    M.CircuitCandidate verts S → M.CircuitCandidate verts D →
    M.PerOccurrence R S → M.PerOccurrence R D →
    M.exactLikelihood R D ≤ M.exactLikelihood R S

/-- The same question with the actual fixed-reference binomial objective. -/
def HistoricalMoleculePerOccurrenceImpliesBinomial : Prop :=
  ∀ (α W C : Type) [DecidableEq α] [DecidableEq W] [DecidableEq C] [Fintype C]
    (L n : ℕ) (M : MoleculeEncoding α W C L) (S D : Genome α)
    (R : IndexedReadSample S L n) (verts : List W),
    M.Faithful → R.Valid → R.HistoricallyBridged →
    M.ObservedVertices R verts → D.len = S.len →
    M.CircuitCandidate verts S → M.CircuitCandidate verts D →
    M.PerOccurrence R S → M.PerOccurrence R D →
    M.binomialScore R D ≤ M.binomialScore R S

/-- The weaker source per-vertex restriction, with no per-occurrence premise. -/
def HistoricalMoleculeImpliesML : Prop :=
  ∀ (α W C : Type) [DecidableEq α] [DecidableEq W] [DecidableEq C] [Fintype C]
    (L n : ℕ) (M : MoleculeEncoding α W C L) (S D : Genome α)
    (R : IndexedReadSample S L n) (verts : List W),
    M.Faithful → R.Valid → R.HistoricallyBridged →
    M.ObservedVertices R verts → D.len = S.len →
    M.CircuitCandidate verts S → M.CircuitCandidate verts D →
    M.exactLikelihood R D ≤ M.exactLikelihood R S

def HistoricalMoleculeImpliesBinomial : Prop :=
  ∀ (α W C : Type) [DecidableEq α] [DecidableEq W] [DecidableEq C] [Fintype C]
    (L n : ℕ) (M : MoleculeEncoding α W C L) (S D : Genome α)
    (R : IndexedReadSample S L n) (verts : List W),
    M.Faithful → R.Valid → R.HistoricallyBridged →
    M.ObservedVertices R verts → D.len = S.len →
    M.CircuitCandidate verts S → M.CircuitCandidate verts D →
    M.binomialScore R D ≤ M.binomialScore R S

namespace W2
open PerOccurrenceSameLengthCounterexample

def encoding : MoleculeEncoding Base W3 (Fin 64) 3 :=
  ⟨id,toList3,comp,rc3,rep3,cls⟩

-- All words are length three over the explicit finite alphabet.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem encoding_faithful : encoding.Faithful := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a; cases a <;> rfl
  · decide
  · decide
  · decide
  · decide
  · decide

abbrev D : Genome Base := ⟨8,by decide,competitor⟩
def sample : IndexedReadSample truthGenome 3 6 := ⟨![1,3,4,5,6,7]⟩

theorem valid : sample.Valid := by unfold IndexedReadSample.Valid; decide

local instance (S : Genome Base) (L : ℕ) (R : Finset (Fin S.len))
    (e : ℕ) (a b : Fin S.len) : Decidable (BridgesRepeat S L R e a b) := by
  unfold BridgesRepeat
  infer_instance

open HistoricalCovers HistoricalSharedEndpoint in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bridged : sample.HistoricallyBridged := by
  apply feasible_of_certificates truthGenome 3 sample.observed
  · decide
  · decide
  · decide
  · have hlong : ∀ (e : Fin 8) (a b : Fin 8), truthGenome.IsRepeat e.val a b →
        3 < e.val + 2 → (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 4 ∧ b = 6) ∨ (a = 6 ∧ b = 4) := by decide
    intro e f a b c d he hf hle hlf
    rcases hlong e a b he hle with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hlong f c d hf hlf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem vertices : encoding.ObservedVertices sample readVerts := by
  unfold MoleculeEncoding.ObservedVertices; decide

theorem count_eq : encoding.counts sample = obs := by
  funext c
  have h : ∀ c : Fin 64, encoding.counts sample c = obs c := by decide
  exact h c

theorem specS_eq : encoding.spectrum truthGenome = dS := by
  funext c
  have h : ∀ c : Fin 64, encoding.spectrum truthGenome c = dS c := by decide
  exact h c

theorem specD_eq : encoding.spectrum D = dD := by
  funext c
  have h : ∀ c : Fin 64, encoding.spectrum D c = dD c := by decide
  exact h c

theorem spellS_eq : encoding.spelling truthGenome = spellTruth := by
  have h : (encoding.spelling truthGenome).strand = spellTruth.strand := by
    funext i
    fin_cases i <;> decide
  cases h' : encoding.spelling truthGenome
  cases h'' : spellTruth
  rw [h',h''] at h
  congr

theorem spellD_eq : encoding.spelling D = spellCompetitor := by
  have h : (encoding.spelling D).strand = spellCompetitor.strand := by
    funext i
    fin_cases i <;> decide
  cases h' : encoding.spelling D
  cases h'' : spellCompetitor
  rw [h',h''] at h
  congr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem feasibleS : encoding.CircuitCandidate readVerts truthGenome := by
  unfold MoleculeEncoding.CircuitCandidate
  rw [spellS_eq,specS_eq]
  change SpelledFeasible62 Base W3 toList3 rep3 rc3 3 2 readVerts spellTruth
    (spellTruth.flow rep3 3) (noTerminals W3) dS'
  refine ⟨truth_visits_observed,truth_steps_in_graph,
    truth_steps_survive_reduction,truth_bidirected_circuit,?_⟩
  change Feasible62 Base W3 rep3 readVerts graph (spellTruth.flow rep3 3) noTerm dS'
  rw [graph_eq]
  unfold Feasible62 Admissible
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem feasibleD : encoding.CircuitCandidate readVerts D := by
  unfold MoleculeEncoding.CircuitCandidate
  rw [spellD_eq,specD_eq]
  change SpelledFeasible62 Base W3 toList3 rep3 rc3 3 2 readVerts spellCompetitor
    (spellCompetitor.flow rep3 3) (noTerminals W3) dD'
  refine ⟨competitor_visits_observed,competitor_steps_in_graph,
    competitor_steps_survive_reduction,competitor_bidirected_circuit,?_⟩
  change Feasible62 Base W3 rep3 readVerts graph (spellCompetitor.flow rep3 3) noTerm dD'
  rw [graph_eq]
  unfold Feasible62 Admissible
  decide

theorem perS : encoding.PerOccurrence sample truthGenome := by
  unfold MoleculeEncoding.PerOccurrence
  rw [count_eq,specS_eq]
  exact truth_peroccurrence

theorem perD : encoding.PerOccurrence sample D := by
  unfold MoleculeEncoding.PerOccurrence
  rw [count_eq,specD_eq]
  exact competitor_peroccurrence

theorem exact_strict : encoding.exactLikelihood sample truthGenome <
    encoding.exactLikelihood sample D := by
  unfold MoleculeEncoding.exactLikelihood
  rw [count_eq,specS_eq,specD_eq]
  change ((Nat.factorial 6 : ℚ) / ∏ c : Fin 64, (Nat.factorial (obs c):ℚ)) *
    (exactLik dS obs / 8^6) <
      ((Nat.factorial 6 : ℚ) / ∏ c : Fin 64, (Nat.factorial (obs c):ℚ)) *
    (exactLik dD obs / 8^6)
  apply mul_lt_mul_of_pos_left
  · exact div_lt_div_of_pos_right exact_competitor_strictly_better (by norm_num)
  · exact div_pos (by norm_num) (Finset.prod_pos (fun c _ =>
      Nat.cast_pos.mpr (Nat.factorial_pos (obs c))))

theorem binomial_strict : encoding.binomialScore sample truthGenome <
    encoding.binomialScore sample D := by
  unfold MoleculeEncoding.binomialScore
  rw [count_eq,specS_eq,specD_eq]
  exact competitor_strictly_better
end W2

/-- The explicit universal conjecture is false, even under per-occurrence
feasibility, not just per-vertex feasibility. -/
theorem historical_molecule_per_occurrence_conjecture_false :
    ¬ HistoricalMoleculePerOccurrenceImpliesML := by
  intro h
  exact (not_le_of_gt W2.exact_strict)
    (h _ _ _ 3 6 W2.encoding _ _ W2.sample _ W2.encoding_faithful W2.valid
      W2.bridged W2.vertices rfl W2.feasibleS W2.feasibleD W2.perS W2.perD)

/-- The fixed-N surrogate conjecture fails independently. -/
theorem historical_molecule_per_occurrence_binomial_conjecture_false :
    ¬ HistoricalMoleculePerOccurrenceImpliesBinomial := by
  intro h
  exact (not_le_of_gt W2.binomial_strict)
    (h _ _ _ 3 6 W2.encoding _ _ W2.sample _ W2.encoding_faithful W2.valid
      W2.bridged W2.vertices rfl W2.feasibleS W2.feasibleD W2.perS W2.perD)

theorem historical_molecule_conjecture_false : ¬ HistoricalMoleculeImpliesML := by
  intro h
  apply historical_molecule_per_occurrence_conjecture_false
  intro A W C _ _ _ _ L n M S D R verts hf hv hb ho hl hs hd _ _
  exact h A W C L n M S D R verts hf hv hb ho hl hs hd

theorem historical_molecule_binomial_conjecture_false :
    ¬ HistoricalMoleculeImpliesBinomial := by
  intro h
  apply historical_molecule_per_occurrence_binomial_conjecture_false
  intro A W C _ _ _ _ L n M S D R verts hf hv hb ho hl hs hd _ _
  exact h A W C L n M S D R verts hf hv hb ho hl hs hd

#print axioms historical_molecule_conjecture_false
#print axioms historical_molecule_binomial_conjecture_false
#print axioms historical_molecule_per_occurrence_conjecture_false
#print axioms historical_molecule_per_occurrence_binomial_conjecture_false
namespace W1
open SameLengthSection62Counterexample

def encoding : MoleculeEncoding Base Strand3 (Fin 8) 3 :=
  ⟨List.ofFn,toList3,comp,rc3,rep3,repCode⟩

-- All words are length three over the explicit finite alphabet.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem encoding_faithful : encoding.Faithful := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a; cases a <;> rfl
  · decide
  · decide
  · decide
  · decide
  · decide

abbrev D : Genome Base := ⟨6,by decide,competitor⟩
def sample : IndexedReadSample truthGenome 3 5 := ⟨![0,0,1,3,5]⟩

theorem valid : sample.Valid := by unfold IndexedReadSample.Valid; decide

local instance (S : Genome Base) (L : ℕ) (R : Finset (Fin S.len))
    (e : ℕ) (a b : Fin S.len) : Decidable (BridgesRepeat S L R e a b) := by
  unfold BridgesRepeat
  infer_instance

open HistoricalCovers HistoricalSharedEndpoint in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bridged : sample.HistoricallyBridged := by
  apply feasible_of_certificates truthGenome 3 sample.observed
  · decide
  · decide
  · decide
  · have hlong : ∀ (e : Fin 6) (a b : Fin 6), truthGenome.IsRepeat e.val a b →
        3 < e.val + 2 → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) := by decide
    intro e f a b c d he hf hle hlf
    rcases hlong e a b he hle with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hlong f c d hf hlf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem vertices : encoding.ObservedVertices sample readVerts := by
  unfold MoleculeEncoding.ObservedVertices; decide

theorem count_eq : encoding.counts sample = obs := by
  funext c
  have h : ∀ c : Fin 8, encoding.counts sample c = obs c := by decide
  exact h c

theorem specS_eq : encoding.spectrum truthGenome = dS := by
  funext c
  have h : ∀ c : Fin 8, encoding.spectrum truthGenome c = dS c := by decide
  exact h c

theorem specD_eq : encoding.spectrum D = dD := by
  funext c
  have h : ∀ c : Fin 8, encoding.spectrum D c = dD c := by decide
  exact h c

theorem spellS_eq : encoding.spelling truthGenome = spellTruth := by
  have h : (encoding.spelling truthGenome).strand = spellTruth.strand := by
    funext i
    fin_cases i <;> decide
  cases h' : encoding.spelling truthGenome
  cases h'' : spellTruth
  rw [h',h''] at h
  congr

theorem spellD_eq : encoding.spelling D = spellCompetitor := by
  have h : (encoding.spelling D).strand = spellCompetitor.strand := by
    funext i
    fin_cases i <;> decide
  cases h' : encoding.spelling D
  cases h'' : spellCompetitor
  rw [h',h''] at h
  congr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem feasibleS : encoding.CircuitCandidate readVerts truthGenome := by
  unfold MoleculeEncoding.CircuitCandidate
  rw [spellS_eq,specS_eq]
  change SpelledFeasible62 Base Strand3 toList3 rep3 rc3 3 2 readVerts spellTruth
    (spellTruth.flow rep3 3) (noTerminals Strand3) dS'
  refine ⟨truth_visits_observed,?_,?_,truth_bidirected_circuit,?_⟩
  · change StepsInGraph rep3 3 spellTruth graph; rw [graph_eq]; exact truth_steps_in_graph
  · change StepsSurviveReduction Base Strand3 toList3 rep3 rc3 3 readVerts spellTruth graph
    rw [graph_eq]; exact truth_steps_survive_reduction
  change Feasible62 Base Strand3 rep3 readVerts graph (spellTruth.flow rep3 3) noTerm dS'
  rw [graph_eq]
  constructor
  · unfold Admissible; decide
  · exact noTerminals_usage_zero _

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem feasibleD : encoding.CircuitCandidate readVerts D := by
  unfold MoleculeEncoding.CircuitCandidate
  rw [spellD_eq,specD_eq]
  change SpelledFeasible62 Base Strand3 toList3 rep3 rc3 3 2 readVerts spellCompetitor
    (spellCompetitor.flow rep3 3) (noTerminals Strand3) dD'
  refine ⟨competitor_visits_observed,?_,?_,competitor_bidirected_circuit,?_⟩
  · change StepsInGraph rep3 3 spellCompetitor graph; rw [graph_eq]; exact competitor_steps_in_graph
  · change StepsSurviveReduction Base Strand3 toList3 rep3 rc3 3 readVerts spellCompetitor graph
    rw [graph_eq]; exact competitor_steps_survive_reduction
  change Feasible62 Base Strand3 rep3 readVerts graph (spellCompetitor.flow rep3 3) noTerm dD'
  rw [graph_eq]
  constructor
  · unfold Admissible; decide
  · exact noTerminals_usage_zero _

theorem counts_values : encoding.counts sample = ![2,1,1,0,1,0,0,0] := by
  rw [count_eq]; funext c; fin_cases c <;> decide

theorem spectrumS_values : encoding.spectrum truthGenome = ![1,1,3,0,1,0,0,0] := by
  rw [specS_eq]; funext c; fin_cases c <;> decide

theorem spectrumD_values : encoding.spectrum D = ![3,1,1,0,1,0,0,0] := by
  rw [specD_eq]; funext c; fin_cases c <;> decide

theorem exact_ratio : encoding.exactLikelihood sample D / encoding.exactLikelihood sample truthGenome = 3 := by
  unfold MoleculeEncoding.exactLikelihood
  rw [counts_values,spectrumS_values,spectrumD_values]
  norm_num [Fin.prod_univ_succ,truthGenome,D, show Nat.choose 5 2 = 10 by decide]

theorem binomial_ratio : encoding.binomialScore sample D / encoding.binomialScore sample truthGenome = 5 := by
  unfold MoleculeEncoding.binomialScore
  rw [counts_values,spectrumS_values,spectrumD_values]
  norm_num [Fin.prod_univ_succ,truthGenome,D, show Nat.choose 5 2 = 10 by decide]

theorem exact_strict : encoding.exactLikelihood sample truthGenome < encoding.exactLikelihood sample D := by
  unfold MoleculeEncoding.exactLikelihood
  rw [counts_values,spectrumS_values,spectrumD_values]
  norm_num [Fin.prod_univ_succ,truthGenome,D, show Nat.choose 5 2 = 10 by decide]

theorem binomial_strict : encoding.binomialScore sample truthGenome < encoding.binomialScore sample D := by
  unfold MoleculeEncoding.binomialScore
  rw [counts_values,spectrumS_values,spectrumD_values]
  norm_num [Fin.prod_univ_succ,truthGenome,D, show Nat.choose 5 2 = 10 by decide]

end W1

/-- W1 independently refutes the historical molecule conjecture. -/
theorem historical_molecule_conjecture_false_W1 : ¬ HistoricalMoleculeImpliesML := by
  intro h
  exact (not_le_of_gt W1.exact_strict)
    (h _ _ _ 3 5 W1.encoding _ _ W1.sample _ W1.encoding_faithful
      W1.valid W1.bridged W1.vertices rfl W1.feasibleS W1.feasibleD)

theorem historical_molecule_binomial_conjecture_false_W1 :
    ¬ HistoricalMoleculeImpliesBinomial := by
  intro h
  exact (not_le_of_gt W1.binomial_strict)
    (h _ _ _ 3 5 W1.encoding _ _ W1.sample _ W1.encoding_faithful
      W1.valid W1.bridged W1.vertices rfl W1.feasibleS W1.feasibleD)

namespace Variable
open Section62BridgingCounterexample

def encoding : MoleculeEncoding Base Strand3 (Fin 8) 3 :=
  ⟨List.ofFn,toList3,comp,rc3,rep3,repCode⟩

-- All words are length three over the explicit finite alphabet.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem encoding_faithful : encoding.Faithful := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a; cases a <;> rfl
  · decide
  · decide
  · decide
  · decide
  · decide

abbrev D : Genome Base := ⟨6,by decide,competitor⟩
def sample : IndexedReadSample truthGenome 3 3 := ⟨![0,1,4]⟩

theorem valid : sample.Valid := by unfold IndexedReadSample.Valid; decide

theorem bridged : sample.PlacementBridged := by
  have h : sample.placements = realizedStarts := by decide
  unfold IndexedReadSample.PlacementBridged
  rw [h]
  exact truth_information_feasible

theorem vertices : encoding.ObservedVertices sample readVerts := by
  unfold MoleculeEncoding.ObservedVertices; decide

theorem count_eq : encoding.counts sample = obs := by
  funext c
  have h : ∀ c : Fin 8, encoding.counts sample c = obs c := by decide
  exact h c

theorem specS_eq : encoding.spectrum truthGenome = dS := by
  funext c
  have h : ∀ c : Fin 8, encoding.spectrum truthGenome c = dS c := by decide
  exact h c

theorem specD_eq : encoding.spectrum D = dD := by
  funext c
  have h : ∀ c : Fin 8, encoding.spectrum D c = dD c := by decide
  exact h c

theorem spellS_eq : encoding.spelling truthGenome = spellTruth := by
  have h : (encoding.spelling truthGenome).strand = spellTruth.strand := by
    funext i
    fin_cases i <;> decide
  cases h' : encoding.spelling truthGenome
  cases h'' : spellTruth
  rw [h',h''] at h
  congr

theorem spellD_eq : encoding.spelling D = spellCompetitor := by
  have h : (encoding.spelling D).strand = spellCompetitor.strand := by
    funext i
    fin_cases i <;> decide
  cases h' : encoding.spelling D
  cases h'' : spellCompetitor
  rw [h',h''] at h
  congr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem feasibleS : encoding.CircuitCandidate readVerts truthGenome := by
  unfold MoleculeEncoding.CircuitCandidate
  rw [spellS_eq,specS_eq]
  change SpelledFeasible62 Base Strand3 toList3 rep3 rc3 3 2 readVerts spellTruth
    (spellTruth.flow rep3 3) (noTerminals Strand3) dS'
  refine ⟨truth_visits_observed,?_,?_,truth_bidirected_circuit,?_⟩
  · change StepsInGraph rep3 3 spellTruth graph; rw [graph_eq]; exact truth_steps_in_graph
  · change StepsSurviveReduction Base Strand3 toList3 rep3 rc3 3 readVerts spellTruth graph
    rw [graph_eq]; exact truth_steps_survive_reduction
  change Feasible62 Base Strand3 rep3 readVerts graph (spellTruth.flow rep3 3) noTerm dS'
  rw [graph_eq]
  constructor
  · unfold Admissible; decide
  · exact noTerminals_usage_zero _

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem feasibleD : encoding.CircuitCandidate readVerts D := by
  unfold MoleculeEncoding.CircuitCandidate
  rw [spellD_eq,specD_eq]
  change SpelledFeasible62 Base Strand3 toList3 rep3 rc3 3 2 readVerts spellCompetitor
    (spellCompetitor.flow rep3 3) (noTerminals Strand3) dD'
  refine ⟨competitor_visits_observed,?_,?_,competitor_bidirected_circuit,?_⟩
  · change StepsInGraph rep3 3 spellCompetitor graph; rw [graph_eq]; exact competitor_steps_in_graph
  · change StepsSurviveReduction Base Strand3 toList3 rep3 rc3 3 readVerts spellCompetitor graph
    rw [graph_eq]; exact competitor_steps_survive_reduction
  change Feasible62 Base Strand3 rep3 readVerts graph (spellCompetitor.flow rep3 3) noTerm dD'
  rw [graph_eq]
  constructor
  · unfold Admissible; decide
  · exact noTerminals_usage_zero _

theorem counts_values : encoding.counts sample = ![1,1,0,0,1,0,0,0] := by
  rw [count_eq]; funext c; fin_cases c <;> decide

theorem spectrumS_values : encoding.spectrum truthGenome = ![1,2,0,0,2,0,0,0] := by
  rw [specS_eq]; funext c; fin_cases c <;> decide

theorem spectrumD_values : encoding.spectrum D = ![2,2,0,0,2,0,0,0] := by
  rw [specD_eq]; funext c; fin_cases c <;> decide

theorem exact_ratio : encoding.exactLikelihood sample D / encoding.exactLikelihood sample truthGenome = 125/108 := by
  unfold MoleculeEncoding.exactLikelihood
  rw [counts_values,spectrumS_values,spectrumD_values]
  norm_num [Fin.prod_univ_succ,truthGenome,D, show Nat.choose 5 2 = 10 by decide]

theorem binomial_ratio : encoding.binomialScore sample D / encoding.binomialScore sample truthGenome = 9/8 := by
  unfold MoleculeEncoding.binomialScore
  rw [counts_values,spectrumS_values,spectrumD_values]
  norm_num [Fin.prod_univ_succ,truthGenome,D, show Nat.choose 5 2 = 10 by decide]

theorem exact_strict : encoding.exactLikelihood sample truthGenome < encoding.exactLikelihood sample D := by
  unfold MoleculeEncoding.exactLikelihood
  rw [counts_values,spectrumS_values,spectrumD_values]
  norm_num [Fin.prod_univ_succ,truthGenome,D, show Nat.choose 5 2 = 10 by decide]

theorem binomial_strict : encoding.binomialScore sample truthGenome < encoding.binomialScore sample D := by
  unfold MoleculeEncoding.binomialScore
  rw [counts_values,spectrumS_values,spectrumD_values]
  norm_num [Fin.prod_univ_succ,truthGenome,D, show Nat.choose 5 2 = 10 by decide]

end Variable

/-- Unrestricted-length full-overlap molecule ML under sampled placements. -/
def PlacementMoleculeImpliesML : Prop :=
  ∀ (α W C : Type) [DecidableEq α] [DecidableEq W] [DecidableEq C] [Fintype C]
    (L n : ℕ) (M : MoleculeEncoding α W C L) (S D : Genome α)
    (R : IndexedReadSample S L n) (verts : List W),
    M.Faithful → R.Valid → R.PlacementBridged → M.ObservedVertices R verts →
    M.CircuitCandidate verts S → M.CircuitCandidate verts D →
    M.exactLikelihood R D ≤ M.exactLikelihood R S

/-- The variable-length fixed-reference binomial conjecture, restricted
to competitors whose class probabilities are in the binomial domain. -/
def PlacementMoleculeImpliesBinomial : Prop :=
  ∀ (α W C : Type) [DecidableEq α] [DecidableEq W] [DecidableEq C] [Fintype C]
    (L n : ℕ) (M : MoleculeEncoding α W C L) (S D : Genome α)
    (R : IndexedReadSample S L n) (verts : List W),
    M.Faithful → R.Valid → R.PlacementBridged → M.ObservedVertices R verts →
    M.CircuitCandidate verts S → M.CircuitCandidate verts D →
    (∀ c, M.spectrum D c ≤ S.len) → M.binomialScore R D ≤ M.binomialScore R S

theorem placement_molecule_conjecture_false : ¬ PlacementMoleculeImpliesML := by
  intro h
  exact (not_le_of_gt Variable.exact_strict)
    (h _ _ _ 3 3 Variable.encoding _ _ Variable.sample _ Variable.encoding_faithful
      Variable.valid Variable.bridged Variable.vertices Variable.feasibleS Variable.feasibleD)

theorem placement_molecule_binomial_conjecture_false : ¬ PlacementMoleculeImpliesBinomial := by
  intro h
  have hd : ∀ c, Variable.encoding.spectrum Variable.D c ≤ 5 := by decide
  exact (not_le_of_gt Variable.binomial_strict)
    (h _ _ _ 3 3 Variable.encoding _ _ Variable.sample _ Variable.encoding_faithful
      Variable.valid Variable.bridged Variable.vertices Variable.feasibleS Variable.feasibleD hd)

#print axioms placement_molecule_conjecture_false
#print axioms placement_molecule_binomial_conjecture_false
#print axioms Variable.exact_ratio
#print axioms W1.exact_ratio
#print axioms historical_molecule_conjecture_false_W1
#print axioms historical_molecule_binomial_conjecture_false_W1

end AssemblyP1.ResearchMolecules
