import AssemblyP1.ResearchQuestions
import AssemblyP1.SameLength62Uniqueness
import AssemblyP1.MLEscape

/-!
# Positive finite reconstruction results

The hypotheses describe the actual observed sample, the truth's candidacy
and the competing genome; the conclusion is a spectrum identity, likelihood
identity and rotation equivalence, not a conditional certificate.
-/
namespace AssemblyP1.ResearchOrientedRigidity
open SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open scoped BigOperators

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A mass-G circulation, positive precisely on the truth's full-overlap graph. -/
def SupportedCirculation (S : Genome α) (L : ℕ) (c : (Fin L → α) → ℕ) : Prop :=
  MLEscape.IsMassGPositiveCirculation S.len_pos S.sym c

/-- The truth's observed graph is formed from the sample, not independent vertices. -/
def OrientedCircuitCandidate {S : Genome α} {L n : ℕ}
    (R : IndexedReadSample S L n) (D : Genome α) (oMin : ℕ) : Prop :=
  ∃ verts : List (Fin L → α), verts.toFinset = R.observed ∧
    SameLength62Maximizer.Is62Candidate62 D verts List.ofFn id id oMin

/-- Both candidates use the same observed vertex list and reduction. -/
def CommonOrientedCircuitCandidates {S : Genome α} {L n : ℕ}
    (R : IndexedReadSample S L n) (D : Genome α) (oMin : ℕ) : Prop :=
  ∃ verts : List (Fin L → α), verts.toFinset = R.observed ∧
    SameLength62Maximizer.Is62Candidate62 S verts List.ofFn id id oMin ∧
    SameLength62Maximizer.Is62Candidate62 D verts List.ofFn id id oMin

/-- The positive placement-based rigidity claim, stated for arbitrary
generated samples and positive integer circulations. -/
def PlacementImpliesCirculationRigidity (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Genome α) (L n : ℕ) (R : IndexedReadSample S L n),
    R.Valid → R.PlacementBridged →
    ∀ c, SupportedCirculation S L c → ∀ w, c w = readCount S L w

omit [Fintype α] [DecidableEq α] in
theorem placements_eq_realizedStarts {S : Genome α} {L n : ℕ}
    (R : IndexedReadSample S L n) :
    R.placements = OrientedSameLengthML.realizedStarts R.starts := by
  ext i
  simp [IndexedReadSample.placements,OrientedSameLengthML.mem_realizedStarts]

/-- Under the full sampled-placement information predicate, the positive
mass-G spectrum circulation is unique. No repeat-bound premise is assumed. -/
theorem placement_circulation_rigidity : PlacementImpliesCirculationRigidity α := by
  intro S L n R hv hb c hc w
  unfold IndexedReadSample.PlacementBridged at hb
  rw [placements_eq_realizedStarts R] at hb
  have hno := BridgingBridge.informationFeasible_no_long_triple_repeat hv.1 hb
  exact OrientedFinal.oriented_same_length_spectrum_rigidity S.len_pos S.sym
    hv.1 hv.2.1 hno c hc.1 hc.2.1 hc.2.2 w

/-- Same-length, shared-support genomes have the same full spectrum under
the actual placement-based information predicate. -/
theorem placement_same_support_spectrum {S : Genome α} {L n : ℕ}
    (R : IndexedReadSample S L n) (hv : R.Valid) (hb : R.PlacementBridged)
    (D : Genome α) (hlen : D.len = S.len) (hs : readSupport D L = readSupport S L) :
    ∀ w, readCount D L w = readCount S L w := by
  rcases S with ⟨G,hG,s⟩
  rcases D with ⟨K,hK,d⟩
  change K = G at hlen
  subst K
  unfold IndexedReadSample.PlacementBridged at hb
  rw [placements_eq_realizedStarts R] at hb
  exact SameLength62TieUniqueness.Is_spectrum_eq_of_support_eq hG hv.1 hv.2.1
    s R.starts hb d hs

/-- Equal length and spectrum imply equality of both likelihood objectives
on the same actual observation. -/
theorem likelihood_eq_of_spectrum {S : Genome α} {L n : ℕ}
    (R : IndexedReadSample S L n) (D : Genome α) (hlen : D.len = S.len)
    (hs : ∀ w, readCount D L w = readCount S L w) :
    R.likelihood D = R.likelihood S ∧ R.binomialScore D = R.binomialScore S := by
  constructor
  · unfold IndexedReadSample.likelihood exactMultinomialLikelihood iidLikelihood readMass
    simp_rw [hs,hlen]
  · unfold IndexedReadSample.binomialScore productBinomialLikelihood binomialMarginal
    simp_rw [hs]

/-- The positive source-oriented reconstruction formulation, including the
essential premise that the truth itself is a genuine candidate. -/
def PlacementCircuitRecovery (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Genome α) (L n : ℕ) (R : IndexedReadSample S L n),
    R.Valid → R.PlacementBridged →
    ∀ (D : Genome α) (oMin : ℕ), D.len = S.len →
    CommonOrientedCircuitCandidates R D oMin →
    (∀ w, readCount D L w = readCount S L w) ∧
    R.likelihood D = R.likelihood S ∧ R.binomialScore D = R.binomialScore S ∧
    IsRotation D S

/-- Full source-oriented positive result. Both graph candidacies and the
bridging sample are explicitly connected to their genomes. The equality
of scores and rotation follow inside Lean. -/
theorem placement_circuit_recovery : PlacementCircuitRecovery α := by
  intro S L n R hv hb D oMin hl hc
  obtain ⟨verts,hverts,hS,hD⟩ := hc
  have hsup : readSupport D L = readSupport S L :=
    SameLength62Maximizer.oriented_support_eq_of_genuine62 hS hD hl
  have heq := placement_same_support_spectrum R hv hb D hl hsup
  obtain ⟨he,hb'⟩ := likelihood_eq_of_spectrum R D hl heq
  refine ⟨heq,he,hb',?_⟩
  rcases S with ⟨G,hG,s⟩
  rcases D with ⟨K,hK,d⟩
  change K = G at hl
  subst K
  refine ⟨rfl,?_⟩
  apply (SameLength62TieUniqueness.rotEquiv_iff_isCyclicShift hG).mpr
  unfold IndexedReadSample.PlacementBridged at hb
  rw [placements_eq_realizedStarts R] at hb
  exact SameLength62Uniqueness.unique_62_maximizer_up_to_rotation
    hG hv.1 hv.2.1 s R.starts hb hS d hD

#print axioms placement_circulation_rigidity
#print axioms placement_circuit_recovery
end AssemblyP1.ResearchOrientedRigidity
