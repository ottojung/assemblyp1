import AssemblyP1.PhysicalGenomeFlow

/-! Exact equality of the connected full-overlap flow image and the circular
genome spectrum image, with likelihood transport at the level of that image. -/
namespace AssemblyP1.PhysicalFlowML
open ResearchQuestions SourceFaithfulIs DNAMolecules ResearchMolecules
open BidirectedEulerian BidirectedEulerian.SignedBiGraph BidirectedWeightedEuler
open PhysicalOrbitFullOverlap PhysicalOrbitGraph PhysicalUnitOverlap
open Section62PhysicalEdgeOrbit MoleculeLawTransport PhysicalGenomeFlow
open scoped Classical BigOperators

noncomputable def flowSpectrum {L : ℕ} {verts : List (DNARead L)} (f : OrbitID L verts → ℕ)
    (v : DNARead L) : ℕ := ∑ e,f e*physPos (v,false) e.val

noncomputable def flowLength {L : ℕ} {verts : List (DNARead L)} (f : OrbitID L verts → ℕ) : ℕ :=
  ∑ e,f e

def FlowCandidate {L : ℕ} (verts : List (DNARead L)) (f : OrbitID L verts → ℕ) : Prop :=
  0<flowLength f ∧
  (∀ v : DNARead L, flowSpectrum f v=∑ e,f e*physNeg (v,false) e.val) ∧
  (physicalGraph L verts).SupportConnected (positiveEdges f)

def GenomeCandidate {L : ℕ} (verts : List (DNARead L)) (D : DNAGenome) : Prop :=
  ∀ i : Fin D.len, representative (D.window L i) ∈ verts

theorem outside_zero {L : ℕ} (hL : 0<L) (verts : List (DNARead L))
    (f : OrbitID L verts → ℕ) (v : DNARead L) (hv : v ∉ verts) :
    flowSpectrum f v=0 := by
  unfold flowSpectrum
  apply Finset.sum_eq_zero
  intro e _
  have he := orbitRep_mem e
  obtain ⟨s,t,hs,ht,_,heq⟩ := (mem_taggedEdges_iff hL verts _).mp he
  have hs' : s.1 ≠ v := fun hh => hv (hh ▸ hs)
  have ht' : t.1 ≠ v := fun hh => hv (hh ▸ ht)
  rw [← orbitRep_correct e,physPos_mk,heq]
  simp [Section62PhysicalHalfIncidence.posHalf,Section62PhysicalHalfIncidence.cls,
    Section62Flow.bdEdge,hs',ht']

theorem flow_to_genome {L : ℕ} (hL : 0<L) (verts : List (DNARead L))
    (hv : ∀ w ∈ verts,representative w=w) (f : OrbitID L verts → ℕ)
    (hf : FlowCandidate verts f) :
    ∃ D : DNAGenome, GenomeCandidate verts D ∧ D.len=flowLength f ∧
      (encoding L).spectrum D=flowSpectrum f := by
  obtain ⟨D,hlen,hcount⟩ := enumerated_flow_realization hL verts hv f hf.1 hf.2.1 hf.2.2
  refine ⟨D,?_,hlen,funext hcount⟩
  intro i
  by_contra hi
  let v := representative (D.window L i)
  have hz : classCount D L v=0 := by
    rw [← spectrum_eq_classCount,hcount]
    exact outside_zero hL verts f v hi
  have hpos : 1 ≤ classCount D L v := by
    unfold classCount
    have hh := Finset.single_le_sum (f:=fun j : Fin D.len =>
      if representative (D.window L j)=v then (1:ℕ) else 0)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    simpa only [v,eq_self,true_iff,ite_true] using hh
  omega

theorem genome_to_flow {L : ℕ} (hL : 0<L) (verts : List (DNARead L))
    (hv : ∀ w ∈ verts,representative w=w) (D : DNAGenome)
    (hD : GenomeCandidate verts D) :
    ∃ f : OrbitID L verts → ℕ, FlowCandidate verts f ∧ D.len=flowLength f ∧
      (encoding L).spectrum D=flowSpectrum f := by
  obtain ⟨f,hlen,hbal,hconn,hcount⟩ := genome_flow hL verts hv D hD
  refine ⟨f,⟨?_,hbal,hconn⟩,hlen.symm,funext hcount⟩
  unfold flowLength
  rw [hlen]
  exact D.len_pos

/-- The feasible length-spectrum pairs coincide, not the underlying objects. -/
theorem image_iff {L : ℕ} (hL : 0<L) (verts : List (DNARead L))
    (hv : ∀ w ∈ verts,representative w=w) (G : ℕ) (c : DNARead L → ℕ) :
    (∃ D : DNAGenome, GenomeCandidate verts D ∧ D.len=G ∧ (encoding L).spectrum D=c) ↔
    (∃ f : OrbitID L verts → ℕ, FlowCandidate verts f ∧ flowLength f=G ∧ flowSpectrum f=c) := by
  constructor
  · rintro ⟨D,hD,hG,hc⟩
    obtain ⟨f,hf,hl,hs⟩ := genome_to_flow hL verts hv D hD
    exact ⟨f,hf,hl.symm.trans hG,hs.symm.trans hc⟩
  · rintro ⟨f,hf,hG,hc⟩
    obtain ⟨D,hD,hl,hs⟩ := flow_to_genome hL verts hv f hf
    exact ⟨D,hD,hl.trans hG,hs.trans hc⟩

noncomputable def flowLikelihood {S : DNAGenome} {L n : ℕ} {verts : List (DNARead L)}
    (R : IndexedReadSample S L n) (f : OrbitID L verts → ℕ) : ℚ :=
  ((n.factorial : ℚ) / ∏ v : DNARead L, (((encoding L).counts R v).factorial : ℚ)) *
    ((∏ v : DNARead L, (flowSpectrum f v : ℚ) ^ (encoding L).counts R v) /
      (flowLength f : ℚ)^n)

theorem likelihood_eq {S D : DNAGenome} {L n : ℕ} {verts : List (DNARead L)}
    (R : IndexedReadSample S L n) (f : OrbitID L verts → ℕ)
    (hl : D.len=flowLength f) (hs : (encoding L).spectrum D=flowSpectrum f) :
    moleculeLikelihood R D=flowLikelihood R f := by
  unfold moleculeLikelihood MoleculeEncoding.exactLikelihood flowLikelihood
  rw [hl,hs]

/-- ML maximizers correspond across connected physical flows and
single circular genomes at matched length-spectrum pairs. -/
theorem maximizer_iff {S D : DNAGenome} {L n : ℕ} (hL : 0<L)
    (verts : List (DNARead L)) (hv : ∀ w ∈ verts,representative w=w)
    (R : IndexedReadSample S L n) (f : OrbitID L verts → ℕ)
    (hl : D.len=flowLength f) (hs : (encoding L).spectrum D=flowSpectrum f) :
    (∀ A : DNAGenome, GenomeCandidate verts A → moleculeLikelihood R A ≤ moleculeLikelihood R D) ↔
    (∀ g : OrbitID L verts → ℕ, FlowCandidate verts g → flowLikelihood R g ≤ flowLikelihood R f) := by
  rw [likelihood_eq R f hl hs]
  constructor
  · intro h g hg
    obtain ⟨A,hA,ha,hc⟩ := flow_to_genome hL verts hv g hg
    rw [← likelihood_eq R g ha hc]
    exact h A hA
  · intro h A hA
    obtain ⟨g,hg,ha,hc⟩ := genome_to_flow hL verts hv A hA
    rw [likelihood_eq R g ha hc]
    exact h g hg

/-- Transport any score and constraint depending only on the length-spectrum
pair. This includes fixed length, per-vertex lower bounds, and the
product-binomial objective on its stated domain. It does not assert
uniqueness of the underlying flow or genome. -/
theorem constrained_maximizer_iff {L : ℕ} (hL : 0<L)
    (verts : List (DNARead L)) (hv : ∀ w ∈ verts,representative w=w)
    (allowed : ℕ → (DNARead L → ℕ) → Prop)
    (score : ℕ → (DNARead L → ℕ) → ℚ)
    (G : ℕ) (c : DNARead L → ℕ) :
    (∀ D : DNAGenome, GenomeCandidate verts D → allowed D.len ((encoding L).spectrum D) →
      score D.len ((encoding L).spectrum D) ≤ score G c) ↔
    (∀ f : OrbitID L verts → ℕ, FlowCandidate verts f → allowed (flowLength f) (flowSpectrum f) →
      score (flowLength f) (flowSpectrum f) ≤ score G c) := by
  constructor
  · intro h f hf ha
    obtain ⟨D,hD,hl,hs⟩ := flow_to_genome hL verts hv f hf
    have hh := h D hD (by rw [hl,hs]; exact ha)
    rwa [hl,hs] at hh
  · intro h D hD ha
    obtain ⟨f,hf,hl,hs⟩ := genome_to_flow hL verts hv D hD
    have hh := h f hf (by rw [← hl,← hs]; exact ha)
    rwa [← hl,← hs] at hh

#print axioms constrained_maximizer_iff
#print axioms image_iff
#print axioms maximizer_iff
end AssemblyP1.PhysicalFlowML
