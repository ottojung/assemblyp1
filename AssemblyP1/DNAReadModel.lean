import AssemblyP1.ResearchRecovery
import AssemblyP1.GeometricMAPConsistency

/-!
# Public DNA read-model vocabulary

The principal theorems use the same circular genome type, read likelihood,
iid sampling measure and rotation classes. In particular the probability
space is not supplied as a free parameter of the headline statements.
-/
namespace AssemblyP1.DNAReadModel
open SourceFaithfulIs ResearchQuestions ResearchPopulation ResearchRecovery
open ExactReadLikelihood FiniteReadRecovery FiniteReadRecoveryGenome
open MeasureTheory IidStreamMeasure Filter
open LengthPriorMAP GeometricMAPConsistency
open scoped BigOperators Classical Topology

/-- An ordered sample of n length-L DNA reads. -/
abbrev DNAReadTuple (L n : ℕ) := Fin n → DNARead L

/-- An infinite iid stream of length-L DNA reads. -/
abbrev DNAReadStream (L : ℕ) := ℕ → DNARead L

/-- The exact unordered-multiset likelihood of an ordered observation.
The sample length and read length are inferred from the observation. -/
def readLikelihood {L n : ℕ} (D : DNAGenome) (r : DNAReadTuple L n) : ℚ :=
  exactMultinomialLikelihood D L n r

/-- The iid stream law for uniform genomic starts. The DNA word space
has its usual discrete measurable structure. -/
noncomputable def readStream (S : DNAGenome) (L : ℕ) : Measure (DNAReadStream L) :=
  streamMeasure (readLaw S L) (circularReadPMF_isPmf S L)

/-- The combinatorial length bound B for primitive P2 DNA genomes:
twice the number of oriented words of length L-1. -/
def primitiveP2LengthBound (L : ℕ) : ℕ :=
  PrimitiveP2FiniteClass.maxLen (α := DNA) L

theorem primitiveP2LengthBound_formula (L : ℕ) :
    primitiveP2LengthBound L = 2 * 4^(L-1) := by
  simp [primitiveP2LengthBound, PrimitiveP2FiniteClass.maxLen, DNA]

/-- The finite set of distinct read laws of all nonrotational primitive P2
alternatives, regardless of genome length. -/
noncomputable def primitiveP2CompetingLaws (S : DNAGenome) (L : ℕ) :
    Finset (DNARead L → ℝ) :=
  readLawFamily (primitiveP2Alternatives S L) L

theorem mem_primitiveP2CompetingLaws (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (p : DNARead L → ℝ) :
    p ∈ primitiveP2CompetingLaws S L ↔
      ∃ D : DNAGenome, PrimitiveP2 D L ∧ ¬ IsRotation D S ∧ readLaw D L = p := by
  unfold primitiveP2CompetingLaws readLawFamily
  constructor
  · intro hp
    obtain ⟨D,hD,he⟩ := Finset.mem_image.mp hp
    obtain ⟨hprim,hrot⟩ := (mem_primitiveP2Alternatives S D L hL).mp hD
    exact ⟨D,hprim,hrot,he⟩
  · rintro ⟨D,hD,hr,he⟩
    exact Finset.mem_image.mpr ⟨D,(mem_primitiveP2Alternatives S D L hL).mpr ⟨hD,hr⟩,he⟩

/-- DNA genomes modulo rotation, allowing all positive lengths. -/
abbrev GenomeClass := OrbitSpace DNA

/-- Take the rotation class of the given actual circular DNA genome. -/
def rotationClass (S : DNAGenome) : GenomeClass :=
  match S with
  | ⟨0,h,_⟩ => (Nat.not_lt_zero _ h).elim
  | ⟨k+1,_,s⟩ => orbitOf k (fun z => s ⟨z.val,ZMod.val_lt z⟩)

theorem finSpelling_of_genome {k : ℕ} (s : Fin (k+1) → DNA) :
    finSpelling (fun z : ZMod (k+1) => s ⟨z.val,ZMod.val_lt z⟩) = s := by
  funext i
  unfold finSpelling
  congr 1
  apply Fin.ext
  change ((i.val : ZMod (k+1)).val) = i.val
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]

/-- Passing to rotation classes preserves the actual read law. -/
theorem rotationClass_readLaw (S : DNAGenome) (L : ℕ) :
    orbitLaw L (rotationClass S) = readLaw S L := by
  rcases S with ⟨G,hG,s⟩
  cases G with
  | zero => exact (Nat.not_lt_zero _ hG).elim
  | succ k =>
    unfold rotationClass
    rw [orbitLaw_mk,finSpelling_of_genome]
    rfl

/-- The unnormalized posterior score, with geometric length weight β^|D|. -/
noncomputable def geometricScore {L n : ℕ} (β : ℝ) (r : DNAReadTuple L n)
    (D : GenomeClass) : ℝ :=
  orbitScore β L n r D

/-- Posterior probability on rotation classes under the normalized
geometric length prior. The predictive mass must be positive. -/
noncomputable def geometricPosterior {L n : ℕ} (β : ℝ) (r : DNAReadTuple L n)
    (D : GenomeClass) : ℝ :=
  orbitPosterior β L n r D

/-- Length-prior normalizability threshold for the public DNA alphabet. -/
noncomputable def geometricPriorLimit : ℝ := 1 / Fintype.card DNA

theorem geometricPriorLimit_value : geometricPriorLimit = 1/4 := by
  norm_num [geometricPriorLimit,DNA]

/-- The almost-sure posterior theorem for the actual public genome type,
not a separately supplied spelling of its rotation class. -/
theorem genome_geometric_MAP (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L)
    (β : ℝ) (hβ : 0 < β) (hβmax : β < geometricPriorLimit) :
    ∀ᵐ x ∂readStream S L,
      (∀ n, 0 < ∑' D : GenomeClass, geometricScore β (readPrefix n x) D) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ D : GenomeClass, D ≠ rotationClass S →
        geometricPosterior β (readPrefix n x) D <
          geometricPosterior β (readPrefix n x) (rotationClass S) := by
  have hq : 2 ≤ Fintype.card DNA := by simp [DNA]
  have hgeom : (Fintype.card DNA:ℝ)*β < 1 := by
    rw [geometricPriorLimit_value] at hβmax
    norm_num [DNA]
    linarith
  rcases S with ⟨G,hG,s⟩
  cases G with
  | zero => exact (Nat.not_lt_zero _ hG).elim
  | succ k =>
    let z : ZMod (k+1) → DNA := fun j => s ⟨j.val,ZMod.val_lt j⟩
    have hfin : finSpelling z = s := finSpelling_of_genome s
    have hprim : PopulationReduction.IsPrimitive (finSpelling z) := hfin ▸ hS.1
    have hp2 : AssemblyP1.P2 (by omega : 0 < k+1) L (finSpelling z) := by
      rw [hfin]
      exact hS.2
    have h := fixed_truth_eventual_posterior_MAP β hβ hq hgeom L k hL z hprim hp2
    have hc : rotationClass (⟨k+1,hG,s⟩ : DNAGenome) = orbitOf k z := rfl
    rw [← hc] at h
    have hstream {p q : DNARead L → ℝ} (hp : IsPmf p) (hq' : IsPmf q)
        (he : p=q) : streamMeasure p hp = streamMeasure q hq' := by
      subst q
      rfl
    have hμ : streamMeasure (orbitLaw L (rotationClass (⟨k+1,hG,s⟩ : DNAGenome)))
        (orbitLaw_isPmf L _) = readStream (⟨k+1,hG,s⟩ : DNAGenome) L := by
      unfold readStream
      exact hstream _ _ (rotationClass_readLaw _ L)
    rw [hμ] at h
    exact h

#print axioms mem_primitiveP2CompetingLaws
#print axioms rotationClass_readLaw
#print axioms genome_geometric_MAP
end AssemblyP1.DNAReadModel
