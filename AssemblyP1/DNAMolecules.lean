import AssemblyP1.ResearchMolecules

/-!
# DNA molecule model

There is one public DNA alphabet and one reverse-complement quotient
convention. The observed graph uses one canonical representative per
observed molecule. The encoding and its faithfulness are established
once, for every read length, rather than assumed by each research theorem.
-/
namespace AssemblyP1.DNAMolecules

open SourceFaithfulIs ResearchQuestions ResearchMolecules
open scoped BigOperators

/-- DNA complementation with the public coding A, C, G, T. -/
def complement (a : DNA) : DNA := a.rev

/-- The reverse complement of an oriented read. -/
def reverseComplement {L : ℕ} (w : DNARead L) : DNARead L :=
  fun i => complement (w i.rev)

theorem reverseComplement_involutive (L : ℕ) :
    Function.Involutive (@reverseComplement L) := by
  intro w
  funext i
  simp [reverseComplement, complement]

/-- Canonical representative of a molecule: the lexicographically smaller
of its two strand spellings. Palindromes are allowed. -/
def representative {L : ℕ} (w : DNARead L) : DNARead L :=
  if List.ofFn w ≤ List.ofFn (reverseComplement w) then w else reverseComplement w

theorem representative_reverseComplement {L : ℕ} (w : DNARead L) :
    representative (reverseComplement w) = representative w := by
  unfold representative
  rw [reverseComplement_involutive L w]
  by_cases h₁ : List.ofFn (reverseComplement w) ≤ List.ofFn w
  · rw [ite_eq_left h₁]
    by_cases h₂ : List.ofFn w ≤ List.ofFn (reverseComplement w)
    · rw [ite_eq_left h₂]
      exact List.ofFn_injective (le_antisymm h₁ h₂)
    · rw [ite_eq_right h₂]
  · rw [ite_eq_right h₁, ite_eq_left (le_of_not_ge h₁)]

theorem representative_eq_iff {L : ℕ} (w v : DNARead L) :
    representative w = representative v ↔ w = v ∨ w = reverseComplement v := by
  constructor
  · unfold representative
    split_ifs with hw hv
    · exact Or.inl
    · exact Or.inr
    · intro h
      right
      have hr := congrArg reverseComplement h
      rw [reverseComplement_involutive L w] at hr
      exact hr
    · intro h
      left
      exact (reverseComplement_involutive L).injective h
  · rintro (rfl | rfl)
    · rfl
    · exact representative_reverseComplement v

/-- All public molecule operations use this canonical DNA encoding, with
molecule class labels represented by the canonical strand itself. -/
def encoding (L : ℕ) : MoleculeEncoding DNA (DNARead L) (DNARead L) L :=
  ⟨id, List.ofFn, complement, reverseComplement, representative, representative⟩

/-- The canonical encoding represents precisely reverse-complement pairs,
for every read length. No external encoding premise is needed. -/
theorem encoding_faithful (L : ℕ) : (encoding L).Faithful := by
  refine ⟨Fin.rev_rev, fun _ => rfl, fun _ => rfl, ?_, ?_, fun _ _ => Iff.rfl⟩
  · intro w
    change representative w = w ∨ representative w = reverseComplement w
    unfold representative
    split_ifs <;> simp
  · exact representative_eq_iff

/-- The observed molecule vertices, with duplicates removed. The order is
only a graph-enumeration detail, not part of the observations. -/
def observedVertices {S : DNAGenome} {L n : ℕ}
    (R : IndexedReadSample S L n) : List (DNARead L) :=
  (List.ofFn fun i => representative (R.reads i)).dedup

theorem observedVertices_correct {S : DNAGenome} {L n : ℕ}
    (R : IndexedReadSample S L n) : (encoding L).ObservedVertices R (observedVertices R) := by
  unfold MoleculeEncoding.ObservedVertices observedVertices
  constructor
  · exact List.nodup_dedup _
  · ext w
    simp [encoding, List.mem_ofFn]

/-- D is a genuine full-overlap circuit on R's observed molecule graph,
including the reduction and its own balanced walk flow. -/
def MoleculeCircuitCandidate {S : DNAGenome} {L n : ℕ}
    (R : IndexedReadSample S L n) (D : DNAGenome) : Prop :=
  (encoding L).CircuitCandidate (observedVertices R) D

/-- Exact multinomial likelihood of the observed reverse-complement classes. -/
def moleculeLikelihood {S : DNAGenome} {L n : ℕ}
    (R : IndexedReadSample S L n) (D : DNAGenome) : ℚ :=
  (encoding L).exactLikelihood R D

/-- The distinct fixed-reference-length product-binomial score. -/
def moleculeBinomialScore {S : DNAGenome} {L n : ℕ}
    (R : IndexedReadSample S L n) (D : DNAGenome) : ℚ :=
  (encoding L).binomialScore R D

/-- Every observed molecule's multiplicity is at most its genomic count. -/
def PerOccurrenceFeasible {S : DNAGenome} {L n : ℕ}
    (R : IndexedReadSample S L n) (D : DNAGenome) : Prop :=
  (encoding L).PerOccurrence R D

/-- The fixed-N binomial score is in its domain for the candidate. -/
def MoleculeBinomialDomain (S D : DNAGenome) (L : ℕ) : Prop :=
  ∀ w, (encoding L).spectrum D w ≤ S.len

#print axioms encoding_faithful
#print axioms observedVertices_correct
end AssemblyP1.DNAMolecules
