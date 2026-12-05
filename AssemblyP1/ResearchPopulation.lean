import AssemblyP1.ResearchQuestions
import AssemblyP1.OneSidedP2LengthWindow
import AssemblyP1.PopulationMaximizerUnrestricted
import AssemblyP1.ScalarPrimitiveSpellings

/-!
# Population identifiability: research propositions and answers

The statements use the actual uniform-start read law of a circular genome.
The extended-real likelihood handles support mismatch, so no positivity
condition is hidden in the score. P2 and primitivity remain explicit.
-/
namespace AssemblyP1.ResearchPopulation
open SourceFaithfulIs ResearchQuestions
open FiniteReadRecoveryGenome FiniteReadRecoveryP2Bridge
open PopulationGibbs PopulationUniqueness OrientedRigidity
open scoped BigOperators

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A genuine genome with its own uniform-start read distribution. -/
noncomputable def readLaw (S : Genome α) (L : ℕ) := circularReadPMF S L

/-- Expected log likelihood of D under reads from S, including -infinity
for missing positive-probability truth read types. -/
noncomputable def populationLikelihood (S D : Genome α) (L : ℕ) : WithBot ℝ :=
  PopLogLik (readLaw S L) (readLaw D L)

/-- The actual structural class, not an abstract identifiability oracle. -/
def PrimitiveP2 (S : Genome α) (L : ℕ) : Prop :=
  PopulationReduction.IsPrimitive S.sym ∧ P2 S.len_pos L S.sym

/-- The question of unique population maximality in the primitive-P2 class.
The definition is independent of the proof and applies to all lengths. -/
def PrimitiveP2PopulationUniqueness
    (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Genome α) (L : ℕ), 2 ≤ L → PrimitiveP2 S L →
    ∀ D : Genome α, PrimitiveP2 D L →
      populationLikelihood S D L ≤ populationLikelihood S S L ∧
      (populationLikelihood S D L = populationLikelihood S S L → IsRotation D S)

/-- The question of identifying a primitive-P2 truth using only a length
bound on competitors (no P2 or primitivity assumption on D). -/
def OneSidedLengthIdentifiability (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Genome α) (L : ℕ), 2 ≤ L → PrimitiveP2 S L →
    ∀ D : Genome α, D.len < 2*S.len →
      readLaw S L = readLaw D L → IsRotation D S

omit [Fintype α] [DecidableEq α] in
theorem rotation_iff_transport (S D : Genome α) :
    IsRotation D S ↔ ∃ h : S.len = D.len,
      PopulationReduction.RotEquiv S.len_pos (h ▸ D.sym) S.sym := by
  rcases S with ⟨G,hG,s⟩
  rcases D with ⟨H,hH,d⟩
  constructor
  · rintro ⟨h,hr⟩
    change H=G at h
    subst H
    exact ⟨rfl,hr⟩
  · rintro ⟨h,hr⟩
    change G=H at h
    subst H
    exact ⟨rfl,hr⟩

/-- The population truth is always a maximizer, even at unknown length. -/
theorem truth_maximizes_population_likelihood (S D : Genome α) (L : ℕ) :
    populationLikelihood S D L ≤ populationLikelihood S S L := by
  unfold populationLikelihood readLaw
  simp only [circularReadPMF_eq_popSpectrum]
  exact population_maximizer_unrestricted L S.len D.len S.len_pos D.len_pos S.sym D.sym

/-- Identical population score at the optimum means identical read laws. -/
theorem population_tie_iff_same_read_law (S D : Genome α) (L : ℕ) :
    populationLikelihood S D L = populationLikelihood S S L ↔
      readLaw D L = readLaw S L := by
  unfold populationLikelihood readLaw
  simp only [circularReadPMF_eq_popSpectrum]
  exact population_tie_iff_distribution_eq_unrestricted L S.len D.len
    S.len_pos D.len_pos S.sym D.sym

/-- Positive answer to the primitive-P2 population conjecture, with no
unproved graph uniqueness hypothesis. -/
theorem primitive_p2_population_uniqueness (α : Type) [Fintype α] [DecidableEq α] :
    PrimitiveP2PopulationUniqueness α := by
  intro S L hL hS D hD
  refine ⟨truth_maximizes_population_likelihood S D L,?_⟩
  intro h
  apply (rotation_iff_transport S D).2
  unfold populationLikelihood readLaw at h
  simp only [circularReadPMF_eq_popSpectrum] at h
  exact (Issue94Complete.population_unique_ML L S.len_pos hL S.sym hS.1 hS.2).2
    D.len D.len_pos D.sym hD h

/-- Positive answer to the one-sided length-window question. -/
theorem one_sided_length_identifiability (α : Type) [Fintype α] [DecidableEq α] :
    OneSidedLengthIdentifiability α := by
  intro S L hL hS D hlen h
  exact (rotation_iff_transport S D).2
    (OneSidedP2LengthWindow.equal_read_laws_below_double S D L hL hS.1 hS.2 hlen h)

omit [Fintype α] in
/-- The length bound cannot be extended to twice the truth length: an
equal-law longer genome exists for every true genome. -/
theorem doubled_length_nonidentifiability (S : Genome α) (L : ℕ) :
    ∃ D : Genome α, D.len = 2*S.len ∧ readLaw S L = readLaw D L ∧ ¬ IsRotation D S := by
  obtain ⟨D,hD,heq⟩ := OneSidedP2LengthWindow.exists_double_twin S L
  refine ⟨D,hD,heq,?_⟩
  rintro ⟨h,_⟩
  have := S.len_pos
  omega

/-- The genuine complete-spectrum uniqueness theorem, expressed in terms
of genome multiplicities rather than an auxiliary graph trail. -/
theorem primitive_p2_complete_spectrum_uniqueness
    (S D : Genome α) (L : ℕ) (hL : 2 ≤ L) (hS : PrimitiveP2 S L)
    (hlen : D.len = S.len)
    (hcount : ∀ w, ExactReadLikelihood.readCount S L w =
      ExactReadLikelihood.readCount D L w) :
    IsRotation D S := by
  rcases S with ⟨G,hG,s⟩
  rcases D with ⟨H,hH,d⟩
  change H=G at hlen
  subst H
  refine ⟨rfl, OneSidedP2LengthWindow.complete_spectrum_unique hG hL s d hS.1 hS.2 ?_⟩
  exact funext hcount

#print axioms primitive_p2_population_uniqueness
#print axioms one_sided_length_identifiability
#print axioms doubled_length_nonidentifiability
#print axioms primitive_p2_complete_spectrum_uniqueness

/-- Every primitive P2 genome has gcd-one spectrum, also when L exceeds
the genome length. No external complete-spectrum uniqueness premise. -/
theorem primitive_p2_spectrum_gcd_one (S : Genome α) (L : ℕ) (hL : 2 ≤ L)
    (hS : PrimitiveP2 S L) :
    PopulationReduction.IsGcdOne (ExactReadLikelihood.readCount S L) :=
  OneSidedP2LengthWindow.truth_gcd_one S.len_pos hL S.sym hS.1 hS.2

/-- Equal read laws of primitive P2 genomes imply equal ordinary spectra
and lengths, without any supplied length bound. -/
theorem primitive_p2_equal_laws_equal_spectra (S D : Genome α) (L : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (hD : PrimitiveP2 D L)
    (h : readLaw S L = readLaw D L) :
    S.len = D.len ∧ ExactReadLikelihood.readCount S L = ExactReadLikelihood.readCount D L := by
  have hn : PopulationReduction.NormalizedEqual (ExactReadLikelihood.readCount S L)
      (ExactReadLikelihood.readCount D L) S.len D.len := by
    intro w
    have hw := congrFun h w
    unfold readLaw at hw
    rw [circularReadPMF_eq_popSpectrum,circularReadPMF_eq_popSpectrum] at hw
    change ((ExactReadLikelihood.readCount S L w:ℕ):ℝ)/S.len =
      ((ExactReadLikelihood.readCount D L w:ℕ):ℝ)/D.len at hw
    have hmul := (div_eq_div_iff (by exact_mod_cast S.len_pos.ne')
      (by exact_mod_cast D.len_pos.ne')).mp hw
    exact_mod_cast hmul
  have total (X : Genome α) : ∑ w : Fin L → α, ExactReadLikelihood.readCount X L w = X.len := by
    have hm := (circularReadPMF_isPmf X L).2
    simp_rw [circularReadPMF_eq_count] at hm
    change (∑ w : Fin L → α, ((ExactReadLikelihood.readCount X L w : ℕ):ℝ) / X.len) = 1 at hm
    rw [← Finset.sum_div] at hm
    have ht := (div_eq_iff (show (X.len:ℝ) ≠ 0 by exact_mod_cast X.len_pos.ne')).mp hm
    rw [one_mul] at ht
    exact_mod_cast ht
  have hs := total S
  have hd := total D
  exact PopulationReduction.normalized_to_ordinary S.len_pos D.len_pos hs hd hn
    (primitive_p2_spectrum_gcd_one S L hL hS) (primitive_p2_spectrum_gcd_one D L hL hD)

#print axioms primitive_p2_spectrum_gcd_one
#print axioms primitive_p2_equal_laws_equal_spectra
end AssemblyP1.ResearchPopulation
