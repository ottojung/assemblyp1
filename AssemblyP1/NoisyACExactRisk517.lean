import AssemblyP1.NoisyRecovery

/-! Exact full same-length strict ML error for the circular truth AC at
L=2 and substitution rate 1/10, using finite integer likelihood masses. -/
namespace AssemblyP1.NoisyACExactRisk517

open SourceFaithfulIs ResearchQuestions NoisyReadModel FiniteReadRecovery
open Finset
open scoped BigOperators Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

abbrev W := DNARead 2

def truthWord : W := ![0,1]
def genome (f : W) : DNAGenome := ⟨2, by decide, f⟩
def truth := genome truthWord

def rot (f : W) : Prop := ∃ k : Fin 2, ∀ i : Fin 2,
  f ⟨(i.val+k.val)%2, by omega⟩ = truthWord i

instance (f : W) : Decidable (rot f) := by unfold rot; infer_instance

theorem rotation_iff (f : W) : IsRotation (genome f) truth ↔ rot f := by
  unfold IsRotation rot PopulationReduction.RotEquiv
  constructor
  · rintro ⟨h,k,hk⟩
    refine ⟨⟨k % 2, Nat.mod_lt _ (by decide)⟩,?_⟩
    intro i
    simpa [truth, genome, Nat.add_mod_mod] using hk i
  · rintro ⟨k,hk⟩
    exact ⟨rfl,k.val,hk⟩

def baseWeight (x y : DNA) : ℕ := if x=y then 27 else 1

def weight (f y : W) : ℕ :=
  ∑ t : Fin 2, ∏ i : Fin 2, baseWeight (f ⟨(t.val+i.val)%2,by omega⟩) (y i)

theorem law_weight (f y : W) :
    noisyLaw (1/10) (genome f) 2 y = (weight f y : ℝ)/1800 := by
  rw [noisyLaw_eq_start_average]
  unfold weight genome readChannel
  push_cast
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [Fin.prod_univ_two]
  have h (x y : DNA) : baseChannel (1/10) x y = (baseWeight x y : ℝ)/30 := by
    unfold baseChannel baseWeight
    split_ifs <;> norm_num
  simp only [h, Genome.window, Genome.cycl]
  ring

/-- The finite candidate enumeration also certifies identifiability. -/
theorem weight_identifiable :
    ∀ f : W, (∀ y : W, weight f y = weight truthWord y) → rot f := by decide

theorem identifiable : GenomeSpectrumFibre.spectrumFibreCard truth 2 = 1 := by
  apply (KnownLengthIdentifiability.fibre_one_iff_law truth 2).mpr
  rintro ⟨G,hG,f⟩ hlen hlaw
  change G = 2 at hlen
  subst G
  apply (rotation_iff f).mpr
  apply weight_identifiable f
  have hn : noisyLaw (1/10) (genome f) 2 = noisyLaw (1/10) truth 2 :=
    (noisyLaw_eq_iff (1/10) (by norm_num) truth (genome f) 2).mpr hlaw
  intro y
  have hy := congrFun hn y
  change noisyLaw (1/10) (genome f) 2 y = noisyLaw (1/10) (genome truthWord) 2 y at hy
  rw [law_weight,law_weight] at hy
  exact_mod_cast (div_left_inj' (by norm_num : (1800:ℝ) ≠ 0)).mp hy

def tupleWeight (f : W) (n : ℕ) (r : Fin n → W) : ℕ :=
  ∏ i, weight f (r i)

theorem tuple_law_weight (f : W) (n : ℕ) (r : Fin n → W) :
    tupleLikelihood (noisyLaw (1/10) (genome f) 2) n r =
      (tupleWeight f n r : ℝ)/1800^n := by
  unfold tupleLikelihood tupleWeight
  simp_rw [law_weight, Finset.prod_div_distrib]
  push_cast
  simp

def wrong (n : ℕ) (r : Fin n → W) : Prop :=
  ∃ f : W, ¬ rot f ∧ tupleWeight truthWord n r ≤ tupleWeight f n r

instance (n : ℕ) (r : Fin n → W) : Decidable (wrong n r) := by
  unfold wrong
  infer_instance

theorem failure_iff (n : ℕ) (r : Fin n → W) :
    (∃ D : DNAGenome, D.len = truth.len ∧ ¬ IsRotation D truth ∧
      noisyMultinomialLikelihood (1/10) truth 2 n r ≤
        noisyMultinomialLikelihood (1/10) D 2 n r) ↔ wrong n r := by
  have he (f : W) :
      noisyMultinomialLikelihood (1/10) truth 2 n r ≤
        noisyMultinomialLikelihood (1/10) (genome f) 2 n r ↔
      tupleWeight truthWord n r ≤ tupleWeight f n r := by
    rw [noisy_exact_le_iff_tuple_le]
    change tupleLikelihood (noisyLaw (1/10) (genome truthWord) 2) n r ≤
      tupleLikelihood (noisyLaw (1/10) (genome f) 2) n r ↔ _
    rw [tuple_law_weight,tuple_law_weight,div_le_div_iff_of_pos_right (by positivity)]
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨⟨G,hG,f⟩,hlen,hrot,hscore⟩
    change G = 2 at hlen
    subst G
    exact ⟨f,fun h => hrot ((rotation_iff f).mpr h),(he f).mp hscore⟩
  · rintro ⟨f,hrot,hscore⟩
    exact ⟨genome f,rfl,fun h => hrot ((rotation_iff f).mp h),(he f).mpr hscore⟩

def riskNumerator (n : ℕ) : ℕ :=
  ∑ r : Fin n → W, if wrong n r then tupleWeight truthWord n r else 0

theorem failure_eq_numerator (n : ℕ) :
    (NoisyPopulation.generated (ε := (1/10:ℝ)) (S := truth) (L := 2)).failureProbability n =
      (riskNumerator n : ℝ)/1800^n := by
  unfold NoisyPopulation.failureProbability NoisyPopulation.probability eventProb riskNumerator
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  simp only [failure_iff n r]
  change (if wrong n r then tupleLikelihood (noisyLaw (1/10) (genome truthWord) 2) n r else 0) = _
  rw [tuple_law_weight]
  split_ifs <;> simp

theorem numerator_one : riskNumerator 1 = 340 := by decide
theorem numerator_two : riskNumerator 2 = 1108400 := by decide

theorem error_one :
    (NoisyPopulation.generated (ε := (1/10:ℝ)) (S := truth) (L := 2)).failureProbability 1 = 17/90 := by
  rw [failure_eq_numerator,numerator_one]
  norm_num

theorem error_two :
    (NoisyPopulation.generated (ε := (1/10:ℝ)) (S := truth) (L := 2)).failureProbability 2 = 2771/8100 := by
  rw [failure_eq_numerator,numerator_two]
  norm_num

theorem nonmonotone :
    (NoisyPopulation.generated (ε := (1/10:ℝ)) (S := truth) (L := 2)).failureProbability 1 <
    (NoisyPopulation.generated (ε := (1/10:ℝ)) (S := truth) (L := 2)).failureProbability 2 := by
  rw [error_one,error_two]
  norm_num

#print axioms identifiable
#print axioms error_one
#print axioms error_two
#print axioms nonmonotone
end AssemblyP1.NoisyACExactRisk517
