import AssemblyP1.ResearchPopulation
import AssemblyP1.NonmonotonicityWitness281
import AssemblyP1.ConceptualTypeBound
import AssemblyP1.ConceptualBranching
import AssemblyP1.ConceptualIidLaw
import AssemblyP1.ConditionalBridgingError
import AssemblyP1.CountableMAPConsistency

/-!
# Statistical research results on actual genome read laws

Events are defined on observed read tuples drawn independently from the
truth's uniform-start law, not on arbitrary candidate spectra. Exact
multinomial and ordered likelihood comparisons are proved equivalent.
-/
namespace AssemblyP1.ResearchStatistics
open SourceFaithfulIs ResearchQuestions ResearchPopulation
open ExactReadLikelihood FiniteReadRecovery FiniteReadRecoveryGenome
open MeasureTheory Filter IidStreamMeasure
open scoped Classical BigOperators Topology

variable {α : Type} [Fintype α] [DecidableEq α]

abbrev ReadTuple (α : Type) (L n : ℕ) := Fin n → Fin L → α

/-- The probability of an event on n iid uniform-start reads from S. -/
noncomputable def probability (S : Genome α) (L n : ℕ)
    (E : ReadTuple α L n → Prop) : ℝ :=
  eventProb (readLaw S L) n E

/-- Historical matched-string bridging is determined by the observed types. -/
def BridgingEvent (S : Genome α) (L n : ℕ) (r : ReadTuple α L n) : Prop :=
  HistoricalSharedEndpoint.Feasible S L (Finset.univ.image r)

/-- Exact maximum likelihood among all circular genomes; ties allowed. -/
def UnrestrictedML (S : Genome α) (L n : ℕ) (r : ReadTuple α L n) : Prop :=
  ∀ D : Genome α, exactMultinomialLikelihood D L n r ≤ exactMultinomialLikelihood S L n r

/-- Wrong candidate ties or beats the truth, at the known length. -/
def KnownLengthError (S : Genome α) (L n : ℕ) (r : ReadTuple α L n) : Prop :=
  ∃ D : Genome α, D.len = S.len ∧ ¬ IsRotation D S ∧
    exactMultinomialLikelihood S L n r ≤ exactMultinomialLikelihood D L n r

/-- The sample yields both a bridging certificate and a wrong likelihood ranking. -/
def BridgedKnownLengthError (S : Genome α) (L n : ℕ) (r : ReadTuple α L n) : Prop :=
  BridgingEvent S L n r ∧ KnownLengthError S L n r

/-- The sample bridges, but the truth is strictly defeated by some genome;
this is meaningful even if the likelihood supremum is not attained. -/
def BridgedUnrestrictedFailure (S : Genome α) (L n : ℕ) (r : ReadTuple α L n) : Prop :=
  BridgingEvent S L n r ∧ ¬ UnrestrictedML S L n r

/-- Nonbranching spectrum support means each (L-1)-node has at most one
outgoing L-word type. -/
def Nonbranching (S : Genome α) (L : ℕ) : Prop :=
  ScalarPrimitive.NonBranching
    (OrientedRigidity.genomeNodes (L := L) S.len_pos S.sym)
    (OrientedRigidity.support (L := L) S.len_pos S.sym)
    OrientedRigidity.winPrefix OrientedRigidity.winSuffix

/-- The number of independent balanced-flow directions at the truth. -/
def BranchingExcess (S : Genome α) (L : ℕ) : ℕ :=
  UnrestrictedBranchingRate.excess S L

theorem multinomial_factor_positive (L n : ℕ) (r : ReadTuple α L n) :
    0 < multinomialFactor L n r := by
  unfold multinomialFactor
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (Finset.prod_pos (fun w _ => Nat.cast_pos.mpr (Nat.factorial_pos (observedCount r w))))

theorem exact_le_iff_iid_le (S D : Genome α) (L n : ℕ) (r : ReadTuple α L n) :
    exactMultinomialLikelihood S L n r ≤ exactMultinomialLikelihood D L n r ↔
      iidLikelihood S L n r ≤ iidLikelihood D L n r := by
  unfold exactMultinomialLikelihood
  exact mul_le_mul_iff_right₀ (multinomial_factor_positive L n r)

omit [Fintype α] in
theorem iid_cast_eq_tuple (S : Genome α) (L n : ℕ) (r : ReadTuple α L n) :
    (iidLikelihood S L n r : ℝ) = tupleLikelihood (readLaw S L) n r := by
  unfold iidLikelihood tupleLikelihood readLaw
  push_cast
  simp_rw [readMass_eq_circularReadPMF]

theorem exact_le_iff_tuple_le (S D : Genome α) (L n : ℕ) (r : ReadTuple α L n) :
    exactMultinomialLikelihood S L n r ≤ exactMultinomialLikelihood D L n r ↔
      tupleLikelihood (readLaw S L) n r ≤ tupleLikelihood (readLaw D L) n r := by
  rw [exact_le_iff_iid_le, ← iid_cast_eq_tuple, ← iid_cast_eq_tuple]
  exact_mod_cast (Iff.rfl : iidLikelihood S L n r ≤ iidLikelihood D L n r ↔ _)

theorem probability_congr (S : Genome α) (L n : ℕ)
    (E F : ReadTuple α L n → Prop) (h : ∀ r, E r ↔ F r) :
    probability S L n E = probability S L n F := by
  have heq : E = F := funext fun r => propext (h r)
  rw [heq]

/-- The event probability is independent of how its predicate is decided. -/
theorem probability_eq_eventProb (S : Genome α) (L n : ℕ)
    (E : ReadTuple α L n → Prop) [DecidablePred E] :
    probability S L n E = eventProb (circularReadPMF S L) n E := by
  unfold probability eventProb readLaw
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : E r <;> simp [h]

theorem probability_le_one (S : Genome α) (L n : ℕ)
    (E : ReadTuple α L n → Prop) :
    probability S L n E ≤ 1 := by
  unfold probability
  rw [← eventProb_univ _ n (circularReadPMF_isPmf S L)]
  unfold eventProb
  apply Finset.sum_le_sum
  intro r _
  by_cases h : E r
  · simp [h,readLaw]
  · simp [h,tupleLikelihood_nonneg _ _ _ (circularReadPMF_isPmf S L).1]

theorem known_length_error_iff (S : Genome α) (L n : ℕ) (r : ReadTuple α L n) :
    BridgedKnownLengthError S L n r ↔
      ConceptualTypeBound.wrongOnHistorical S.len_pos S.sym L n r := by
  rcases S with ⟨G,hG,s⟩
  constructor
  · rintro ⟨hb,D,hlen,hne,hscore⟩
    rcases D with ⟨K,hK,d⟩
    change K=G at hlen
    subst K
    refine ⟨hb,d,fun hr => hne ⟨rfl,hr⟩,?_⟩
    exact (exact_le_iff_tuple_le _ _ L n r).1 hscore
  · rintro ⟨hb,d,hne,hscore⟩
    refine ⟨hb,⟨G,hG,d⟩,rfl,?_,?_⟩
    · rintro ⟨h,hr⟩
      exact hne hr
    · exact (exact_le_iff_tuple_le _ _ L n r).2 hscore

/-- Full known-length error theorem: joint event, including incorrect ties,
with the explicit exponential simplification in the paper. -/
theorem known_length_bridging_error_bound (S : Genome α) (L n : ℕ)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hn : 0 < n) :
    probability S L n (BridgedKnownLengthError S L n) ≤
      min 1 ((n+1:ℝ)^(readSupport S L).card * (1-1/(S.len:ℝ))^n) ∧
    probability S L n (BridgedKnownLengthError S L n) ≤
      (n+1:ℝ)^(readSupport S L).card * Real.exp (-(n:ℝ)/(S.len:ℝ)) := by
  have heq := probability_congr S L n _ _ (known_length_error_iff S L n)
  have h := ConceptualTypeBound.historical_fixed_length_type_bound
    S.len_pos hL hLG hn S.sym
  have hp : probability S L n (BridgedKnownLengthError S L n) ≤
      (n+1:ℝ)^(readSupport S L).card * (1-1/(S.len:ℝ))^n := by
    rw [heq]
    exact h
  refine ⟨le_min (probability_le_one S L n _) hp, hp.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hG : (0:ℝ)<S.len := by exact_mod_cast S.len_pos
  have hG1 : (1:ℝ)≤S.len := by exact_mod_cast S.len_pos
  have hbase : 0≤1-1/(S.len:ℝ) := by
    linarith [(div_le_iff₀ hG).mpr (by simpa using hG1 : (1:ℝ)≤1*S.len)]
  have hpow := pow_le_pow_left₀ hbase
    (show 1-1/(S.len:ℝ) ≤ Real.exp (-1/(S.len:ℝ)) by
      calc
        1-1/(S.len:ℝ) = -1/(S.len:ℝ)+1 := by ring
        _ ≤ Real.exp (-1/(S.len:ℝ)) := Real.add_one_le_exp _) n
  rw [← Real.exp_nat_mul] at hpow
  convert hpow using 2; ring

/-- Conditional version of the known-length theorem; the bridging
probability must be positive. This is not a conditional-likelihood score. -/
theorem conditional_known_length_bridging_error_bound (S : Genome α) (L n : ℕ)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hn : 0 < n)
    (hb : 0 < probability S L n (BridgingEvent S L n)) :
    ConditionalBridgingError.conditionalEventProb (readLaw S L) n
      (KnownLengthError S L n) (BridgingEvent S L n) ≤
      min 1 ((n+1:ℝ)^(readSupport S L).card * (1-1/(S.len:ℝ))^n) /
      probability S L n (BridgingEvent S L n) := by
  unfold ConditionalBridgingError.conditionalEventProb
  apply div_le_div_of_nonneg_right _ hb.le
  unfold readLaw
  rw [← probability_eq_eventProb]
  rw [probability_congr S L n _ (BridgedKnownLengthError S L n)
    (fun r => and_comm)]
  exact (known_length_bridging_error_bound S L n hL hLG hn).1

theorem unrestricted_ml_iff_iid (S : Genome α) (L n : ℕ) (r : ReadTuple α L n) :
    UnrestrictedML S L n r ↔ ∀ D : Genome α, iidLikelihood D L n r ≤ iidLikelihood S L n r :=
  ⟨fun h D => (exact_le_iff_iid_le D S L n r).1 (h D),
   fun h D => (exact_le_iff_iid_le D S L n r).2 (h D)⟩

/-- Exact unrestricted finite-read maximality tends to one iff the support
is nonbranching, and tends to zero otherwise. This concerns maximality,
not unique recovery across arbitrary lengths. -/
theorem unrestricted_ml_dichotomy (S : Genome α) (L : ℕ) (hL : 2≤L) :
    Tendsto (fun n => probability S L n (UnrestrictedML S L n)) atTop
      (𝓝 (if Nonbranching S L then (1:ℝ) else 0)) := by
  have h : (fun n => probability S L n (UnrestrictedML S L n)) =
      (fun n => eventProb (readLaw S L) n
        (fun r => ∀ D : Genome α, iidLikelihood D L n r ≤ iidLikelihood S L n r)) := by
    funext n
    exact probability_congr S L n _ _ (unrestricted_ml_iff_iid S L n)
  rw [h]
  exact UnrestrictedBranchingLimit.unrestricted_ML_dichotomy S L hL

theorem bridged_failure_iff (S : Genome α) (L n : ℕ) (r : ReadTuple α L n) :
    BridgedUnrestrictedFailure S L n r ↔
      HistoricalSharedEndpoint.Feasible S L (Finset.univ.image r) ∧
        ∃ D : Genome α, iidLikelihood S L n r < iidLikelihood D L n r := by
  unfold BridgedUnrestrictedFailure BridgingEvent
  rw [unrestricted_ml_iff_iid]
  push Not
  rfl

/-- With historically bridgeable full support and branching, bridging and
strict unrestricted ML failure occur jointly with probability tending to one. -/
theorem bridging_and_unrestricted_failure (S : Genome α) (L : ℕ) (hL : 2≤L)
    (hbridge : HistoricalSharedEndpoint.Feasible S L (readSupport S L))
    (hbranch : ¬ Nonbranching S L) :
    Tendsto (fun n => probability S L n (BridgedUnrestrictedFailure S L n)) atTop (𝓝 1) := by
  have hc := UnrestrictedBranchingLimit.support_card_relation S L
  have hlt := lt_of_le_of_ne hc.1 (fun h => hbranch (hc.2.mpr h))
  have heq : (fun n => probability S L n (BridgedUnrestrictedFailure S L n)) =
      (fun n => eventProb (readLaw S L) n
        (fun r => HistoricalSharedEndpoint.Feasible S L (Finset.univ.image r) ∧
          ∃ D : Genome α, iidLikelihood S L n r < iidLikelihood D L n r)) := by
    funext n
    rw [probability_congr S L n _ _ (bridged_failure_iff S L n)]
    unfold readLaw
    exact probability_eq_eventProb S L n _
  rw [heq]
  exact ConceptualBranching.bridging_and_failure_tendsto_one S L hL hbridge hlt

/-- Joint-event bound with the actual exponent, not only the limit. -/
theorem bridging_and_unrestricted_failure_rate (S : Genome α) (L : ℕ) (hL : 2≤L)
    (hbridge : HistoricalSharedEndpoint.Feasible S L (readSupport S L))
    (hbranch : ¬ Nonbranching S L) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 0<n →
      1-(S.len:ℝ)*(1-1/(S.len:ℝ))^n-C*(n:ℝ)^(-(BranchingExcess S L:ℝ)/2) ≤
      probability S L n (BridgedUnrestrictedFailure S L n) := by
  have hc := UnrestrictedBranchingLimit.support_card_relation S L
  have hlt := lt_of_le_of_ne hc.1 (fun h => hbranch (hc.2.mpr h))
  have hex : 0 < UnrestrictedBranchingRate.excess S L := Nat.sub_pos_of_lt hlt
  obtain ⟨C,hC,hbound⟩ := UnrestrictedBranchingRate.unrestricted_branching_rate_bound S L hL hex
  refine ⟨C,hC,fun n hn => ?_⟩
  rw [probability_congr S L n _ _ (bridged_failure_iff S L n)]
  have hf := ConceptualBranching.bridging_and_failure_bound S L n hbridge
  rw [probability_eq_eventProb]
  exact (sub_le_sub_left (hbound n hn) _).trans hf

#print axioms known_length_bridging_error_bound
#print axioms conditional_known_length_bridging_error_bound
#print axioms unrestricted_ml_dichotomy
#print axioms bridging_and_unrestricted_failure
#print axioms bridging_and_unrestricted_failure_rate

/-- The actual exact-ML event has the branching-support decay rate. -/
theorem unrestricted_branching_ml_rate (S : Genome α) (L : ℕ) (hL : 2 ≤ L)
    (hbranch : ¬ Nonbranching S L) :
    (fun n : ℕ => probability S L n (UnrestrictedML S L n)) =O[atTop]
      (fun n : ℕ => (n:ℝ)^(-(BranchingExcess S L:ℝ)/2)) := by
  have hc := UnrestrictedBranchingLimit.support_card_relation S L
  have hlt := lt_of_le_of_ne hc.1 (fun h => hbranch (hc.2.mpr h))
  have hex : 0 < UnrestrictedBranchingRate.excess S L := Nat.sub_pos_of_lt hlt
  have heq : (fun n => probability S L n (UnrestrictedML S L n)) =
      (fun n => UnrestrictedBranchingRate.successProb S L n) := by
    funext n
    rw [probability_congr S L n _ _ (unrestricted_ml_iff_iid S L n)]
    exact probability_eq_eventProb S L n _
  rw [heq]
  exact UnrestrictedBranchingRate.unrestricted_branching_rate S L hL hex

/-- Nonbranching support gives the finite-read lower bound for truth maximality. -/
theorem unrestricted_nonbranching_ml_bound (S : Genome α) (L n : ℕ)
    (hL : 2 ≤ L) (hnb : Nonbranching S L) :
    let m := (readSupport S L).card
    1-(m:ℝ)*((m:ℝ)-1)*Real.exp (-2*(n:ℝ)/(m:ℝ)^2) ≤
      probability S L n (UnrestrictedML S L n) := by
  rw [probability_congr S L n _ _ (unrestricted_ml_iff_iid S L n)]
  rw [probability_eq_eventProb]
  exact UnrestrictedNonbranchingML.unrestricted_nonbranching_success S L n hL hnb

/-- A strict exact-ML success event with two candidates. -/
def TwoCandidateSuccess (S D : Genome α) (L n : ℕ) (r : ReadTuple α L n) : Prop :=
  exactMultinomialLikelihood D L n r < exactMultinomialLikelihood S L n r

/-- Would adding reads always improve strict ML correctness for a fixed truth? -/
def FiniteReadSuccessMonotone (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S D : Genome α) (L : ℕ), 2 ≤ L → L ≤ S.len → L ≤ D.len →
    Monotone (fun n => probability S L n (TwoCandidateSuccess S D L n))

namespace Nonmonotone
open NonmonotonicityWitness281
theorem success_eq (n : ℕ) :
    probability truth 2 n (TwoCandidateSuccess truth competitor 2 n) =
      eventProb (NonmonotonicityWitness281.readLaw truth 2) n (successEvent n) := by
  rw [probability_congr truth 2 n _ (successEvent n)]
  · exact probability_eq_eventProb truth 2 n _
  · intro r
    unfold TwoCandidateSuccess successEvent
    rw [lt_iff_not_ge, lt_iff_not_ge]
    exact not_congr (exact_le_iff_tuple_le truth competitor 2 n r)
end Nonmonotone

/-- The general monotonicity conjecture is false. -/
theorem finite_read_success_not_monotone : ¬ FiniteReadSuccessMonotone (Fin 2) := by
  intro h
  open NonmonotonicityWitness281 in
  have hm := h truth competitor 2 (by decide) (by decide) (by decide) (show 1 ≤ 2 by decide)
  dsimp only at hm
  rw [Nonmonotone.success_eq, Nonmonotone.success_eq] at hm
  exact (not_le_of_gt NonmonotonicityWitness281.success_not_monotone) hm

#print axioms unrestricted_branching_ml_rate
#print axioms unrestricted_nonbranching_ml_bound
#print axioms finite_read_success_not_monotone

end AssemblyP1.ResearchStatistics
