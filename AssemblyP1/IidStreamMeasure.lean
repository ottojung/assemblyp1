import AssemblyP1.FiniteReadRecovery
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Infinite iid read streams with exactly the finite tuple likelihoods
already used in the recovery theory. -/
namespace AssemblyP1.IidStreamMeasure

open MeasureTheory Filter Finset FiniteReadRecovery
open scoped ENNReal BigOperators

variable {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

noncomputable def pmf (p : W → ℝ) (hp : IsPmf p) : PMF W :=
  PMF.ofFintype (fun w => ENNReal.ofReal (p w)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hp.1 w),hp.2]
    norm_num)

noncomputable def streamMeasure (p : W → ℝ) (hp : IsPmf p) : Measure (ℕ → W) := by
  letI : ∀ _ : ℕ, IsProbabilityMeasure (pmf p hp).toMeasure :=
    fun _ => PMF.toMeasure.isProbabilityMeasure _
  exact Measure.infinitePi (fun _ : ℕ => (pmf p hp).toMeasure)

instance streamMeasure_prob (p : W → ℝ) (hp : IsPmf p) :
    IsProbabilityMeasure (streamMeasure p hp) := by
  unfold streamMeasure
  infer_instance

def readPrefix (n : ℕ) (x : ℕ → W) : Fin n → W := fun i => x i.val

def cylinder (n : ℕ) (r : Fin n → W) : Set (ℕ → W) :=
  {x | readPrefix n x = r}

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem cylinder_eq_pi (n : ℕ) (r : Fin n → W) :
    cylinder n r = Set.pi (↑(Finset.range n) : Set ℕ)
      (fun i => if h : i<n then {r ⟨i,h⟩} else Set.univ) := by
  ext x
  constructor
  · intro h i hi
    have hi' : i<n := Finset.mem_range.mp hi
    change x i ∈ (if h : i<n then {r ⟨i,h⟩} else Set.univ)
    rw [dite_eq_left hi']
    exact congrFun h ⟨i,hi'⟩
  · intro h
    change readPrefix n x = r
    funext i
    have hi := h i.val (Finset.mem_range.mpr i.isLt)
    change x i.val ∈ (if h : i.val<n then {r ⟨i.val,h⟩} else Set.univ) at hi
    rw [dite_eq_left i.isLt] at hi
    exact hi

omit [Fintype W] in
theorem cylinder_measurable (n : ℕ) (r : Fin n → W) : MeasurableSet (cylinder n r) := by
  rw [cylinder_eq_pi]
  apply MeasurableSet.pi (Finset.range n).countable_toSet
  intro i hi
  rw [dite_eq_left (Finset.mem_range.mp hi)]
  exact measurableSet_singleton _

theorem measure_cylinder (p : W → ℝ) (hp : IsPmf p) (n : ℕ) (r : Fin n → W) :
    streamMeasure p hp (cylinder n r) = ENNReal.ofReal (tupleLikelihood p n r) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (pmf p hp).toMeasure :=
    fun _ => PMF.toMeasure.isProbabilityMeasure _
  rw [cylinder_eq_pi]
  unfold streamMeasure
  rw [Measure.infinitePi_pi (fun _ : ℕ => (pmf p hp).toMeasure)
    (s:=Finset.range n) (t:=fun i => if h : i<n then {r ⟨i,h⟩} else Set.univ) (fun i hi => by
      rw [dite_eq_left (Finset.mem_range.mp hi)]
      exact measurableSet_singleton _)]
  unfold tupleLikelihood
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hp.1 (r i)),
    Finset.prod_fin_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  rw [dite_eq_left (Finset.mem_range.mp hi),dite_eq_left (Finset.mem_range.mp hi),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

def prefixEvent (n : ℕ) (E : (Fin n → W) → Prop) : Set (ℕ → W) :=
  {x | E (readPrefix n x)}

omit [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem prefixEvent_eq_union (n : ℕ) (E : (Fin n → W) → Prop) [DecidablePred E] :
    prefixEvent n E = ⋃ r ∈ Finset.univ.filter E, cylinder n r := by
  ext x
  simp only [prefixEvent,Set.mem_ofPred_eq,Set.mem_iUnion,Finset.mem_filter,
    Finset.mem_univ,true_and,cylinder]
  constructor
  · intro h
    exact ⟨readPrefix n x,h,rfl⟩
  · rintro ⟨r,hr,he⟩
    exact he.symm ▸ hr

theorem prefixEvent_measurable (n : ℕ) (E : (Fin n → W) → Prop) :
    MeasurableSet (prefixEvent n E) := by
  classical
  rw [prefixEvent_eq_union]
  exact MeasurableSet.iUnion (fun r => MeasurableSet.iUnion (fun _ => cylinder_measurable n r))

theorem measure_prefixEvent (p : W → ℝ) (hp : IsPmf p) (n : ℕ)
    (E : (Fin n → W) → Prop) [DecidablePred E] :
    streamMeasure p hp (prefixEvent n E) =
      ENNReal.ofReal (eventProb p n E) := by
  rw [prefixEvent_eq_union]
  rw [measure_biUnion_finset]
  · simp only [measure_cylinder]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => tupleLikelihood_nonneg _ _ r hp.1)]
    unfold eventProb
    rw [Finset.sum_filter]
  · intro a ha b hb hab
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hab (hx.symm.trans hy)
  · intro r _
    exact cylinder_measurable n r

/-- The true likelihood is positive at every finite readPrefix, almost surely. -/
theorem ae_positive_likelihood (p : W → ℝ) (hp : IsPmf p) :
    ∀ᵐ x ∂streamMeasure p hp, ∀ n, 0 < tupleLikelihood p n (readPrefix n x) := by
  apply ae_all_iff.mpr
  intro n
  rw [ae_iff]
  classical
  change streamMeasure p hp (prefixEvent n (fun r => ¬0 < tupleLikelihood p n r)) = 0
  rw [measure_prefixEvent]
  have hz : eventProb p n (fun r => ¬0 < tupleLikelihood p n r) = 0 := by
    unfold eventProb
    apply Finset.sum_eq_zero
    intro r _
    split_ifs with h
    · exact le_antisymm (le_of_not_gt h) (tupleLikelihood_nonneg _ _ r hp.1)
    · rfl
  rw [hz,ENNReal.ofReal_zero]

#print axioms measure_prefixEvent
#print axioms ae_positive_likelihood

end AssemblyP1.IidStreamMeasure
