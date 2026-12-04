import AssemblyP1.PrimitiveP2UniformSeparation
import AssemblyP1.GenomeOrbitAdapter

/-!
# Geometric length-penalized exact MAP attainment

A positive score at one candidate excludes every sufficiently long
candidate. This proves attainment over all nonempty circular spellings,
without imposing a length or repeat bound on the search space.
-/

namespace AssemblyP1.LengthPriorMAP

open SourceFaithfulIs FiniteReadRecovery FiniteReadRecoveryGenome
open PrimitiveP2FiniteClass PrimitiveP2UniformSeparation

variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def score (β : ℝ) (L n : ℕ)
    (r : Fin n → Fin L → α) (D : Genome α) : ℝ :=
  β ^ D.len * tupleLikelihood (circularReadPMF D L) n r

theorem score_nonneg (β : ℝ) (hβ : 0 ≤ β) (L n : ℕ)
    (r : Fin n → Fin L → α) (D : Genome α) :
    0 ≤ score β L n r D := by
  unfold score
  exact mul_nonneg (pow_nonneg hβ _) (tupleLikelihood_nonneg _ _ r
    (circularReadPMF_isPmf D L).1)

theorem score_le_length_weight (β : ℝ) (hβ : 0 ≤ β) (L n : ℕ)
    (r : Fin n → Fin L → α) (D : Genome α) :
    score β L n r D ≤ β ^ D.len := by
  have h : tupleLikelihood (circularReadPMF D L) n r ≤ 1 := by
    unfold tupleLikelihood
    exact Finset.prod_le_one₀ (fun i _ => (circularReadPMF_isPmf D L).1 (r i)) (fun i _ => pmf_le_one (circularReadPMF_isPmf D L) (r i))
  unfold score
  simpa using mul_le_mul_of_nonneg_left h (pow_nonneg hβ D.len)

/-- A positive candidate score furnishes a finite exhaustive MAP search. -/
theorem finite_cutoff (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (L n : ℕ)
    (r : Fin n → Fin L → α) (S : Genome α)
    (hS : 0 < score β L n r S) :
    ∃ B : ℕ, S.len ≤ B ∧
      ∀ D : Genome α, B < D.len → score β L n r D < score β L n r S := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hS hβ1
  refine ⟨max k S.len, le_max_right _ _, ?_⟩
  intro D hD
  have hkD : k ≤ D.len := (le_max_left _ _).trans hD.le
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hkD
  have hj1 : β ^ j ≤ 1 := pow_le_one₀ hβ.le hβ1.le
  calc
    score β L n r D ≤ β ^ D.len := score_le_length_weight β hβ.le L n r D
    _ = β ^ k * β ^ j := by rw [hj, pow_add]
    _ ≤ β ^ k := by simpa using mul_le_mul_of_nonneg_left hj1 (pow_nonneg hβ.le k)
    _ < score β L n r S := hk

/-- Attainment of the exact length-weighted likelihood among all spellings.
The score is class-invariant; maximizing it is not summing over spellings. -/
theorem exists_MAP (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (L n : ℕ)
    (r : Fin n → Fin L → α)
    (hpos : ∃ S : Genome α, 0 < score β L n r S) :
    ∃ M : Genome α, 0 < score β L n r M ∧
      ∀ D : Genome α, score β L n r D ≤ score β L n r M := by
  classical
  obtain ⟨S, hS⟩ := hpos
  obtain ⟨B, hSB, htail⟩ := finite_cutoff β hβ hβ1 L n r S hS
  have hmem : S ∈ shortGenomes (α := α) B := (mem_shortGenomes (α := α) B S).mpr hSB
  obtain ⟨M, _, hM⟩ := Finset.exists_max_image (shortGenomes (α := α) B)
    (score β L n r) ⟨S, hmem⟩
  have hSM := hM S hmem
  refine ⟨M, hS.trans_le hSM, ?_⟩
  intro D
  by_cases hDB : D.len ≤ B
  · exact hM D ((mem_shortGenomes (α := α) B D).mpr hDB)
  · exact (htail D (Nat.lt_of_not_ge hDB)).le.trans hSM

end AssemblyP1.LengthPriorMAP

#print axioms AssemblyP1.LengthPriorMAP.exists_MAP

namespace AssemblyP1.LengthPriorMAP

open GenomeOrbitAdapter FiniteReadRecovery
open scoped BigOperators
variable {α : Type} [Fintype α] [DecidableEq α]

/-- All nonempty oriented rotation classes, indexed by length minus one. -/
def OrbitAt (α : Type) [Fintype α] [DecidableEq α] (k : ℕ) :=
  Quotient (rotSetoid α (k + 1))

instance (k : ℕ) : Fintype (OrbitAt α k) := by
  unfold OrbitAt
  infer_instance

def OrbitSpace (α : Type) [Fintype α] [DecidableEq α] :=
  Σ k : ℕ, OrbitAt α k

noncomputable def orbitWeight (β : ℝ) (o : OrbitSpace α) : ℝ :=
  β ^ (o.1 + 1)

/-- Summability of the prior on rotation classes, not on raw spellings. -/
theorem orbitWeight_summable (β : ℝ) (hβ : 0 < β)
    (hgeom : (Fintype.card α : ℝ) * β < 1) :
    Summable (orbitWeight (α := α) β) := by
  classical
  have hn : ∀ o : OrbitSpace α, 0 ≤ orbitWeight β o := fun o => pow_nonneg hβ.le _
  apply (summable_sigma_of_nonneg hn).mpr
  refine ⟨fun k => by exact hasSum_fintype (fun o : OrbitAt α k => orbitWeight β ⟨k,o⟩) |>.summable, ?_⟩
  let x : ℝ := (Fintype.card α : ℝ) * β
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hβ.le
  have hs : Summable (fun k : ℕ => x ^ (k+1)) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one hx hgeom).mul_right x
  apply hs.of_nonneg_of_le (fun k => tsum_nonneg (fun o => hn ⟨k,o⟩))
  intro k
  rw [tsum_fintype]
  have hc : Fintype.card (OrbitAt α k) ≤ Fintype.card α ^ (k+1) := by
    unfold OrbitAt
    calc
      _ ≤ Fintype.card (ZMod (k+1) → α) := Fintype.card_quotient_le _
      _ = _ := by rw [Fintype.card_fun, ZMod.card]
  simp only [orbitWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold x
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg hβ.le _)

/-- An attained positive maximum for any summable nonnegative score. -/
theorem summable_score_attains {ι : Type} (f : ι → ℝ)
    (hf : Summable f) (hpos : ∃ i, 0 < f i) :
    ∃ i, 0 < f i ∧ ∀ j, f j ≤ f i := by
  classical
  obtain ⟨i, hi⟩ := hpos
  have hfinite : {j | ¬ f j < f i}.Finite :=
    Filter.eventually_cofinite.mp ((tendsto_order.mp hf.tendsto_cofinite_zero).2 _ hi)
  let s := hfinite.toFinset
  have him : i ∈ s := by simp [s]
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image s f ⟨i,him⟩
  refine ⟨m, hi.trans_le (hm i him), ?_⟩
  intro j
  by_cases hj : j ∈ s
  · exact hm j hj
  · have hj' : f j < f i := by simpa [s] using hj
    exact hj'.le.trans (hm i him)

noncomputable def orbitScore (β : ℝ) (L n : ℕ)
    (r : Fin n → Fin L → α) (o : OrbitSpace α) : ℝ :=
  orbitWeight β o * tupleLikelihood (orbitReadPmf (o.1+1) L o.2) n r

theorem orbitScore_summable (β : ℝ) (hβ : 0 < β)
    (hgeom : (Fintype.card α : ℝ) * β < 1)
    (L n : ℕ) (r : Fin n → Fin L → α) :
    Summable (orbitScore β L n r) := by
  have hp (o : OrbitSpace α) : IsPmf (orbitReadPmf (o.1+1) L o.2) := by
    constructor
    · intro w
      induction o using Sigma.rec with
      | mk k c =>
        induction c using Quotient.inductionOn with
        | _ S =>
          change 0 ≤ readPmf S w
          unfold readPmf
          positivity
    · exact orbitReadPmf_sum_one _ _ _
  have hn (o : OrbitSpace α) : 0 ≤ orbitScore β L n r o :=
    mul_nonneg (pow_nonneg hβ.le _) (tupleLikelihood_nonneg _ _ r (hp o).1)
  apply (orbitWeight_summable (α := α) β hβ hgeom).of_nonneg_of_le hn
  intro o
  have h : tupleLikelihood (orbitReadPmf (o.1+1) L o.2) n r ≤ 1 := by
    unfold tupleLikelihood
    exact Finset.prod_le_one₀ (fun i _ => (hp o).1 (r i))
      (fun i _ => PrimitiveP2UniformSeparation.pmf_le_one (hp o) (r i))
  unfold orbitScore orbitWeight
  simpa using mul_le_mul_of_nonneg_left h (pow_nonneg hβ.le (o.1+1))

/-- MAP existence directly on the rotation-class model. -/
theorem exists_orbit_MAP (β : ℝ) (hβ : 0 < β)
    (hgeom : (Fintype.card α : ℝ) * β < 1)
    (L n : ℕ) (r : Fin n → Fin L → α)
    (hpos : ∃ o, 0 < orbitScore β L n r o) :
    ∃ o, 0 < orbitScore β L n r o ∧
      ∀ d, orbitScore β L n r d ≤ orbitScore β L n r o :=
  summable_score_attains _ (orbitScore_summable β hβ hgeom L n r) hpos

end AssemblyP1.LengthPriorMAP

#print axioms AssemblyP1.LengthPriorMAP.orbitWeight_summable
#print axioms AssemblyP1.LengthPriorMAP.exists_orbit_MAP

namespace AssemblyP1.LengthPriorMAP

open FiniteReadRecovery
variable {α : Type} [Fintype α] [DecidableEq α]

/-- Positive marginal is sufficient, rather than an explicit witness. -/
theorem exists_orbit_MAP_of_positive_marginal (β : ℝ) (hβ : 0 < β)
    (hgeom : (Fintype.card α : ℝ) * β < 1)
    (L n : ℕ) (r : Fin n → Fin L → α)
    (hmarg : 0 < ∑' o, orbitScore β L n r o) :
    ∃ o, 0 < orbitScore β L n r o ∧
      ∀ d, orbitScore β L n r d / (∑' e, orbitScore β L n r e) ≤
        orbitScore β L n r o / (∑' e, orbitScore β L n r e) := by
  have hp : ∃ o, 0 < orbitScore β L n r o := by
    by_contra! hn
    have hsum : (∑' o, orbitScore β L n r o) ≤ 0 := tsum_nonpos hn
    exact (not_lt_of_ge hsum) hmarg
  obtain ⟨o, ho, hmax⟩ := exists_orbit_MAP β hβ hgeom L n r hp
  exact ⟨o, ho, fun d => div_le_div_of_nonneg_right (hmax d) hmarg.le⟩

end AssemblyP1.LengthPriorMAP

#print axioms AssemblyP1.LengthPriorMAP.exists_orbit_MAP_of_positive_marginal
