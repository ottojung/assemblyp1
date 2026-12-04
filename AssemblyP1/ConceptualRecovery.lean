import AssemblyP1.HistoricalObservedOnlyUniqueness
import AssemblyP1.UnrestrictedRationalRealization
import AssemblyP1.FiniteBayesDecision

/-! Mathematical endpoints underlying the conceptual manuscript revision.
The reconstruction certificate is an external decoder-correctness premise,
not an assertion that ordinary likelihood is a conditional posterior. -/
namespace AssemblyP1.ConceptualRecovery
open scoped BigOperators Classical
open Finset
open SourceFaithfulIs HistoricalSharedEndpoint OrientedRigidity
open HistoricalObservedOnlyUniqueness ExactReadLikelihood UnrestrictedRationalRealization

section Decision
open FiniteBayesDecision
variable {Θ X : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype X]

noncomputable def certificateMass (J : Θ → X → ℝ) (H : Θ → X → Prop) : ℝ := by
  classical
  exact ∑ θ, ∑ x, if H θ x then J θ x else 0

/-- A correct decoder on a certificate event succeeds with at least its mass. -/
theorem certificate_le_decoder_success (J : Θ → X → ℝ) (H : Θ → X → Prop)
    (d : X → Θ) (hJ : ∀ θ x, 0 ≤ J θ x)
    (hd : ∀ θ x, H θ x → d x = θ) :
    certificateMass J H ≤ success J d := by
  classical
  unfold certificateMass success
  apply Finset.sum_le_sum
  intro θ _
  apply Finset.sum_le_sum
  intro x _
  by_cases h : H θ x
  · simp [h, hd θ x h]
  · simp [h]
    split_ifs <;> [exact hJ θ x; rfl]

/-- All pointwise MAP decisions, including arbitrary deterministic tie policies,
dominate the mass of any external decoder certificate. -/
theorem certificate_le_map_success (J : Θ → X → ℝ) (H : Θ → X → Prop)
    (d m : X → Θ) (hJ : ∀ θ x, 0 ≤ J θ x)
    (hd : ∀ θ x, H θ x → d x = θ)
    (hm : ∀ x θ, J θ x ≤ J (m x) x) :
    certificateMass J H ≤ success J m :=
  (certificate_le_decoder_success J H d hJ hd).trans
    (pointwise_MAP_optimal J m d hm)

/-- A randomized tie policy supported on joint-mass maxima is also optimal. -/
theorem certificate_le_randomized_map_success (J : Θ → X → ℝ)
    (H : Θ → X → Prop) (d m : X → Θ) (w : X → Θ → ℝ)
    (hJ : ∀ θ x, 0 ≤ J θ x)
    (hd : ∀ θ x, H θ x → d x = θ)
    (hm : ∀ x θ, J θ x ≤ J (m x) x)
    (hnorm : ∀ x, ∑ θ, w x θ = 1)
    (htie : ∀ x θ, w x θ ≠ 0 → J θ x = J (m x) x) :
    certificateMass J H ≤ randomizedSuccess J w := by
  have heq : randomizedSuccess J w = success J m := by
    rw [success_eq_observation_sum]
    unfold randomizedSuccess
    apply Finset.sum_congr rfl
    intro x _
    calc
      (∑ θ, w x θ * J θ x) = ∑ θ, w x θ * J (m x) x := by
        apply Finset.sum_congr rfl
        intro θ _
        by_cases hz : w x θ = 0
        · simp [hz]
        · rw [htie x θ hz]
      _ = J (m x) x := by rw [← Finset.sum_mul, hnorm, one_mul]
  rw [heq]
  exact certificate_le_map_success J H d m hJ hd hm

/-- A constant positive prior weight turns any likelihood-maximizing
decision into a joint-mass maximizer; the decision rule can break ties
arbitrarily. Uniformity is on the finite hypothesis type itself. -/
theorem uniform_likelihood_certificate (L : Θ → X → ℝ) (H : Θ → X → Prop)
    (c : ℝ) (hc : 0<c) (hL : ∀ θ x, 0≤L θ x)
    (d m : X → Θ) (hd : ∀ θ x, H θ x → d x = θ)
    (hm : ∀ x θ, L θ x ≤ L (m x) x) :
    certificateMass (fun θ x => c*L θ x) H ≤ success (fun θ x => c*L θ x) m :=
  certificate_le_map_success _ H d m
    (fun θ x => mul_nonneg hc.le (hL θ x)) hd
    (fun x θ => mul_le_mul_of_nonneg_left (hm x θ) hc.le)

/-- The same bound for any randomized policy supported on ML maxima. -/
theorem uniform_likelihood_randomized_certificate (L : Θ → X → ℝ) (H : Θ → X → Prop)
    (c : ℝ) (hc : 0<c) (hL : ∀ θ x, 0≤L θ x)
    (d m : X → Θ) (w : X → Θ → ℝ)
    (hd : ∀ θ x, H θ x → d x = θ)
    (hm : ∀ x θ, L θ x ≤ L (m x) x)
    (hnorm : ∀ x, ∑ θ, w x θ = 1)
    (htie : ∀ x θ, w x θ ≠ 0 → L θ x = L (m x) x) :
    certificateMass (fun θ x => c*L θ x) H ≤ randomizedSuccess (fun θ x => c*L θ x) w :=
  certificate_le_randomized_map_success _ H d m w
    (fun θ x => mul_nonneg hc.le (hL θ x)) hd
    (fun x θ => mul_le_mul_of_nonneg_left (hm x θ) hc.le) hnorm
    (fun x θ h => congrArg (c*·) (htie x θ h))

#print axioms uniform_likelihood_certificate
#print axioms uniform_likelihood_randomized_certificate
#print axioms certificate_le_map_success
#print axioms certificate_le_randomized_map_success
end Decision

section Support
variable {α : Type} [Fintype α] [DecidableEq α]

/-- A nonrotational equal-length competitor whose support contains all
observations must contain an unobserved type under historical bridging.
No assumption of complete observations is needed. -/
theorem wrong_candidate_has_unobserved_type {G L : ℕ} (hG : 0 < G)
    (S D : Fin G → α) (W : Finset (Fin L → α)) (hL : 2 ≤ L)
    (hLG : L ≤ G) (hf : Feasible (mkGenome hG S) L W)
    (hsub : W ⊆ support hG S) (hD : W ⊆ support hG D)
    (hne : ¬ PopulationReduction.RotEquiv hG D S) :
    ∃ e ∈ support hG D, e ∉ W := by
  classical
  by_contra! h
  have heq : support hG D = W :=
    Finset.Subset.antisymm h hD
  exact hne (historical_observed_only_unique hG S D W hL hLG hf hsub heq).2.2

/-- The unobserved type costs at least one start out of G in the competitor.
This is the exact deterministic mass penalty underlying the type bound. -/
theorem wrong_candidate_observed_mass_le {G L : ℕ} (hG : 0 < G)
    (S D : Fin G → α) (W : Finset (Fin L → α)) (hL : 2 ≤ L)
    (hLG : L ≤ G) (hf : Feasible (mkGenome hG S) L W)
    (hsub : W ⊆ support hG S) (hD : W ⊆ support hG D)
    (hne : ¬ PopulationReduction.RotEquiv hG D S) :
    (∑ e ∈ W, readMass (mkGenome hG D) L e) ≤ 1 - 1/(G:ℚ) := by
  classical
  obtain ⟨e, he, hn⟩ :=
    wrong_candidate_has_unobserved_type hG S D W hL hLG hf hsub hD hne
  let q := readMass (mkGenome hG D) L
  have hq0 := (readMass_law (mkGenome hG D) L).1
  have hq1 := (readMass_law (mkGenome hG D) L).2.1
  have hepos : 0 < q e := by
    apply ((readMass_support (mkGenome hG D) L).1 e).mp
    exact he
  have hcnt : 1 ≤ readCount (mkGenome hG D) L e := by
    by_contra! h
    have hz : readCount (mkGenome hG D) L e = 0 := by omega
    simp [q, readMass, hz] at hepos
  have hqge : 1/(G:ℚ) ≤ q e := by
    unfold q readMass
    change 1/(G:ℚ) ≤ (readCount (mkGenome hG D) L e : ℚ)/(G:ℚ)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcnt) (by positivity)
  have hincl : W ⊆ (Finset.univ : Finset (Fin L → α)).erase e := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hw), Finset.mem_univ _⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hincl
    (fun w _ _ => hq0 w)
  have htotal := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin L → α)))
    (f := q) (Finset.mem_univ e)
  change (∑ w ∈ W, q w) ≤ 1 - 1/(G:ℚ)
  change (∑ w, q w) = 1 at hq1
  linarith

#print axioms wrong_candidate_has_unobserved_type
#print axioms wrong_candidate_observed_mass_le
end Support
end AssemblyP1.ConceptualRecovery
