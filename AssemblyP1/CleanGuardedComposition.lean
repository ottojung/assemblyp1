import AssemblyP1.CleanNearGuarded
import AssemblyP1.CleanLargeGuarded

/-! End-to-end statistical composition of the actual guarded generators.
Only the common support representative and score implementation obligations
remain explicit. Neither generator takes the true genome length. -/
namespace AssemblyP1.CleanGuardedComposition
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanGenomeFilter GenomeSpectrumFibre CleanGenomeSelection CleanPenaltyScore
open CleanCandidateFilter CleanEstimatorComposition CleanTripleSplit
open EmpiricalDivergence CleanConfidenceBudget CleanGuardSuccess CleanLinearRuntime
open scoped Classical BigOperators

def GoodPrefix (S : DNAGenome) (L n t : ℕ) (x : Block L (n/3)) : Prop :=
  (2*S.len≤3*L → ∃ D∈CleanNearGuarded.guarded L n t x,IsRotation D S) ∧
  (largeStatGuard n L t statK → CleanLargeGuarded.Covered S L (n/3) x)

theorem prefix_budget (S : DNAGenome) (L n t : ℕ) (hL : 2≤L)
    (hLG : L<S.len) (ht : 1≤t) (hn : sampleK*scale S.len L*(t:ℝ)≤n) :
    eventProb (circularReadPMF S L) (n/3) (fun x => ¬GoodPrefix S L n t x)
      ≤2*Real.exp (-(t:ℝ)) := by
  classical
  let p := circularReadPMF S L
  let A := fun x : Block L (n/3) => ¬(2*S.len≤3*L →
    ∃ D∈CleanNearGuarded.guarded L n t x,IsRotation D S)
  let B := fun x : Block L (n/3) => ¬(largeStatGuard n L t statK →
    CleanLargeGuarded.Covered S L (n/3) x)
  have ha : eventProb p (n/3) A≤Real.exp (-(t:ℝ)) := by
    by_cases h : 2*S.len≤3*L
    · have hh := CleanNearGuarded.guarded_failure S L n t hL hLG h ht hn
      convert hh using 1
      unfold eventProb
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : ¬∃ D∈CleanNearGuarded.guarded L n t x,IsRotation D S
      · have ha : A x := fun k => hx (k h)
        rw [ite_eq_left ha,ite_eq_left hx]
      · have ha : ¬A x := fun k => hx (fun hh => k (fun _ => hh))
        rw [ite_eq_right ha,ite_eq_right hx]
    · unfold eventProb
      simp [A,h,Real.exp_nonneg]
  have hb : eventProb p (n/3) B≤Real.exp (-(t:ℝ)) := by
    by_cases h : largeStatGuard n L t statK
    · have hh : 180000*(S.len:ℝ)^2*(t:ℝ)≤(n/3:ℕ) := by
        by_cases hnear : 2*S.len≤3*L
        · exact near_stat_success S.len L n t hnear h
        · exact (far_stat_success S.len L n t hL hLG (by omega) ht hn).2
      have hbudget : 2*(S.len:ℝ)^2*(t:ℝ)≤(n/3:ℕ) := by
        nlinarith [show 0≤(S.len:ℝ)^2*(t:ℝ) by positivity]
      have hc := CleanLargeGuarded.covered_budget S L (n/3) (t:ℝ) (by exact_mod_cast ht) hbudget
      convert hc using 1
      unfold eventProb
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : ¬CleanLargeGuarded.Covered S L (n/3) x
      · have hb : B x := fun k => hx (k h)
        rw [ite_eq_left hb,ite_eq_left hx]
      · have hb : ¬B x := fun k => hx (fun hh => k (fun _ => hh))
        rw [ite_eq_right hb,ite_eq_right hx]
    · unfold eventProb
      simp [B,h,Real.exp_nonneg]
  have ho := DirectSpectrumRecovery.eventProb_or_le p (circularReadPMF_isPmf S L) (n/3) A B
  have hm : eventProb p (n/3) (fun x => ¬GoodPrefix S L n t x)≤
      eventProb p (n/3) (fun x => A x ∨ B x) := by
    unfold eventProb
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : ¬GoodPrefix S L n t x
    · have hh : A x ∨ B x := by simpa only [GoodPrefix,A,B,not_and_or] using hx
      rw [ite_eq_left hx,ite_eq_left hh]
    · rw [ite_eq_right hx]
      split_ifs
      · exact tupleLikelihood_nonneg p _ x (circularReadPMF_isPmf S L).1
      · rfl
  have hu : eventProb p (n/3) (fun x => A x ∨ B x)≤
      eventProb p (n/3) A+eventProb p (n/3) B := by
    convert ho using 1 <;> first | apply event_dec_eq | congr 1 <;> apply event_dec_eq
  have hh := hm.trans (hu.trans (add_le_add ha hb))
  convert hh using 1 <;> first | apply event_dec_eq | ring

theorem good_generators (S : DNAGenome) (L n t : ℕ) (hL : 2≤L)
    (hLG : L<S.len) (hfibre : spectrumFibreCard S L=1) (ht : 1≤t)
    (hn : sampleK*scale S.len L*(t:ℝ)≤n)
    (R : RepFamily L) (rep : RepMap L)
    (hR : R (supportEdges S L)⊆supportEdges S L)
    (hunit : ∃ w∈R (supportEdges S L),readCount S L w=1)
    (hrep : ∀ w∈supportEdges S L,rep (supportEdges S L) w∈R (supportEdges S L) ∧
      readCount S L w=readCount S L (rep (supportEdges S L) w))
    (x y : Block L (n/3)) (hx : GoodPrefix S L n t x)
    (hy : Accurate S L (R (supportEdges S L)) (fun w => freq w (n/3) y))
    (hxpos : tupleLikelihood (circularReadPMF S L) (n/3) x≠0) :
    (∃ D∈CleanNearGuarded.guarded L n t x∪CleanLargeGuarded.guarded L n t R rep x y,IsRotation D S) ∧
    (∀ D∈CleanNearGuarded.guarded L n t x,D.len≤2*S.len) ∧
    (∀ D∈CleanLargeGuarded.guarded L n t R rep x y,supportEdges D L=supportEdges S L) := by
  classical
  refine ⟨?_,CleanNearGuarded.guarded_cap S L n t hLG.le x,?_⟩
  · by_cases hnear : 2*S.len≤3*L
    · obtain ⟨D,hD,hrot⟩ := hx.1 hnear
      exact ⟨D,Finset.mem_union.mpr (Or.inl hD),hrot⟩
    · obtain ⟨hg,hb⟩ := far_stat_success S.len L n t hL hLG (by omega) ht hn
      have he := CleanLargeGuarded.observed_eq S L (n/3) x hxpos (hx.2 hg)
      have hGn : S.len^2≤n := by
        have hnr : ((n/3:ℕ):ℝ)≤n := by exact_mod_cast Nat.div_le_self n 3
        have htR : (1:ℝ)≤t := by exact_mod_cast ht
        have hr : (S.len:ℝ)^2≤n := by nlinarith [mul_nonneg (sq_nonneg (S.len:ℝ)) (sub_nonneg.mpr htR)]
        exact_mod_cast hr
      obtain ⟨D,hD,hrot⟩ := CleanLargeGuarded.guarded_contains_truth S L n t hL hLG.le hfibre R rep x y he hg hGn hR hunit hy hrep
      exact ⟨D,Finset.mem_union.mpr (Or.inr hD),hrot⟩
  · by_cases hg : largeStatGuard n L t statK
    · exact CleanLargeGuarded.guarded_support S L n t R rep x y
        (CleanLargeGuarded.observed_eq S L (n/3) x hxpos (hx.2 hg))
    · rw [CleanLargeGuarded.guarded_disabled L n t R rep x y hg]
      simp

#print axioms prefix_budget
#print axioms good_generators
end AssemblyP1.CleanGuardedComposition

namespace AssemblyP1.CleanGuardedComposition
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanGenomeFilter GenomeSpectrumFibre CleanGenomeSelection CleanPenaltyScore
open CleanCandidateFilter CleanEstimatorComposition CleanTripleSplit
open EmpiricalDivergence CleanConfidenceBudget CleanGuardSuccess CleanLinearRuntime
open scoped Classical BigOperators

noncomputable def guardedEstimator (L n t : ℕ) (ha : 0<n/3)
    (R : RepFamily L) (rep : RepMap L)
    (approx : Score L (n/3) (n/3) (n-2*(n/3))) (fallback : DNAGenome)
    (r : Fin (n/3+(n/3+(n-2*(n/3)))) → DNARead L) : DNAGenome :=
  estimator L (n/3) (n/3) (n-2*(n/3)) ha
    (fun x _ => CleanNearGuarded.guarded L n t x)
    (CleanLargeGuarded.guarded L n t R rep) R approx fallback
    (block1 r) (block2 r) (block3 r)

/-- The actual guarded candidate generators achieve the target sample
scale, with only the support-representative and score obligations open.
The split length equals n by elementary natural-number arithmetic. -/
theorem guarded_confidence (S : DNAGenome) (L n t : ℕ) (ha : 0<n/3)
    (hL : 2≤L) (hLG : L<S.len) (hprim : S.IsPrimitive)
    (hfibre : spectrumFibreCard S L=1)
    (hcard : L+1≤(supportEdges S L).card)
    (R : RepFamily L) (rep : RepMap L)
    (hR : R (supportEdges S L)⊆supportEdges S L)
    (hunit : ∃ w∈R (supportEdges S L),readCount S L w=1)
    (hrep : ∀ D : DNAGenome,∀ w∈supportEdges D L,
      rep (supportEdges D L) w∈R (supportEdges D L) ∧
      readCount D L w=readCount D L (rep (supportEdges D L) w))
    (hbudget : ∑ w∈R (supportEdges S L),readCount S L w≤9*(S.len-L))
    (ht : 1≤t) (hn : sampleK*scale S.len L*(t:ℝ)≤n)
    (approx : Score L (n/3) (n/3) (n-2*(n/3))) (fallback : DNAGenome)
    (happrox : ∀ x y,∀ D∈retain L R (fun w => freq w (n/3) y)
      (x ⟨0,ha⟩) (CleanNearGuarded.guarded L n t x∪CleanLargeGuarded.guarded L n t R rep x y),∀ z,
      tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0 →
      |approx x y D z-score (circularReadPMF D L) (n-2*(n/3)) z D.len|≤1/8) :
    eventProb (circularReadPMF S L) (n/3+(n/3+(n-2*(n/3))))
      (fun r => ¬IsRotation (guardedEstimator L n t ha R rep approx fallback r) S)
      ≤5*Real.exp (-(t:ℝ)) := by
  classical
  have hF : 0≤ scale S.len L*(t:ℝ) := by unfold scale; positivity
  obtain ⟨hb,hc⟩ := block_budget S.len L n t hL hLG ht hn
  have htR : (1:ℝ)≤t := by exact_mod_cast ht
  have h1 := prefix_budget S L n t hL hLG ht hn
  have h2 : @eventProb (DNARead L) _ (circularReadPMF S L) (n/3)
      (fun _ => ¬True) (fun _ => @instDecidableNot True (Classical.propDecidable True))≤(0:ℝ) := by unfold eventProb; simp
  have hh := three_block_confidence S L (n/3) (n/3) (n-2*(n/3)) ha
    hL hLG hprim hfibre hcard R rep hR hunit hrep
    (fun x _ => CleanNearGuarded.guarded L n t x)
    (CleanLargeGuarded.guarded L n t R rep)
    (GoodPrefix S L n t) (fun _ => True)
    (by
      intro x y hx _ hy hxpos
      exact good_generators S L n t hL hLG hfibre ht hn R rep hR hunit (hrep S) x y hx hy hxpos)
    (t:ℝ) htR (by nlinarith) (by nlinarith) hbudget
    (2*Real.exp (-(t:ℝ))) 0 h1 h2 approx fallback happrox
  convert hh using 1 <;> first | apply event_dec_eq | ring

#print axioms guarded_confidence
end AssemblyP1.CleanGuardedComposition

namespace AssemblyP1.CleanGuardedComposition
open CleanConfidenceBudget
/-- The confidence parameter t=s+4 pays both the five-term guarded
estimator bound and one additional shortcut error. -/
theorem dyadic_budget (s : ℕ) :
    6*Real.exp (-((s+4:ℕ):ℝ)) ≤ 1/(2:ℝ)^s := by
  have h := exp_nat_ge_pow_two (s+4)
  rw [pow_add] at h
  norm_num at h
  rw [Real.exp_neg]
  have hp : 0<(2:ℝ)^s := by positivity
  have he := Real.exp_pos ((s+4:ℕ):ℝ)
  change 6 / Real.exp ((s+4:ℕ):ℝ) ≤ 1/(2:ℝ)^s
  rw [div_le_div_iff₀ he hp]
  push_cast
  nlinarith

#print axioms dyadic_budget
end AssemblyP1.CleanGuardedComposition
