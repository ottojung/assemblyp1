import AssemblyP1.UnrestrictedBranchingRate
import AssemblyP1.UnrestrictedBranchingLimit
import AssemblyP1.HistoricalObservedOnlyUniqueness

/-! Historical bridging and unrestricted likelihood failure can occur
together with probability approaching one for a fixed branching truth.
The full-support historical feasibility premise is explicit. -/
namespace AssemblyP1.ConceptualBranching
open SourceFaithfulIs OrientedRigidity ExactReadLikelihood
open HistoricalSharedEndpoint UnrestrictedRationalRealization
open FiniteReadRecovery FiniteReadRecoveryGenome
open UnrestrictedNonbranchingML UnrestrictedBranchingRate
open Finset Filter
open scoped BigOperators Classical Topology

variable {α : Type} [Fintype α] [DecidableEq α]

/-- An iid sample misses a specific read type with probability (1-p)^n. -/
theorem missing_probability {L : ℕ} (p : (Fin L → α) → ℝ) (hp : IsPmf p) (n : ℕ) (w : Fin L → α) :
    eventProb p n (fun r => ∀ i,r i≠w) = (1-p w)^n := by
  classical
  let q : (Fin L → α) → ℝ := fun e => if e=w then 0 else p e
  have hsum : ∑ e,q e = 1-p w := by
    have h : (∑ e,q e)+p w=1 := by
      rw [← hp.2]
      calc
        _ = ∑ e, (q e + if e=w then p w else 0) := by
          rw [Finset.sum_add_distrib]
          simp
        _ = ∑ e,p e := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : e=w <;> simp [q,he]
    linarith
  rw [← hsum,← sum_tupleLikelihood q n]
  unfold eventProb
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : ∀ i,r i≠w
  · rw [ite_eq_left h]
    unfold tupleLikelihood
    apply Finset.prod_congr rfl
    intro i _
    simp [q,h i]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    unfold tupleLikelihood
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [q,hi]

omit [Fintype α] in
/-- Each positive-probability read has at least one generating start. -/
theorem positive_read_mass_ge (S : Genome α) (L : ℕ) (w : Fin L → α)
    (hw : w ∈ support (L := L) S.len_pos S.sym) :
    1/(S.len:ℝ) ≤ circularReadPMF S L w := by
  have hpos := ((readMass_support S L).1 w).mp hw
  have hc : 1 ≤ readCount S L w := by
    by_contra! hh
    have hz : readCount S L w = 0 := by omega
    simp [readMass,hz] at hpos
  rw [← readMass_eq_circularReadPMF]
  have hq : (1:ℚ)/(S.len:ℚ) ≤ readMass S L w := by
    unfold readMass
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have hcast := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hcast
  exact hcast

set_option maxHeartbeats 1000000 in
/-- The historical event fails only if a truth read type is missed
(up to zero-probability samples). -/
theorem historical_failure_bound (S : Genome α) (L n : ℕ)
    (hf : Feasible S L (support (L := L) S.len_pos S.sym)) :
    eventProb (circularReadPMF S L) n (fun r => ¬ Feasible S L (Finset.univ.image r))
      ≤ (S.len:ℝ)*(1-1/(S.len:ℝ))^n := by
  classical
  let p := circularReadPMF S L
  let W := support (L := L) S.len_pos S.sym
  have hp := circularReadPMF_isPmf S L
  have hs : ∀ w, w ∈ W ↔ 0 < p w := by
    intro w
    change _ ↔ 0 < circularReadPMF S L w
    rw [← readMass_eq_circularReadPMF]
    exact ((readMass_support S L).1 w).trans (by exact_mod_cast (Iff.rfl : (0:ℚ)<readMass S L w ↔ _))
  have hcomp : eventProb p n (fun r => ¬ Feasible S L (Finset.univ.image r)) ≤
      eventProb p n (fun r => ∃ w ∈ W, ∀ i,r i≠w) := by
    unfold eventProb
    apply Finset.sum_le_sum
    intro r _
    by_cases hm : ∃ w ∈ W, ∀ i,r i≠w
    · simp only [hm,ite_true]
      by_cases h : Feasible S L (Finset.univ.image r)
      · simp only [h, not_true_eq_false, ite_false]
        exact tupleLikelihood_nonneg p n r hp.1
      · simp only [h, not_false_eq_true, ite_true, le_refl]
    · simp only [hm,ite_false]
      by_cases hpos : ∀ i, 0 < p (r i)
      · have heq : Finset.univ.image r=W := by
          ext w
          constructor
          · intro hw
            obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
            exact (hs _).mpr (hpos i)
          · intro hw
            have hex : ∃ i,r i=w := by
              by_contra! hn
              exact hm ⟨w,hw,hn⟩
            obtain ⟨i,hi⟩ := hex
            exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
        simp [heq, W, hf]
      · push Not at hpos
        obtain ⟨i,hi⟩ := hpos
        have hz : p (r i)=0 := le_antisymm hi (hp.1 _)
        have hprod : tupleLikelihood p n r=0 := by
          unfold tupleLikelihood
          exact Finset.prod_eq_zero (Finset.mem_univ i) hz
        simp [hprod]
  have hcard : W.card ≤ S.len := by
    unfold W support
    exact (Finset.card_image_le).trans_eq (by simp)
  have hbase : 0 ≤ 1-1/(S.len:ℝ) := by
    have hG : (1:ℝ) ≤ S.len := by exact_mod_cast S.len_pos
    have hGpos : (0:ℝ)<S.len := by positivity
    linarith [(div_le_iff₀ hGpos).mpr (by simpa using hG : (1:ℝ) ≤ 1*S.len)]
  have hu : eventProb p n (fun r => ∃ w ∈ W, ∀ i,r i≠w) ≤
      ∑ w ∈ W, eventProb p n (fun r => ∀ i,r i≠w) := by
    unfold eventProb
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro r _
    by_cases h : ∃ w ∈ W, ∀ i,r i≠w
    · rw [ite_eq_left h]
      obtain ⟨w,hw,hr⟩ := h
      have hnz : ∀ v ∈ W, 0 ≤ (if ∀ i,r i≠v then tupleLikelihood p n r else 0) := by
        intro v _
        split_ifs
        · exact tupleLikelihood_nonneg p n r hp.1
        · rfl
      have hh := Finset.single_le_sum hnz hw
      rwa [ite_eq_left hr] at hh
    · rw [ite_eq_right h]
      apply Finset.sum_nonneg
      intro w _
      split_ifs
      · exact tupleLikelihood_nonneg p n r hp.1
      · rfl
  have hterm : (∑ w ∈ W, eventProb p n (fun r => ∀ i,r i≠w)) ≤
      ∑ _w ∈ W, (1-1/(S.len:ℝ))^n := by
    apply Finset.sum_le_sum
    intro w hw
    rw [missing_probability p hp]
    have hpw : p w ≤ 1 := by
      rw [← hp.2]
      exact Finset.single_le_sum (fun e _ => hp.1 e) (Finset.mem_univ w)
    exact pow_le_pow_left₀ (by linarith) (by linarith [positive_read_mass_ge S L w hw]) n
  have hfinal : (∑ _w ∈ W, (1-1/(S.len:ℝ))^n) ≤
      (S.len:ℝ)*(1-1/(S.len:ℝ))^n := by
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hbase _)
  exact hcomp.trans (hu.trans (hterm.trans hfinal))

/-- Finite lower bound, retaining the exact maximality probability as a
separate term. A strictly better competitor exists on this event, whether
or not a global maximizer exists. -/
theorem bridging_and_failure_bound (S : Genome α) (L n : ℕ)
    (hf : Feasible S L (support (L := L) S.len_pos S.sym)) :
    1 - (S.len:ℝ)*(1-1/(S.len:ℝ))^n - successProb S L n ≤
    eventProb (circularReadPMF S L) n
      (fun r => Feasible S L (Finset.univ.image r) ∧
        ∃ D : Genome α, iidLikelihood S L n r < iidLikelihood D L n r) := by
  classical
  let p := circularReadPMF S L
  have hp := circularReadPMF_isPmf S L
  let A := fun r : Fin n → Fin L → α => Feasible S L (Finset.univ.image r)
  let B := fun r : Fin n → Fin L → α => ∀ D : Genome α, iidLikelihood D L n r ≤ iidLikelihood S L n r
  have hsum : 1 ≤ eventProb p n (fun r => A r ∧ ¬ B r) +
      eventProb p n (fun r => ¬ A r) + eventProb p n B := by
    rw [← eventProb_univ p n hp]
    unfold eventProb
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    by_cases ha : A r <;> by_cases hb : B r <;>
      simp [ha,hb,tupleLikelihood_nonneg p n r hp.1]
  have hfail := historical_failure_bound S L n hf
  change eventProb p n (fun r => ¬ A r) ≤ _ at hfail
  have heq : eventProb p n (fun r => A r ∧ ¬ B r) =
      eventProb p n (fun r => A r ∧ ∃ D : Genome α, iidLikelihood S L n r < iidLikelihood D L n r) := by
    unfold eventProb
    apply Finset.sum_congr rfl
    intro r _
    have h : ¬ B r ↔ ∃ D : Genome α, iidLikelihood S L n r < iidLikelihood D L n r := by
      unfold B
      push Not
      rfl
    simp only [h]
  change _ ≤ eventProb p n (fun r => A r ∧ ∃ D : Genome α, iidLikelihood S L n r < iidLikelihood D L n r)
  have hb : eventProb p n B = successProb S L n := rfl
  rw [hb] at hsum
  rw [← heq]
  linarith

/-- The joint event tends to one for a branching truth with historically
feasible full support. This does not assume existence of an ML genome. -/
theorem bridging_and_failure_tendsto_one (S : Genome α) (L : ℕ) (hL : 2≤L)
    (hf : Feasible S L (support (L := L) S.len_pos S.sym))
    (hbranch : (genomeNodes (L := L) S.len_pos S.sym).card <
      (support (L := L) S.len_pos S.sym).card) :
    Tendsto (fun n => eventProb (circularReadPMF S L) n
      (fun r => Feasible S L (Finset.univ.image r) ∧
        ∃ D : Genome α, iidLikelihood S L n r < iidLikelihood D L n r)) atTop (𝓝 1) := by
  classical
  let p := circularReadPMF S L
  have hp := circularReadPMF_isPmf S L
  have hG : (0:ℝ)<S.len := by exact_mod_cast S.len_pos
  have hG1 : (1:ℝ)≤S.len := by exact_mod_cast S.len_pos
  have hbase : 0≤1-1/(S.len:ℝ) := by
    linarith [(div_le_iff₀ hG).mpr (by simpa using hG1 : (1:ℝ)≤1*S.len)]
  have hlt : 1-1/(S.len:ℝ)<1 := by linarith [one_div_pos.mpr hG]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hbase hlt
  have hmiss : Tendsto (fun n : ℕ => (S.len:ℝ)*(1-1/(S.len:ℝ))^n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hpow : Tendsto (fun n : ℕ => (S.len:ℝ)*(1-1/(S.len:ℝ))^n) atTop (𝓝 ((S.len:ℝ)*0)))
  have hs : Tendsto (successProb S L) atTop (𝓝 0) :=
    UnrestrictedBranchingLimit.unrestricted_branching_success_tendsto_zero S L hL hbranch
  have hlo : Tendsto (fun n => 1-(S.len:ℝ)*(1-1/(S.len:ℝ))^n-successProb S L n)
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds.sub hmiss).sub hs :
      Tendsto (fun n => 1-(S.len:ℝ)*(1-1/(S.len:ℝ))^n-successProb S L n)
        atTop (𝓝 ((1:ℝ)-0-0)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro n
    exact bridging_and_failure_bound S L n hf
  · intro n
    change eventProb p n (fun r => Feasible S L (Finset.univ.image r) ∧
      ∃ D : Genome α, iidLikelihood S L n r < iidLikelihood D L n r) ≤ 1
    rw [← eventProb_univ p n hp]
    unfold eventProb
    apply Finset.sum_le_sum
    intro r _
    simp only [ite_true]
    split_ifs
    · exact le_rfl
    · exact tupleLikelihood_nonneg p n r hp.1

#print axioms bridging_and_failure_tendsto_one
#print axioms historical_failure_bound
#print axioms bridging_and_failure_bound
end AssemblyP1.ConceptualBranching
