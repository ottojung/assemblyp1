import AssemblyP1.ConceptualRecovery
import AssemblyP1.BalancedSampleAttainment
import AssemblyP1.UnrestrictedNonbranchingML

/-! A method-of-types bound without counting competitors. The empirical
distribution is selected by the observed type, not by the candidate genome. -/
namespace AssemblyP1.ConceptualTypeBound
open scoped BigOperators Classical
open Finset
open SourceFaithfulIs HistoricalSharedEndpoint OrientedRigidity
open ExactReadLikelihood UnrestrictedRationalRealization
open ConceptualRecovery BalancedSampleAttainment
open FiniteReadRecovery FiniteReadRecoveryGenome PopulationGibbs
open UnrestrictedNonbranchingML

variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def empiricalLaw (L n : ℕ) (t : Fin n → Fin L → α) : (Fin L → α) → ℝ :=
  fun e => empiricalMass L n t e

theorem empiricalLaw_isPmf (L n : ℕ) (hn : 0<n) (t : Fin n → Fin L → α) :
    IsPmf (empiricalLaw L n t) := empirical_isProb L n hn t

omit [Fintype α] in
/-- All observed coordinates are in the support of the empirical law. -/
theorem empiricalLaw_pos (L n : ℕ) (hn : 0<n) (t : Fin n → Fin L → α) (i : Fin n) :
    0 < empiricalLaw L n t (t i) := by
  unfold empiricalLaw
  exact_mod_cast (empirical_pos_iff L n hn t (t i)).mpr ⟨i,rfl⟩

/-- If a candidate puts at most a mass a on the observed support, its product
likelihood is at most a^n times the saturated empirical likelihood. -/
theorem observed_mass_product_bound (L n : ℕ) (hn : 0<n) (t : Fin n → Fin L → α)
    (q : (Fin L → α) → ℝ) (hq : IsPmf q) (a : ℝ) (ha : 0 ≤ a)
    (hm : (∑ e ∈ Finset.univ.image t, q e) ≤ a)
    (hpos : ∀ i, 0 < q (t i)) :
    tupleLikelihood q n t ≤ a^n * tupleLikelihood (empiricalLaw L n t) n t := by
  classical
  let W := Finset.univ.image t
  let b := ∑ e ∈ W, q e
  have hb : 0 < b := by
    have hmem : t ⟨0,hn⟩ ∈ W := Finset.mem_image.mpr ⟨⟨0,hn⟩,Finset.mem_univ _,rfl⟩
    have hle : q (t ⟨0,hn⟩) ≤ b :=
      Finset.single_le_sum (fun e _ => hq.1 e) hmem
    exact (hpos _).trans_le hle
  let r : (Fin L → α) → ℝ := fun e => if e ∈ W then q e / b else 0
  have hr : IsProb r := by
    refine ⟨fun e => ?_, ?_⟩
    · unfold r
      split_ifs
      · exact div_nonneg (hq.1 e) hb.le
      · exact le_rfl
    · unfold r
      rw [← Finset.sum_filter]
      have hW : (Finset.univ.filter (fun e => e ∈ W)) = W := by ext e; simp
      rw [hW, ← Finset.sum_div]
      change b / b = 1
      exact div_self hb.ne'
  have hmul (i : Fin n) : q (t i) = b * r (t i) := by
    have hi : t i ∈ W := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    simp only [r,hi,ite_true]
    field_simp
  unfold tupleLikelihood
  calc
    (∏ i, q (t i)) = ∏ i, b * r (t i) := Finset.prod_congr rfl (fun i _ => hmul i)
    _ = b^n * (∏ i, r (t i)) := by rw [Finset.prod_mul_distrib]; simp
    _ ≤ a^n * (∏ i, (empiricalLaw L n t) (t i)) := by
      apply mul_le_mul (pow_le_pow_left₀ hb.le hm _) (empirical_product_optimal L n hn t r hr)
      · apply Finset.prod_nonneg
        exact fun i _ => hr.1 (t i)
      · positivity

omit [Fintype α] in
/-- Each empirical count lies between zero and n. -/
theorem observedCount_le (L n : ℕ) (t : Fin n → Fin L → α) (w : Fin L → α) :
    observedCount t w ≤ n := by
  unfold observedCount
  calc
    (∑ i : Fin n, if t i = w then 1 else 0) ≤ ∑ _i : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> omega
    _ = n := by simp

/-- A type index only has coordinates on the TRUE support. -/
def typeIndex (L n : ℕ) (W : Finset (Fin L → α)) (t : Fin n → Fin L → α) :
    W → Fin (n+1) :=
  fun w => ⟨observedCount t w, Nat.lt_succ_of_le (observedCount_le L n t w)⟩

omit [Fintype α] in
/-- Two samples supported on W and sharing the restricted type index
have the same empirical probability distribution. -/
theorem empiricalLaw_eq_of_typeIndex (L n : ℕ) (W : Finset (Fin L → α))
    (s t : Fin n → Fin L → α)
    (hs : ∀ i, s i ∈ W) (ht : ∀ i, t i ∈ W)
    (heq : typeIndex L n W s = typeIndex L n W t) :
    empiricalLaw L n s = empiricalLaw L n t := by
  funext e
  have hc : observedCount s e = observedCount t e := by
    by_cases h : e ∈ W
    · exact congrArg Fin.val (congrFun heq ⟨e,h⟩)
    · have hzs : observedCount s e = 0 := by
        unfold observedCount
        apply Finset.sum_eq_zero
        intro i _
        have hne : s i ≠ e := fun hh => h (hh ▸ hs i)
        simp [hne]
      have hzt : observedCount t e = 0 := by
        unfold observedCount
        apply Finset.sum_eq_zero
        intro i _
        have hne : t i ≠ e := fun hh => h (hh ▸ ht i)
        simp [hne]
      rw [hzs,hzt]
  unfold empiricalLaw empiricalMass
  rw [hc]

set_option maxHeartbeats 1000000 in
/-- A generic bound for any event on which the true product likelihood
is at most c^n times the saturated empirical product. The number of
possible empirical types is at most (n+1)^{|true support|}. -/
theorem event_type_bound (L n : ℕ) (hn : 0<n) (p : (Fin L → α) → ℝ)
    (hp : IsPmf p) (W : Finset (Fin L → α)) (hsupp : ∀ e, e ∈ W ↔ 0<p e)
    (E : (Fin n → Fin L → α) → Prop) (c : ℝ) (hc : 0 ≤ c)
    (hE : ∀ t, E t → (∀ i, 0 < p (t i)) →
      tupleLikelihood p n t ≤ c^n * tupleLikelihood (empiricalLaw L n t) n t) :
    eventProb p n E ≤ (n+1:ℝ)^W.card * c^n := by
  classical
  let T := W → Fin (n+1)
  let idx := typeIndex L n W
  have hzero (r : Fin n → Fin L → α) (h : ¬ ∀ i, 0 < p (r i)) :
      tupleLikelihood p n r = 0 := by
    push Not at h
    obtain ⟨i,hi⟩ := h
    unfold tupleLikelihood
    exact Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm hi (hp.1 _))
  have htype (k : T) : eventProb p n (fun r => E r ∧ idx r = k) ≤ c^n := by
    by_cases h : ∃ r, E r ∧ idx r = k ∧ ∀ i, 0 < p (r i)
    · obtain ⟨r₀,hE0,hidx0,hp0⟩ := h
      let q := empiricalLaw L n r₀
      have hq := empiricalLaw_isPmf L n hn r₀
      calc
        _ ≤ ∑ r : Fin n → Fin L → α, c^n * tupleLikelihood q n r := by
          unfold eventProb
          apply Finset.sum_le_sum
          intro r _
          split_ifs with hr
          · by_cases hrp : ∀ i, 0 < p (r i)
            · have heq : empiricalLaw L n r = q := by
                apply empiricalLaw_eq_of_typeIndex L n W r r₀
                · exact fun i => (hsupp _).mpr (hrp i)
                · exact fun i => (hsupp _).mpr (hp0 i)
                · exact hr.2.trans hidx0.symm
              rw [← heq]
              exact hE r hr.1 hrp
            · rw [hzero r hrp]
              exact mul_nonneg (pow_nonneg hc _) (tupleLikelihood_nonneg q n r hq.1)
          · exact mul_nonneg (pow_nonneg hc _) (tupleLikelihood_nonneg q n r hq.1)
        _ = c^n := by rw [← Finset.mul_sum,sum_tupleLikelihood,hq.2,one_pow,mul_one]
    · have hz : eventProb p n (fun r => E r ∧ idx r = k) = 0 := by
        unfold eventProb
        apply Finset.sum_eq_zero
        intro r _
        split_ifs with hr
        · apply hzero
          intro hp'
          exact h ⟨r,hr.1,hr.2,hp'⟩
        · rfl
      rw [hz]
      positivity
  have hsum : eventProb p n E ≤ ∑ k : T, eventProb p n (fun r => E r ∧ idx r=k) := by
    unfold eventProb
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro r _
    by_cases h : E r
    · rw [ite_eq_left h]
      have hnz : ∀ k ∈ (Finset.univ : Finset T), 0 ≤
          (if E r ∧ idx r=k then tupleLikelihood p n r else 0) := by
        intro k _
        split_ifs
        · exact tupleLikelihood_nonneg p n r hp.1
        · rfl
      have hle := Finset.single_le_sum hnz (Finset.mem_univ (idx r))
      simpa only [h, true_and, and_self, ite_true] using hle
    · rw [ite_eq_right h]
      apply Finset.sum_nonneg
      intro k _
      split_ifs
      · exact tupleLikelihood_nonneg p n r hp.1
      · rfl
  have hsum2 : (∑ k : T, eventProb p n (fun r => E r ∧ idx r=k)) ≤
      ∑ _k : T, c^n := Finset.sum_le_sum (fun k _ => htype k)
  have hcard : Fintype.card T = (n+1)^W.card := by
    change Fintype.card (W → Fin (n+1)) = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have heq : (∑ _k : T, c^n) = (n+1:ℝ)^W.card * c^n := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    push_cast
    rfl
  exact hsum.trans (hsum2.trans_eq heq)

/-- The historical bridging and wrong-competitor event in the actual
fixed-length oriented exact read-law model. -/
def wrongOnHistorical {G : ℕ} (hG : 0<G) (S : Fin G → α) (L n : ℕ)
    (r : Fin n → Fin L → α) : Prop :=
  Feasible (mkGenome hG S) L (Finset.univ.image r) ∧
  ∃ D : Fin G → α, ¬ PopulationReduction.RotEquiv hG D S ∧
    tupleLikelihood (circularReadPMF (mkGenome hG S) L) n r ≤
      tupleLikelihood (circularReadPMF (mkGenome hG D) L) n r

theorem historical_fixed_length_type_bound {G L n : ℕ} (hG : 0<G)
    (hL : 2≤L) (hLG : L≤G) (hn : 0<n) (S : Fin G → α) :
    eventProb (circularReadPMF (mkGenome hG S) L) n (wrongOnHistorical hG S L n) ≤
      (n+1:ℝ)^(support (L:=L) hG S).card * (1-1/(G:ℝ))^n := by
  classical
  let p := circularReadPMF (mkGenome hG S) L
  let W := support (L:=L) hG S
  have hp := circularReadPMF_isPmf (mkGenome hG S) L
  have hsupp : ∀ e, e ∈ W ↔ 0 < p e := by
    intro e
    have hh := (readMass_support (mkGenome hG S) L).1 e
    change _ ↔ 0 < circularReadPMF (mkGenome hG S) L e
    rw [← readMass_eq_circularReadPMF]
    exact hh.trans (by exact_mod_cast (Iff.rfl : (0:ℚ)<readMass (mkGenome hG S) L e ↔ _))
  have hc : 0 ≤ (1-1/(G:ℝ)) := by
    have hGR : (1:ℝ) ≤ G := by exact_mod_cast (show 1≤G by omega)
    have hpos : (0:ℝ)<G := by positivity
    linarith [(div_le_iff₀ hpos).mpr (by simpa using hGR : (1:ℝ) ≤ 1*G)]
  apply event_type_bound L n hn p hp W hsupp _ _ hc
  intro r he hr
  obtain ⟨hf,D,hne,hcomp⟩ := he
  let q := circularReadPMF (mkGenome hG D) L
  have hq := circularReadPMF_isPmf (mkGenome hG D) L
  have hp' : 0 < tupleLikelihood p n r := Finset.prod_pos (fun i _ => hr i)
  have hq' : 0 < tupleLikelihood q n r := hp'.trans_le hcomp
  have hqpos : ∀ i, 0 < q (r i) := by
    intro i
    by_contra! hh
    have hz := le_antisymm hh (hq.1 (r i))
    unfold tupleLikelihood at hq'
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz] at hq'
    exact (lt_irrefl 0) hq'
  have hsubS : Finset.univ.image r ⊆ support hG S := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact (hsupp _).mpr (hr i)
  have hsubD : Finset.univ.image r ⊆ support hG D := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    apply ((readMass_support (mkGenome hG D) L).1 _).mpr
    have hh := hqpos i
    change 0 < circularReadPMF (mkGenome hG D) L (r i) at hh
    rw [← readMass_eq_circularReadPMF] at hh
    exact_mod_cast hh
  have hmass := wrong_candidate_observed_mass_le hG S D (Finset.univ.image r)
    hL hLG hf hsubS hsubD hne
  have hmassR : (∑ e ∈ Finset.univ.image r, q e) ≤ (1-1/(G:ℝ)) := by
    dsimp [q]
    simp_rw [← readMass_eq_circularReadPMF]
    have hcst := (Rat.cast_le (K := ℝ)).mpr hmass
    push_cast at hcst
    exact hcst
  exact hcomp.trans (observed_mass_product_bound L n hn r q hq _ hc hmassR hqpos)

#print axioms event_type_bound
#print axioms historical_fixed_length_type_bound
end AssemblyP1.ConceptualTypeBound
