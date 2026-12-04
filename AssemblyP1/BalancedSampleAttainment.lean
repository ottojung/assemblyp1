import AssemblyP1.UnrestrictedPotentialCertificate
import AssemblyP1.PopulationGibbs

/-! A balanced observed count vector has a unique maximizing probability
law, its empirical distribution. The unrestricted circular-genome maximum
exists exactly when the empirical support is connected. -/
namespace AssemblyP1.BalancedSampleAttainment
open SourceFaithfulIs ExactReadLikelihood OrientedRigidity PopulationReduction
open UnrestrictedRationalRealization UnrestrictedRationalFlowMax
open UnrestrictedPotentialCertificate PopulationGibbs
open scoped BigOperators

variable {α : Type} [DecidableEq α] [Fintype α]

def empiricalMass (L n : ℕ) (t : Fin n → Fin L → α) (e : Fin L → α) : ℚ :=
  (observedCount t e:ℚ)/n

theorem observedCount_sum (L n : ℕ) (t : Fin n → Fin L → α) :
    (∑ e, observedCount t e) = n := by
  classical
  unfold observedCount
  rw [Finset.sum_comm]
  simp

omit [Fintype α] in
theorem empirical_nonneg (L n : ℕ) (t : Fin n → Fin L → α) (e : Fin L → α) :
    0 ≤ empiricalMass L n t e := by unfold empiricalMass; positivity

theorem empirical_sum (L n : ℕ) (hn : 0<n) (t : Fin n → Fin L → α) :
    (∑ e, empiricalMass L n t e)=1 := by
  unfold empiricalMass
  rw [← Finset.sum_div]
  have hh : (∑ e, (observedCount t e:ℚ))=(n:ℚ) := by exact_mod_cast observedCount_sum L n t
  rw [hh]
  exact div_self (by exact_mod_cast hn.ne')

omit [Fintype α] in
theorem empirical_pos_iff (L n : ℕ) (hn : 0<n) (t : Fin n → Fin L → α)
    (e : Fin L → α) : 0 < empiricalMass L n t e ↔ ∃ i,t i=e := by
  unfold empiricalMass
  rw [div_pos_iff_of_pos_right (by exact_mod_cast hn : (0:ℚ)<n), Nat.cast_pos]
  exact observed_pos_iff L n t e

theorem empirical_balanced (L n : ℕ) (hn : 0<n) (t : Fin n → Fin L → α)
    (hb : CircBalanced winPrefix winSuffix (observedCount t)) :
    BalancedLaw L (empiricalMass L n t) := by
  classical
  refine ⟨empirical_nonneg L n t,empirical_sum L n hn t,?_⟩
  intro v
  have hh := hb v
  unfold eOut eIn at hh
  have hcast : (∑ e ∈ Finset.univ.filter (fun e => winPrefix e=v), (observedCount t e:ℚ)) =
      ∑ e ∈ Finset.univ.filter (fun e => winSuffix e=v), (observedCount t e:ℚ) := by
    exact_mod_cast hh
  rw [← Finset.sum_filter,← Finset.sum_filter]
  unfold empiricalMass
  rw [← Finset.sum_div,← Finset.sum_div,hcast]

/-- The logarithm of the sample product is the count-weighted sum of
the logarithms, with no assumptions on unobserved coordinates. -/
theorem log_sample_product (L n : ℕ) (t : Fin n → Fin L → α)
    (q : (Fin L → α) → ℝ) (hq : ∀ i,0<q (t i)) :
    Real.log (∏ i,q (t i)) =
      ∑ e, (observedCount t e:ℝ)*Real.log (q e) := by
  classical
  rw [Real.log_prod (fun i _ => (hq i).ne')]
  calc
    _ = ∑ i, ∑ e, if t i=e then Real.log (q e) else 0 := by simp
    _ = ∑ e, ∑ i, if t i=e then Real.log (q e) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      unfold observedCount
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp

theorem empirical_isProb (L n : ℕ) (hn : 0<n) (t : Fin n → Fin L → α) :
    IsProb (fun e => (empiricalMass L n t e:ℝ)) := by
  refine ⟨fun e => by dsimp; exact_mod_cast empirical_nonneg L n t e,?_⟩
  dsimp
  exact_mod_cast empirical_sum L n hn t

/-- The empirical distribution uniquely maximizes the product over ALL real
probability laws, whether or not they are balanced or genome-realizable. -/
theorem empirical_product_optimal (L n : ℕ) (hn : 0<n) (t : Fin n → Fin L → α)
    (q : (Fin L → α) → ℝ) (hq : IsProb q) :
    (∏ i,q (t i)) ≤ ∏ i,(empiricalMass L n t (t i):ℝ) := by
  classical
  let p : (Fin L → α) → ℝ := fun e => empiricalMass L n t e
  have hp : IsProb p := empirical_isProb L n hn t
  have hpp : ∀ i,0<p (t i) := by
    intro i
    dsimp [p]
    exact_mod_cast (empirical_pos_iff L n hn t (t i)).mpr ⟨i,rfl⟩
  change (∏ i,q (t i)) ≤ ∏ i,p (t i)
  by_cases hqp : ∀ i,0<q (t i)
  · have hSupp : SuppSub p q := by
      intro e he
      have he' : 0 < empiricalMass L n t e := by dsimp [p] at he; exact_mod_cast he
      obtain ⟨i,hi⟩ := (empirical_pos_iff L n hn t e).mp he'
      exact hi ▸ hqp i
    have hG := popLogLik_le_self' hp hq
    rw [popLogLik_of hSupp,popLogLik_self] at hG
    have hG' : PopLogLikValue p q ≤ PopLogLikValue p p := by exact_mod_cast hG
    have hmul := mul_le_mul_of_nonneg_left hG' (show 0 ≤ (n:ℝ) by positivity)
    have hweighted (r : (Fin L → α) → ℝ) :
        (n:ℝ)*PopLogLikValue p r = ∑ e,(observedCount t e:ℝ)*Real.log (r e) := by
      unfold PopLogLikValue
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      dsimp [p,empiricalMass]
      push_cast
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    rw [hweighted q,hweighted p,← log_sample_product L n t q hqp,
      ← log_sample_product L n t p hpp] at hmul
    exact (Real.log_le_log_iff (Finset.prod_pos (fun i _ => hqp i))
      (Finset.prod_pos (fun i _ => hpp i))).mp hmul
  · push Not at hqp
    obtain ⟨i,hi⟩ := hqp
    have hz := le_antisymm hi (hq.1 (t i))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
    exact Finset.prod_nonneg (fun i _ => (hpp i).le)

theorem empirical_product_tie_iff (L n : ℕ) (hn : 0<n) (t : Fin n → Fin L → α)
    (q : (Fin L → α) → ℝ) (hq : IsProb q) :
    (∏ i,q (t i)) = (∏ i,(empiricalMass L n t (t i):ℝ)) ↔
      q = fun e => (empiricalMass L n t e:ℝ) := by
  classical
  let p : (Fin L → α) → ℝ := fun e => empiricalMass L n t e
  have hp : IsProb p := empirical_isProb L n hn t
  have hpp : ∀ i,0<p (t i) := by
    intro i
    dsimp [p]
    exact_mod_cast (empirical_pos_iff L n hn t (t i)).mpr ⟨i,rfl⟩
  change (∏ i,q (t i)) = (∏ i,p (t i)) ↔ q=p
  constructor
  · intro h
    have hprod : 0 < ∏ i,q (t i) := h ▸ Finset.prod_pos (fun i _ => hpp i)
    have hqp : ∀ i,0<q (t i) := by
      intro i
      by_contra! hneg
      have hz := le_antisymm hneg (hq.1 (t i))
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz] at hprod
      exact (lt_irrefl 0) hprod
    have hSupp : SuppSub p q := by
      intro e he
      have he' : 0 < empiricalMass L n t e := by dsimp [p] at he; exact_mod_cast he
      obtain ⟨i,hi⟩ := (empirical_pos_iff L n hn t e).mp he'
      exact hi ▸ hqp i
    have hlog := congrArg Real.log h
    rw [log_sample_product L n t q hqp,log_sample_product L n t p hpp] at hlog
    have hweighted (r : (Fin L → α) → ℝ) :
        (n:ℝ)*PopLogLikValue p r = ∑ e,(observedCount t e:ℝ)*Real.log (r e) := by
      unfold PopLogLikValue
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      dsimp [p,empiricalMass]
      push_cast
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    rw [← hweighted q,← hweighted p] at hlog
    have heq : PopLogLikValue p q = PopLogLikValue p p :=
      mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0) hlog
    apply (popTie_iff hp hq).mp
    rw [popLogLik_of hSupp,popLogLik_self,heq]
  · rintro rfl
    rfl

def empiricalSupport (L n : ℕ) (t : Fin n → Fin L → α) :
    Finset (Fin L → α) :=
  Finset.univ.filter (fun e => 0 < observedCount t e)

theorem mem_empiricalSupport_iff (L n : ℕ) (hn : 0<n)
    (t : Fin n → Fin L → α) (e : Fin L → α) :
    e ∈ empiricalSupport L n t ↔ 0 < empiricalMass L n t e := by
  classical
  simp only [empiricalSupport,Finset.mem_filter,Finset.mem_univ,true_and,empiricalMass]
  rw [div_pos_iff_of_pos_right (by exact_mod_cast hn : (0:ℚ)<n),Nat.cast_pos]

theorem empiricalSupport_nonempty (L n : ℕ) (hn : 0<n)
    (t : Fin n → Fin L → α) : (empiricalSupport L n t).Nonempty :=
  ⟨t ⟨0,hn⟩,(mem_empiricalSupport_iff L n hn t _).mpr
    ((empirical_pos_iff L n hn t _).mpr ⟨⟨0,hn⟩,rfl⟩)⟩

/-- A genome is a maximizer for a balanced observed count vector iff
its oriented read law is precisely the empirical distribution. -/
theorem balanced_max_iff_empirical (S : Genome α) (L n : ℕ)
    (hL : 1<L) (hn : 0<n) (t : Fin n → Fin L → α)
    (hb : CircBalanced winPrefix winSuffix (observedCount t)) :
    (∀ D : Genome α, iidLikelihood D L n t ≤ iidLikelihood S L n t) ↔
      readMass S L = empiricalMass L n t := by
  classical
  have hprob (D : Genome α) : IsProb (fun e => (readMass D L e:ℝ)) := by
    obtain ⟨h0,hm,_⟩ := readMass_law D L
    refine ⟨fun e => by dsimp; exact_mod_cast h0 e,?_⟩
    dsimp
    exact_mod_cast hm
  have hle (D : Genome α) :
      iidLikelihood D L n t ≤ ∏ i, empiricalMass L n t (t i) := by
    have hh := empirical_product_optimal L n hn t
      (fun e => (readMass D L e:ℝ)) (hprob D)
    unfold iidLikelihood
    exact_mod_cast hh
  constructor
  · intro hm
    have hh := max_over_rational_balanced S L n hL t hm
      (empiricalMass L n t) (empirical_balanced L n hn t hb)
    have heq := le_antisymm (hle S) hh
    have hreal : (∏ i,(readMass S L (t i):ℝ)) =
        ∏ i,(empiricalMass L n t (t i):ℝ) := by
      unfold iidLikelihood at heq
      exact_mod_cast heq
    have hlaw := (empirical_product_tie_iff L n hn t
      (fun e => (readMass S L e:ℝ)) (hprob S)).mp hreal
    funext e
    have hv := congrFun hlaw e
    exact_mod_cast hv
  · intro heq D
    have h := hle D
    rwa [← heq] at h

/-- A finite circular genome attains the unrestricted likelihood maximum
for a nonempty balanced sample exactly when the observed support is
connected on incident vertices. No fixed-length or truth-primitivity
condition is imposed. -/
theorem balanced_attainment_iff_connected (L n : ℕ) (hL : 1<L) (hn : 0<n)
    (t : Fin n → Fin L → α)
    (hb : CircBalanced winPrefix winSuffix (observedCount t)) :
    (∃ S : Genome α, ∀ D : Genome α, iidLikelihood D L n t ≤ iidLikelihood S L n t) ↔
      WeakConn winPrefix winSuffix (empiricalSupport L n t) := by
  classical
  constructor
  · rintro ⟨S,hS⟩
    have h := (balanced_max_iff_empirical S L n hL hn t hb).mp hS
    obtain ⟨hs,_,hc⟩ := readMass_support S L
    have heq : support (L:=L) S.len_pos S.sym = empiricalSupport L n t := by
      ext e
      rw [hs e,h,mem_empiricalSupport_iff L n hn t]
    rw [← heq]
    exact hc
  · intro hc
    let a := t ⟨0,hn⟩ ⟨0,by omega⟩
    let S : Genome α := ⟨1,by decide,fun _ => a⟩
    obtain ⟨h0,hm,hb'⟩ := empirical_balanced L n hn t hb
    obtain ⟨m,hmp,D,hD⟩ := rational_law_realized S.len_pos S.sym hL
      (empiricalMass L n t) h0 hm hb' (empiricalSupport L n t)
      (mem_empiricalSupport_iff L n hn t) (empiricalSupport_nonempty L n hn t) hc
    let G : Genome α := ⟨m,hmp,D⟩
    have hG : readMass G L = empiricalMass L n t := funext hD
    exact ⟨G,(balanced_max_iff_empirical G L n hL hn t hb).mpr hG⟩

/-- Same attainment theorem for the exact unordered multinomial score. -/
theorem balanced_multinomial_attainment_iff_connected (L n : ℕ)
    (hL : 1<L) (hn : 0<n) (t : Fin n → Fin L → α)
    (hb : CircBalanced winPrefix winSuffix (observedCount t)) :
    (∃ S : Genome α, ∀ D : Genome α,
      exactMultinomialLikelihood D L n t ≤ exactMultinomialLikelihood S L n t) ↔
      WeakConn winPrefix winSuffix (empiricalSupport L n t) := by
  have hf : 0 < multinomialFactor L n t := by
    unfold multinomialFactor
    exact div_pos (by exact_mod_cast Nat.factorial_pos n)
      (Finset.prod_pos (fun w _ => by exact_mod_cast Nat.factorial_pos (observedCount t w)))
  rw [← balanced_attainment_iff_connected L n hL hn t hb]
  constructor
  · rintro ⟨S,hS⟩
    exact ⟨S,fun D => le_of_mul_le_mul_left (hS D) hf⟩
  · rintro ⟨S,hS⟩
    exact ⟨S,fun D => mul_le_mul_of_nonneg_left (hS D) hf.le⟩

#print axioms empirical_product_optimal
#print axioms empirical_product_tie_iff
#print axioms balanced_max_iff_empirical
#print axioms balanced_multinomial_attainment_iff_connected
end AssemblyP1.BalancedSampleAttainment
