import AssemblyP1.AAATTCountBound
import AssemblyP1.BalancedSampleAttainment
import AssemblyP1.FiniteCategoricalHoeffding
import AssemblyP1.ResearchStatistics
import AssemblyP1.DNAReadModel
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Sufficient count conditions for the branching-rate sharpness example. -/
namespace AssemblyP1.AAATTSharpness
open SourceFaithfulIs ExactReadLikelihood OrientedRigidity
open AAATTCountBound UnrestrictedPotentialCertificate
open FiniteReadRecovery FiniteReadRecoveryGenome
open scoped Classical BigOperators Topology Asymptotics

private def aa : Vertex := ![0,0]
private def atv : Vertex := ![0,1]
private def tt : Vertex := ![1,1]
private def ta : Vertex := ![1,0]

private def pot (a b c : ℚ) (v : Vertex) : ℚ :=
  if v=atv then a else if v=tt then a+b else if v=ta then a+b+c else 0

private theorem pot_bounds (a b c N : ℚ) (hN : 0≤N)
    (ha : |a|≤N/5) (hb : |b|≤N/5) (hc : |c|≤N/5) (v u : Vertex) :
    pot a b c v - pot a b c u ≤ N := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  unfold pot
  split_ifs <;> linarith

private theorem pot_differences (a b c : ℚ) :
    pot a b c (winSuffix aaa) - pot a b c (winPrefix aaa) = 0 ∧
    pot a b c (winSuffix aat) - pot a b c (winPrefix aat) = a ∧
    pot a b c (winSuffix att) - pot a b c (winPrefix att) = b ∧
    pot a b c (winSuffix tta) - pot a b c (winPrefix tta) = c ∧
    pot a b c (winSuffix taa) - pot a b c (winPrefix taa) = -(a+b+c) := by
  have h1 : winPrefix aaa = aa := by decide
  have h2 : winSuffix aaa = aa := by decide
  have h3 : winPrefix aat = aa := by decide
  have h4 : winSuffix aat = atv := by decide
  have h5 : winPrefix att = atv := by decide
  have h6 : winSuffix att = tt := by decide
  have h7 : winPrefix tta = tt := by decide
  have h8 : winSuffix tta = ta := by decide
  have h9 : winPrefix taa = ta := by decide
  have h10 : winSuffix taa = aa := by decide
  rw [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
  simp [pot,show aa ≠ atv by decide,show aa ≠ tt by decide,show aa ≠ ta by decide,
    show tt ≠ atv by decide,show ta ≠ atv by decide,show ta ≠ tt by decide]


private theorem support_sum (n : ℕ) (r : Fin n → Word)
    (hr : ∀ i, present (r i)) :
    observedCount r aaa + observedCount r aat + observedCount r att +
      observedCount r tta + observedCount r taa = n := by
  have hu : ({aaa,aat,att,tta,taa} : Finset Word) =
      Finset.univ.filter present := by decide
  have hs : ∑ e ∈ ({aaa,aat,att,tta,taa} : Finset Word), observedCount r e = n := by
    apply Eq.trans _ (BalancedSampleAttainment.observedCount_sum 3 n r)
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    have hnp : ¬present e := by
      intro hp
      apply he
      rw [hu]
      simp [hp]
    unfold observedCount
    apply Finset.sum_eq_zero
    intro i _
    have hn : r i ≠ e := fun h => hnp (h ▸ hr i)
    simp [hn]
  have hne : aaa ≠ aat ∧ aaa ≠ att ∧ aaa ≠ tta ∧ aaa ≠ taa ∧
      aat ≠ att ∧ aat ≠ tta ∧ aat ≠ taa ∧ att ≠ tta ∧ att ≠ taa ∧ tta ≠ taa := by decide
  simpa [Finset.sum_insert,Finset.sum_singleton, hne.1,hne.2.1,hne.2.2.1,hne.2.2.2.1,
    hne.2.2.2.2.1,hne.2.2.2.2.2.1,hne.2.2.2.2.2.2.1,
    hne.2.2.2.2.2.2.2.1,hne.2.2.2.2.2.2.2.2.1,hne.2.2.2.2.2.2.2.2.2,
    Nat.add_assoc] using hs

/-- Central loop count and three bounded cycle costs suffice for global
maximum likelihood; the fourth cost is forced by the total count. -/
theorem sufficient_counts (n : ℕ) (r : Fin n → Word)
    (hr : ∀ i, present (r i)) (hloop : 5*observedCount r aaa=n)
    (ha : |(n:ℚ)-5*observedCount r aat| ≤ n/5)
    (hb : |(n:ℚ)-5*observedCount r att| ≤ n/5)
    (hc : |(n:ℚ)-5*observedCount r tta| ≤ n/5) :
    ∀ D : Genome (Fin 4), exactMultinomialLikelihood D 3 n r ≤
      exactMultinomialLikelihood truth 3 n r := by
  let a : ℚ := n-5*observedCount r aat
  let b : ℚ := n-5*observedCount r att
  let c : ℚ := n-5*observedCount r tta
  have hd := pot_differences a b c
  apply (exact_multinomial_max_iff_potential truth 3 n (by decide) r).mpr
  refine ⟨?_,pot a b c,?_,?_⟩
  · intro e he
    have hpres : present e := by
      by_contra hn
      have hz : observedCount r e=0 := by
        unfold observedCount
        apply Finset.sum_eq_zero
        intro i _
        have hne : r i ≠ e := fun h => hn (h ▸ hr i)
        simp [hne]
      omega
    rw [mass_formula,ite_eq_left hpres]
    norm_num
  · intro e he
    have hp : present e := by
      rw [mass_formula] at he
      by_contra hn
      rw [ite_eq_right hn] at he
      linarith
    rw [edgeCost,mass_formula,ite_eq_left hp]
    have hloop' : (5:ℚ)*observedCount r aaa=n := by exact_mod_cast hloop
    have hsum : (observedCount r aaa:ℚ)+observedCount r aat+observedCount r att+
        observedCount r tta+observedCount r taa=n := by exact_mod_cast support_sum n r hr
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · rw [hd.1]; linarith
    · rw [hd.2.1]; dsimp [a]; ring
    · rw [hd.2.2.1]; dsimp [b]; ring
    · rw [hd.2.2.2.1]; dsimp [c]; ring
    · rw [hd.2.2.2.2]; dsimp [a,b,c]; linarith
  · intro e _
    exact pot_bounds a b c n (by positivity) ha hb hc _ _

/-- Central binomial mass on the divisible subsequence. -/
noncomputable def centralMass (k : ℕ) : ℝ :=
  ((5*k).choose k : ℝ)*(1/5)^k*(4/5)^(4*k)

theorem centralMass_identity (k : ℕ) (hk : 0<k) :
    Real.sqrt (k:ℝ) * centralMass k =
      Real.sqrt (5/8) *
        (Stirling.stirlingSeq (5*k) /
          (Stirling.stirlingSeq k * Stirling.stirlingSeq (4*k))) := by
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have he := Real.exp_pos 1
  have hc : ((5*k).choose k:ℝ)*(k.factorial:ℝ)*((4*k).factorial:ℝ) =
      ((5*k).factorial:ℝ) := by
    exact_mod_cast (show (5*k).choose k*k.factorial*(4*k).factorial=(5*k).factorial from by
      have h := Nat.choose_mul_factorial_mul_factorial (show k≤5*k by omega)
      rwa [show 5*k-k=4*k by omega] at h)
  have hc' : ((5*k).choose k:ℝ) =
      ((5*k).factorial:ℝ)/((k.factorial:ℝ)*((4*k).factorial:ℝ)) := by
    apply (eq_div_iff (by positivity)).2
    linarith only [hc]
  unfold centralMass Stirling.stirlingSeq
  rw [hc']
  push_cast
  have h5 : (5*(k:ℝ)/Real.exp 1) = 5*((k:ℝ)/Real.exp 1) := by ring
  have h4 : (4*(k:ℝ)/Real.exp 1) = 4*((k:ℝ)/Real.exp 1) := by ring
  rw [h5,h4,mul_pow,mul_pow,show 5*k=k+4*k by omega,pow_add (5:ℝ),
    pow_add ((k:ℝ)/Real.exp 1)]
  have hs10 : Real.sqrt (2*(5*(k:ℝ))) = Real.sqrt 10 * Real.sqrt k := by
    rw [show 2*(5*(k:ℝ))=10*k by ring,Real.sqrt_mul (by norm_num)]
  have hs8 : Real.sqrt (2*(4*(k:ℝ))) = Real.sqrt 8 * Real.sqrt k := by
    rw [show 2*(4*(k:ℝ))=8*k by ring,Real.sqrt_mul (by norm_num)]
  have hs2 : Real.sqrt (2*(k:ℝ)) = Real.sqrt 2 * Real.sqrt k :=
    Real.sqrt_mul (by norm_num) _
  rw [hs10,hs8,hs2]
  have hroot : Real.sqrt (5/8) * Real.sqrt 2 * Real.sqrt 8 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤5/8),← Real.sqrt_mul (by norm_num : (0:ℝ)≤5/8*2)]
    congr 1
    norm_num
  rw [div_pow,div_pow]
  field_simp
  simpa only [one_pow,one_mul] using hroot.symm

open Filter

private theorem mul_tendsto (a : ℕ) (ha : 0<a) :
    Tendsto (fun k : ℕ => a*k) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with k hk
  exact hk.trans (by simpa using Nat.le_mul_of_pos_left k ha)

theorem centralMass_scaled_limit :
    Tendsto (fun k : ℕ => Real.sqrt (k:ℝ)*centralMass k) atTop
      (𝓝 (Real.sqrt (5/8) / Real.sqrt Real.pi)) := by
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h4 := h.comp (mul_tendsto 4 (by decide))
  have h5 := h.comp (mul_tendsto 5 (by decide))
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  have ht := (h5.div (h.mul h4) (mul_ne_zero hp.ne' hp.ne')).const_mul
    (Real.sqrt (5/8))
  have he : Real.sqrt (5/8) * (Real.sqrt Real.pi /
      (Real.sqrt Real.pi * Real.sqrt Real.pi)) =
      Real.sqrt (5/8) / Real.sqrt Real.pi := by field_simp
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  exact (centralMass_identity k hk).symm

open FiniteCategoricalHoeffding UnrestrictedNonbranchingML

private noncomputable abbrev p := circularReadPMF truth 3

private theorem pword (w : Word) (hw : present w) : p w=1/5 := by
  change circularReadPMF truth 3 w = _
  rw [← readMass_eq_circularReadPMF,mass_formula,ite_eq_left hw]
  norm_num

private def indicator (w e : Word) : ℝ := if e=w then 1 else 0

private theorem indicator_sum (n : ℕ) (r : Fin n → Word) (w : Word) :
    (∑ i, indicator w (r i)) = observedCount r w := by
  unfold indicator observedCount
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> norm_num

private theorem tail_bounds (n : ℕ) (w : Word) (hw : present w) :
    eventProb p n (fun r => (n:ℝ)/25 ≤ (observedCount r w:ℝ)-n/5)
      ≤ Real.exp (-(2:ℝ)*n/625) ∧
    eventProb p n (fun r => (n:ℝ)/25 ≤ (n:ℝ)/5-observedCount r w)
      ≤ Real.exp (-(2:ℝ)*n/625) := by
  let X : Word → ℝ := fun e => indicator w e - 1/5
  let Y : Word → ℝ := fun e => 1/5 - indicator w e
  have hp := circularReadPMF_isPmf truth 3
  have hI : ∀ e, 0 ≤ indicator w e ∧ indicator w e ≤ 1 := by
    intro e
    unfold indicator
    split_ifs <;> norm_num
  have hmean : ∑ e, p e * indicator w e = 1/5 := by
    simp [indicator,mul_ite,pword w hw]
  have hX : ∀ e, -(1:ℝ)/5 ≤ X e ∧ X e ≤ -(1:ℝ)/5+1 := by
    intro e
    dsimp [X]
    constructor <;> linarith [(hI e).1,(hI e).2]
  have hY : ∀ e, -(4:ℝ)/5 ≤ Y e ∧ Y e ≤ -(4:ℝ)/5+1 := by
    intro e
    dsimp [Y]
    constructor <;> linarith [(hI e).1,(hI e).2]
  have hXm : ∑ e, p e * X e = 0 := by
    simp only [X,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp.2,one_mul,hmean]
    ring
  have hYm : ∑ e, p e * Y e = 0 := by
    simp only [Y,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp.2,one_mul,hmean]
    ring
  have hXb := eventProb_sum_ge p X hp (-1/5) hX hXm n (1/25) (by norm_num)
  have hYb := eventProb_sum_ge p Y hp (-4/5) hY hYm n (1/25) (by norm_num)
  have he : -2 * (n:ℝ)*(1/25)^2 = -(2:ℝ)*n/625 := by ring
  rw [he] at hXb hYb
  constructor
  · apply le_trans (prob_mono p hp n _ _ (fun r hr => ?_)) hXb
    simp only [X,Finset.sum_sub_distrib,indicator_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  · apply le_trans (prob_mono p hp n _ _ (fun r hr => ?_)) hYb
    simp only [Y,Finset.sum_sub_distrib,indicator_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith

private def cycleWords : Finset Word := {aat,att,tta}

private theorem cycleWords_card : cycleWords.card=3 := by decide

private def bad (n : ℕ) (r : Fin n → Word) : Prop :=
  ∃ w ∈ cycleWords, (n:ℝ)/25 ≤ (observedCount r w:ℝ)-n/5 ∨
    (n:ℝ)/25 ≤ (n:ℝ)/5-observedCount r w

private theorem bad_bound (n : ℕ) :
    eventProb p n (bad n) ≤ 6*Real.exp (-(2:ℝ)*n/625) := by
  classical
  have hp := circularReadPMF_isPmf truth 3
  have hu := prob_union_le_sum p hp n cycleWords
    (fun w r => (n:ℝ)/25 ≤ (observedCount r w:ℝ)-n/5 ∨
    (n:ℝ)/25 ≤ (n:ℝ)/5-observedCount r w)
  have hb : eventProb p n (bad n) ≤ ∑ w ∈ cycleWords,
      eventProb p n (fun r => (n:ℝ)/25 ≤ (observedCount r w:ℝ)-n/5 ∨
        (n:ℝ)/25 ≤ (n:ℝ)/5-observedCount r w) := by
    convert hu using 1
    · unfold eventProb bad
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> rfl
    · apply Finset.sum_congr rfl
      intro w _
      unfold eventProb
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> rfl
  apply le_trans hb
  calc
    _ ≤ ∑ _w ∈ cycleWords, 2*Real.exp (-(2:ℝ)*n/625) := by
      apply Finset.sum_le_sum
      intro w hw
      have hpw : present w := by
        have hh : ∀ w ∈ cycleWords, present w := by decide
        exact hh w hw
      obtain ⟨h1,h2⟩ := tail_bounds n w hpw
      have hsum : eventProb p n (fun r => (n:ℝ)/25 ≤ (observedCount r w:ℝ)-n/5 ∨
          (n:ℝ)/25 ≤ (n:ℝ)/5-observedCount r w) ≤
          eventProb p n (fun r => (n:ℝ)/25 ≤ (observedCount r w:ℝ)-n/5) +
          eventProb p n (fun r => (n:ℝ)/25 ≤ (n:ℝ)/5-observedCount r w) := by
        unfold eventProb
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro r _
        have hn := tupleLikelihood_nonneg p n r hp.1
        by_cases hA : (n:ℝ)/25 ≤ (observedCount r w:ℝ)-n/5 <;>
          by_cases hB : (n:ℝ)/25 ≤ (n:ℝ)/5-observedCount r w <;>
          simp [hA,hB,hn]
      linarith
    _ = _ := by simp [cycleWords_card]; ring

private theorem zero_if_absent (n : ℕ) (r : Fin n → Word)
    (h : ¬∀ i, present (r i)) : tupleLikelihood p n r = 0 := by
  push Not at h
  obtain ⟨i,hi⟩ := h
  unfold tupleLikelihood
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  change circularReadPMF truth 3 (r i) = 0
  rw [← readMass_eq_circularReadPMF,mass_formula,ite_eq_right hi]
  norm_num

theorem success_lower_central_minus_tail (n : ℕ) :
    eventProb p n (fun r => 5*observedCount r aaa=n) ≤
      UnrestrictedBranchingRate.successProb truth 3 n +
        6*Real.exp (-(2:ℝ)*n/625) := by
  have hp := circularReadPMF_isPmf truth 3
  have hb := bad_bound n
  refine le_trans (b := UnrestrictedBranchingRate.successProb truth 3 n + eventProb p n (bad n)) ?_ (by linarith)
  unfold UnrestrictedBranchingRate.successProb eventProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  by_cases hloop : 5*observedCount r aaa=n
  · by_cases hbad : bad n r
    · simp only [hloop,ite_true,hbad]
      split_ifs <;> linarith [tupleLikelihood_nonneg p n r hp.1]
    · by_cases hpres : ∀ i, present (r i)
      · have hcost (w : Word) (hw : w ∈ cycleWords) :
            |(n:ℚ)-5*observedCount r w| ≤ n/5 := by
          have hh : ¬ ((n:ℝ)/25 ≤ (observedCount r w:ℝ)-n/5 ∨
              (n:ℝ)/25 ≤ (n:ℝ)/5-observedCount r w) :=
            fun h => hbad ⟨w,hw,h⟩
          have hh1 := not_le.mp (fun h => hh (Or.inl h))
          have hh2 := not_le.mp (fun h => hh (Or.inr h))
          have hr : |(n:ℝ)-5*observedCount r w| ≤ n/5 := by
            apply abs_le.mpr
            constructor <;> linarith
          have hcast : ((|(n:ℚ)-5*observedCount r w| : ℚ):ℝ) ≤
              (((n:ℚ)/5 : ℚ):ℝ) := by
            push_cast
            exact hr
          exact_mod_cast hcast
        have hm := sufficient_counts n r hpres hloop
          (hcost aat (by decide)) (hcost att (by decide)) (hcost tta (by decide))
        have hm' : ∀ D : Genome (Fin 4), iidLikelihood D 3 n r ≤
            iidLikelihood truth 3 n r := by
          intro D
          exact (ResearchStatistics.exact_le_iff_iid_le D truth 3 n r).mp (hm D)
        simp [hloop,hbad,hm']
      · simp [zero_if_absent n r hpres]
  · simp only [hloop,ite_false]
    split_ifs <;> linarith [tupleLikelihood_nonneg p n r hp.1]

theorem central_event_eq (k : ℕ) :
    eventProb p (5*k) (fun r => 5*observedCount r aaa=5*k) = centralMass k := by
  rw [count_event_probability,ite_eq_left (dvd_mul_right 5 k)]
  unfold centralMass
  rw [Nat.mul_div_cancel_left k (by decide),show 5*k-k=4*k by omega]

private theorem scaled_tail_limit :
    Tendsto (fun k : ℕ => Real.sqrt (k:ℝ) * (6*Real.exp (-(2:ℝ)*(5*k:ℕ)/625)))
      atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) (2/125) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht6 := ht.const_mul (6:ℝ)
  simp only [mul_zero] at ht6
  refine ht6.congr' ?_
  filter_upwards with k
  change 6*((k:ℝ)^(1/2:ℝ)*Real.exp (-(2/125)*(k:ℝ))) = _
  rw [Real.sqrt_eq_rpow]
  push_cast
  rw [show -(2:ℝ)*(5*k)/625 = -(2/125)*k by ring]
  ring

/-- The branching exponent is attained along the divisible subsequence:
a positive scaled lower bound for the actual global maximizer event. -/
theorem scaled_success_lower :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ k : ℕ in atTop,
      c ≤ Real.sqrt (k:ℝ) * UnrestrictedBranchingRate.successProb truth 3 (5*k) := by
  let A := Real.sqrt (5/8) / Real.sqrt Real.pi
  have hA : 0<A := by dsimp [A]; positivity
  have hc := centralMass_scaled_limit.eventually_const_lt (show A/2 < A by linarith)
  have ht := scaled_tail_limit.eventually_lt_const (show 0 < A/4 by positivity)
  refine ⟨A/4,by positivity,?_⟩
  filter_upwards [hc,ht] with k hk htail
  have h := success_lower_central_minus_tail (5*k)
  rw [central_event_eq k] at h
  have hm := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (k:ℝ))
  rw [mul_add] at hm
  change A/2 < Real.sqrt (k:ℝ)*centralMass k at hk
  linarith

open ResearchStatistics ResearchQuestions DNAReadModel UnrestrictedBranchingRate in
/-- Genome-level sharpness with no fixed concrete string in the statement. -/
theorem exists_branching_sharpness :
    ∃ (S : DNAGenome) (L m : ℕ), 2 ≤ L ∧ L ≤ S.len ∧ 0 < m ∧
      excess S L=1 ∧
      ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ k : ℕ in atTop,
        c ≤ Real.sqrt (k:ℝ) * probability S L (m*k) (fun r =>
          ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r) ∧
        Real.sqrt (k:ℝ) * probability S L (m*k) (fun r =>
          ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r) ≤ C := by
  obtain ⟨c,hc,hl⟩ := scaled_success_lower
  obtain ⟨C,hC,hu⟩ := unrestricted_branching_rate_bound truth 3 (by decide)
    (by rw [aaatt_excess]; decide)
  refine ⟨truth,3,5,by decide,by decide,by decide,aaatt_excess,c,C,hc,hC,?_⟩
  filter_upwards [hl,eventually_gt_atTop (0:ℕ)] with k hk hkpos
  have he : probability truth 3 (5*k) (fun r =>
      ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood truth r) =
      successProb truth 3 (5*k) := by
    change probability truth 3 (5*k) (fun r => ∀ D : DNAGenome,
      exactMultinomialLikelihood D 3 (5*k) r ≤ exactMultinomialLikelihood truth 3 (5*k) r) = _
    rw [probability_congr truth 3 (5*k) _ _
      (fun r => forall_congr' (fun D => exact_le_iff_iid_le D truth 3 (5*k) r))]
    exact probability_eq_eventProb truth 3 (5*k) _
  rw [he]
  refine ⟨hk,?_⟩
  have hb := hu (5*k) (by omega)
  rw [aaatt_excess] at hb
  norm_num at hb
  have hb' : successProb truth 3 (5*k) ≤ C * ((5*k:ℕ):ℝ)^(-(1:ℝ)/2) := by
    push_cast
    convert hb using 2; ring_nf
  have hkr : (0:ℝ)<k := by exact_mod_cast hkpos
  have hroot : Real.sqrt (k:ℝ) * ((5*k:ℕ):ℝ)^(-(1:ℝ)/2) ≤ 1 := by
    push_cast
    rw [show -(1:ℝ)/2 = -(1/2:ℝ) by ring,Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow]
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).2
    simpa using Real.sqrt_le_sqrt (show (k:ℝ)≤5*k by linarith)
  calc
    _ ≤ Real.sqrt (k:ℝ) * (C * ((5*k:ℕ):ℝ)^(-(1:ℝ)/2)) :=
      mul_le_mul_of_nonneg_left hb' (Real.sqrt_nonneg _)
    _ = C * (Real.sqrt (k:ℝ) * ((5*k:ℕ):ℝ)^(-(1:ℝ)/2)) := by ring
    _ ≤ C := by simpa using mul_le_mul_of_nonneg_left hroot hC.le

#print axioms exists_branching_sharpness
#print axioms sufficient_counts
#print axioms centralMass_identity
end AssemblyP1.AAATTSharpness
