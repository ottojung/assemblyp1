import AssemblyP1.UnrestrictedBranchingRate
import AssemblyP1.UnrestrictedPotentialCertificate
import AssemblyP1.BernoulliInverseCount
import AssemblyP1.UnrestrictedFlowSupremum
import AssemblyP1.HistoricalSharedEndpoint

/-! The paper's concrete AAATT necessary count identity and binomial
upper bound, in the exact oriented four-letter model. -/
namespace AssemblyP1.AAATTCountBound
open SourceFaithfulIs ExactReadLikelihood OrientedRigidity
open UnrestrictedRationalRealization UnrestrictedBranchingRate
open UnrestrictedPotentialCertificate UnrestrictedFlowSupremum UnrestrictedRationalFlowMax
open FiniteReadRecovery FiniteReadRecoveryGenome
open FiniteProductMass BernoulliInverseCount
open scoped BigOperators Classical Topology Asymptotics

abbrev Word := Fin 3 → Fin 4
abbrev Vertex := Fin 2 → Fin 4
abbrev truth : Genome (Fin 4) := ⟨5,by decide,![0,0,0,1,1]⟩
def aaa : Word := ![0,0,0]
def aat : Word := ![0,0,1]
def att : Word := ![0,1,1]
def tta : Word := ![1,1,0]
def taa : Word := ![1,0,0]

def present (e : Word) : Prop := e=aaa ∨ e=aat ∨ e=att ∨ e=tta ∨ e=taa
instance (e : Word) : Decidable (present e) := by unfold present; infer_instance

/-- AAATT is primitive: its prime length permits only a length-one
proper root, and the word is not constant. -/
theorem truth_primitive : AssemblyP1.PopulationReduction.IsPrimitive truth.sym := by
  rintro ⟨H,hH,U,q,hq,hG,heq⟩
  change H*q=5 at hG
  have hd : H ∣ 5 := ⟨q,hG.symm⟩
  have hcases := (Nat.dvd_prime (show Nat.Prime 5 by decide)).mp hd
  rcases hcases with rfl | rfl
  · have ha := heq (0 : Fin 5)
    have hb := heq (3 : Fin 5)
    have he : (0:Fin 4)=1 := ha.trans (hb.symm)
    contradiction
  · omega

theorem count_formula : ∀ e : Word, readCount truth 3 e = if present e then 1 else 0 := by
  decide

theorem mass_formula (e : Word) : readMass truth 3 e = if present e then 1/5 else 0 := by
  unfold readMass
  rw [count_formula]
  change ((if present e then 1 else 0 : ℕ):ℚ)/5 = _
  split_ifs <;> norm_num

def tangent (e : Word) : ℚ :=
  if e=aaa then 4 else if present e then -1 else 0

theorem tangent_zero_outside (e : Word) (h : readMass truth 3 e=0) : tangent e=0 := by
  rw [mass_formula] at h
  by_cases he : present e
  · simp [he] at h
  · have hne : e≠aaa := fun hh => he (Or.inl hh)
    simp [tangent,he,hne]

def tangentInt (e : Word) : ℤ :=
  if e=aaa then 4 else if present e then -1 else 0

theorem tangent_cast (e : Word) : (tangentInt e:ℚ)=tangent e := by
  unfold tangentInt tangent
  split_ifs <;> norm_num

theorem tangent_sum : (∑ e, tangent e)=0 := by
  have h : (∑ e, tangentInt e)=0 := by decide
  have hq := congrArg (fun x : ℤ => (x:ℚ)) h
  push_cast at hq
  simpa only [tangent_cast] using hq

set_option maxRecDepth 8192 in
theorem tangent_balance : ∀ v : Vertex,
    (∑ e, if winPrefix e=v then tangent e else 0) =
    ∑ e, if winSuffix e=v then tangent e else 0 := by
  have h : ∀ v : Vertex,
      (∑ e, if winPrefix e=v then tangentInt e else 0) =
      ∑ e, if winSuffix e=v then tangentInt e else 0 := by decide
  intro v
  have hq := congrArg (fun x : ℤ => (x:ℚ)) (h v)
  push_cast at hq
  simpa only [apply_ite,Int.cast_zero,tangent_cast] using hq

theorem score_formula (e : Word) (hp : 0<readMass truth 3 e) :
    (tangent e:ℝ)/(readMass truth 3 e:ℝ) =
      25*(if e=aaa then 1 else 0)-5 := by
  have h : present e := by
    by_contra hn
    simp [mass_formula,hn] at hp
  rw [mass_formula,ite_eq_left h]
  unfold tangent
  by_cases he : e=aaa <;> norm_num [he,h]

/-- Whenever the sample has positive probability under AAATT, exact
unrestricted maximality forces precisely one fifth of reads to be AAA. -/
theorem maximality_forces_count (n : ℕ) (t : Fin n → Word)
    (hp : ∀ i,0<readMass truth 3 (t i))
    (hm : ∀ D : Genome (Fin 4), iidLikelihood D 3 n t ≤ iidLikelihood truth 3 n t) :
    5*observedCount t aaa=n := by
  have hs := score_zero_of_unrestricted_ML truth 3 n (by decide) t tangent
    hp hm tangent_zero_outside tangent_sum tangent_balance
  simp_rw [score_formula _ (hp _)] at hs
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hc : (observedCount t aaa:ℝ) = ∑ i, if t i=aaa then (1:ℝ) else 0 := by
    unfold observedCount
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> norm_num
  rw [← hc] at hs
  have h : (5:ℝ)*(observedCount t aaa:ℝ)=n := by linarith
  exact_mod_cast h

theorem strict_competitor_of_count_ne (n : ℕ) (t : Fin n → Word)
    (hp : ∀ i,0<readMass truth 3 (t i)) (hne : 5*observedCount t aaa≠n) :
    ∃ D : Genome (Fin 4), exactMultinomialLikelihood truth 3 n t <
      exactMultinomialLikelihood D 3 n t := by
  by_contra! h
  apply hne
  apply maximality_forces_count n t hp
  intro D
  exact le_of_mul_le_mul_left (h D) (multinomialFactor_pos 3 n t)

theorem pmf_aaa : circularReadPMF truth 3 aaa = 1/5 := by
  rw [← readMass_eq_circularReadPMF,mass_formula]
  norm_num [present]

def mark (e : Word) : Bool := decide (e=aaa)

theorem mark_count (n : ℕ) (r : Fin n → Word) :
    countTrue (fun i => mark (r i)) = observedCount r aaa := by
  classical
  unfold countTrue FairCoinAtomBound.maskedCount observedCount mark
  rw [← Finset.sum_filter]
  simp only [decide_eq_true_eq,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem mark_push (n : ℕ) :
    push (fun _ : Fin n => circularReadPMF truth 3) (fun _ => mark) =
      fun _ => bern (1/5) := by
  classical
  funext i b
  cases b
  · have h := (circularReadPMF_isPmf truth 3).2
    have heq : (∑ e : Word, if mark e=false then circularReadPMF truth 3 e else 0) +
        circularReadPMF truth 3 aaa = 1 := by
      rw [← h]
      calc
        _ = ∑ e : Word, ((if mark e=false then circularReadPMF truth 3 e else 0) +
            (if e=aaa then circularReadPMF truth 3 e else 0)) := by
          rw [Finset.sum_add_distrib]
          simp
        _ = _ := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : e=aaa <;> simp [mark,he]
    rw [pmf_aaa] at heq
    unfold push bern
    simp only [Bool.false_eq_true,ite_false]
    linarith
  · unfold push bern
    simp only [mark,decide_eq_true_eq,ite_true]
    simp [pmf_aaa]

theorem count_event_probability (n : ℕ) :
    eventProb (circularReadPMF truth 3) n (fun r => 5*observedCount r aaa=n) =
      if 5 ∣ n then (n.choose (n/5):ℝ)*(1/5)^(n/5)*(4/5)^(n-n/5) else 0 := by
  classical
  let F : ℕ → ℝ := fun k => if 5*k=n then 1 else 0
  have hpush := expectation_push (fun _ : Fin n => circularReadPMF truth 3)
    (fun _ => mark) (fun r => F (countTrue r))
  rw [mark_push] at hpush
  rw [expect_count] at hpush
  have hR : (∑ r : Fin n → Word,
      weight (fun _ : Fin n => circularReadPMF truth 3) r * F (countTrue (fun i => mark (r i)))) =
      eventProb (circularReadPMF truth 3) n (fun r => 5*observedCount r aaa=n) := by
    unfold eventProb
    apply Finset.sum_congr rfl
    intro r _
    rw [mark_count]
    unfold F
    by_cases he : 5*observedCount r aaa=n <;> simp [he,weight,tupleLikelihood]
  rw [hR] at hpush
  rw [← hpush]
  by_cases hd : 5 ∣ n
  · rw [ite_eq_left hd]
    have he : 5*(n/5)=n := Nat.mul_div_cancel' hd
    have hmem : n/5 ∈ Finset.range (n+1) := by
      apply Finset.mem_range.mpr
      omega
    rw [Finset.sum_eq_single_of_mem (n/5) hmem]
    · simp [F,he]
      norm_num
    · intro k _ hk
      have hn : 5*k≠n := by omega
      simp [F,hn]
  · rw [ite_eq_right hd]
    apply Finset.sum_eq_zero
    intro k _
    have hn : 5*k≠n := fun he => hd ⟨k,he.symm⟩
    simp [F,hn]

theorem success_le_count_event (n : ℕ) :
    successProb truth 3 n ≤
      eventProb (circularReadPMF truth 3) n (fun r => 5*observedCount r aaa=n) := by
  classical
  unfold successProb eventProb
  apply Finset.sum_le_sum
  intro r _
  by_cases hm : ∀ D : Genome (Fin 4), iidLikelihood D 3 n r ≤ iidLikelihood truth 3 n r
  · have hp := observed_positive_of_max truth 3 n (by decide) r hm
    have he := maximality_forces_count n r hp hm
    simp [hm,he]
  · simp only [hm,ite_false]
    split_ifs
    · exact tupleLikelihood_nonneg _ n r (circularReadPMF_isPmf truth 3).1
    · exact le_rfl

theorem aaatt_binomial_bound (n : ℕ) :
    successProb truth 3 n ≤
      if 5 ∣ n then (n.choose (n/5):ℝ)*(1/5)^(n/5)*(4/5)^(n-n/5) else 0 := by
  rw [← count_event_probability]
  exact success_le_count_event n

theorem aaatt_excess : excess truth 3=1 := by decide

theorem aaatt_rate : (fun n : ℕ => successProb truth 3 n) =O[Filter.atTop]
    (fun n : ℕ => (n:ℝ)^(-(1:ℝ)/2)) := by
  have h := unrestricted_branching_rate truth 3 (by decide) (by rw [aaatt_excess]; decide)
  simpa only [aaatt_excess,Nat.cast_one] using h

theorem aaatt_success_tendsto_zero :
    Filter.Tendsto (fun n : ℕ => successProb truth 3 n) Filter.atTop (nhds 0) := by
  apply UnrestrictedBranchingLimit.unrestricted_branching_success_tendsto_zero
  · decide
  · decide

section Historical

open HistoricalCovers HistoricalSharedEndpoint
def fullSupport : Finset Word := Finset.univ.filter present

theorem fullSupport_card : fullSupport.card=5 := by decide
theorem pmf_support (e : Word) (he : e ∈ fullSupport) :
    circularReadPMF truth 3 e = 1/5 := by
  have hh := (Finset.mem_filter.mp he).2
  rw [← readMass_eq_circularReadPMF,mass_formula,ite_eq_left hh]
  norm_num

local instance (S : Genome (Fin 4)) (L : ℕ) (R : Finset (Fin S.len))
    (e : ℕ) (a b : Fin S.len) : Decidable (BridgesRepeat S L R e a b) := by
  unfold BridgesRepeat
  infer_instance

theorem complete_coverage : HistoricalCovers truth 3 fullSupport := by decide
theorem complete_triples : ∀ (e : Fin 5) (a b c : Fin 5),
    IsTripleOccurrence truth e.val a b c →
    IsTripleRepeatAllBridged truth 3 (MatchStarts truth 3 fullSupport) e.val a b c := by decide

theorem complete_short : ∀ (e : Fin 5) (a b : Fin 5),
    truth.IsRepeat e.val a b → e.val+2≤3 →
    BridgesRepeat truth 3 (MatchStarts truth 3 fullSupport) e.val a b := by decide

theorem complete_long_pairs : ∀ (e : Fin 5) (a b : Fin 5),
    truth.IsRepeat e.val a b → 3<e.val+2 →
    (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by decide

theorem complete_historical : Feasible truth 3 fullSupport := by
  apply feasible_of_certificates truth 3 fullSupport complete_coverage complete_triples complete_short
  intro e f a b c d he hf hel hfl
  rcases complete_long_pairs e a b he hel with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases complete_long_pairs f c d hf hfl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

/-- Exact probability of omitting a specified read type, using the iid
tuple law. -/
theorem missing_probability (n : ℕ) (w : Word) :
    eventProb (circularReadPMF truth 3) n (fun r => ∀ i,r i≠w) =
      (1-circularReadPMF truth 3 w)^n := by
  classical
  let p := circularReadPMF truth 3
  let q : Word → ℝ := fun e => if e=w then 0 else p e
  have hsum : ∑ e,q e = 1-p w := by
    have h : (∑ e,q e)+p w=1 := by
      rw [← (circularReadPMF_isPmf truth 3).2]
      change (∑ e,q e)+p w=∑ e,p e
      calc
        _ = ∑ e, (q e + if e=w then p w else 0) := by
          rw [Finset.sum_add_distrib]
          simp
        _ = _ := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : e=w <;> simp [q,he]
    linarith
  change _ = (1-p w)^n
  rw [← hsum,← sum_tupleLikelihood q n]
  unfold eventProb
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : ∀ i,r i≠w
  · rw [ite_eq_left h]
    unfold tupleLikelihood
    apply Finset.prod_congr rfl
    intro i _
    simp [q,h i,p]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    unfold tupleLikelihood
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [q,hi]

theorem not_complete_and_feasible_probability_bound (n : ℕ) :
    eventProb (circularReadPMF truth 3) n
      (fun r => ¬ (Finset.univ.image r=fullSupport ∧ Feasible truth 3 (Finset.univ.image r))) ≤ 5*(4/5)^n := by
  classical
  let p := circularReadPMF truth 3
  have hp := circularReadPMF_isPmf truth 3
  have h := UnrestrictedNonbranchingML.prob_union_le_sum p hp n fullSupport
    (fun w r => ∀ i,r i≠w)
  have hbound : (∑ w ∈ fullSupport, eventProb p n (fun r => ∀ i,r i≠w)) =
      5*(4/5)^n := by
    have hterm : ∀ w ∈ fullSupport, eventProb p n (fun r => ∀ i,r i≠w) =
        (4/5:ℝ)^n := by
      intro w hw
      dsimp [p]
      rw [missing_probability,pmf_support w hw]
      norm_num
    rw [Finset.sum_congr rfl hterm]
    simp [fullSupport_card,nsmul_eq_mul]
  have hbound' : (∑ w ∈ fullSupport, @eventProb Word _ p n
      (fun r => ∀ i,r i≠w) (fun r => Classical.propDecidable _)) = 5*(4/5)^n := by
    rw [← hbound]
    apply Finset.sum_congr rfl
    intro w _
    congr 1
  have h' : eventProb p n (fun r => ∃ w ∈ fullSupport, ∀ i,r i≠w) ≤ 5*(4/5)^n := by
    have hh := h.trans (le_of_eq hbound')
    convert hh using 1
    congr 1
  apply le_trans _ h'
  unfold eventProb
  apply Finset.sum_le_sum
  intro r _
  by_cases hm : ∃ w ∈ fullSupport, ∀ i,r i≠w
  · simp only [hm,ite_true]
    split_ifs
    · exact tupleLikelihood_nonneg p n r hp.1
    · exact le_rfl
  · simp only [hm,ite_false]
    by_cases hpos : ∀ i,p (r i)>0
    · have heq : Finset.univ.image r=fullSupport := by
        ext w
        constructor
        · intro hw
          obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hw
          have hi' := hpos i
          rw [hi] at hi'
          have hh : 0<readMass truth 3 w := by
            dsimp [p] at hi'
            rw [← readMass_eq_circularReadPMF] at hi'
            exact_mod_cast hi'
          rw [mass_formula] at hh
          by_cases hw' : present w
          · simp [fullSupport,hw']
          · simp [hw'] at hh
        · intro hw
          have hex : ∃ i,r i=w := by
            by_contra! hn
            exact hm ⟨w,hw,hn⟩
          obtain ⟨i,hi⟩ := hex
          exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
      simp [heq,complete_historical]
    · push Not at hpos
      obtain ⟨i,hi⟩ := hpos
      have hz : p (r i)=0 := le_antisymm hi (hp.1 _)
      have hprod : tupleLikelihood p n r=0 := by
        unfold tupleLikelihood
        exact Finset.prod_eq_zero (Finset.mem_univ i) hz
      change tupleLikelihood (circularReadPMF truth 3) n r=0 at hprod
      simp [hprod]

theorem complete_and_historical_success_tendsto_one :
    Filter.Tendsto (fun n : ℕ => eventProb (circularReadPMF truth 3) n
      (fun r => Finset.univ.image r=fullSupport ∧ Feasible truth 3 (Finset.univ.image r))) Filter.atTop (nhds 1) := by
  classical
  let p := circularReadPMF truth 3
  have hp := circularReadPMF_isPmf truth 3
  have hcompl (n : ℕ) :
      eventProb p n (fun r => Finset.univ.image r=fullSupport ∧ Feasible truth 3 (Finset.univ.image r)) =
        1 - eventProb p n (fun r => ¬ (Finset.univ.image r=fullSupport ∧ Feasible truth 3 (Finset.univ.image r))) := by
    have hsum : eventProb p n (fun r => Finset.univ.image r=fullSupport ∧ Feasible truth 3 (Finset.univ.image r)) +
        eventProb p n (fun r => ¬ (Finset.univ.image r=fullSupport ∧ Feasible truth 3 (Finset.univ.image r))) = 1 := by
      rw [← eventProb_univ p n hp]
      unfold eventProb
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : Finset.univ.image r=fullSupport ∧ Feasible truth 3 (Finset.univ.image r) <;> simp [h,complete_historical]
    linarith
  have hlim : Filter.Tendsto (fun n : ℕ => eventProb p n
      (fun r => ¬ (Finset.univ.image r=fullSupport ∧ Feasible truth 3 (Finset.univ.image r)))) Filter.atTop (nhds 0) := by
    apply squeeze_zero
    · intro n
      unfold eventProb
      apply Finset.sum_nonneg
      intro r _
      split_ifs
      · exact tupleLikelihood_nonneg p n r hp.1
      · exact le_rfl
    · exact not_complete_and_feasible_probability_bound
    · have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤4/5) (by norm_num : (4/5:ℝ)<1)
      simpa using (tendsto_const_nhds.mul hpow : Filter.Tendsto
        (fun n : ℕ => 5*(4/5:ℝ)^n) Filter.atTop (nhds (5*0)))
  change Filter.Tendsto (fun n : ℕ => eventProb p n (fun r => Finset.univ.image r=fullSupport ∧ Feasible truth 3 (Finset.univ.image r))) Filter.atTop (nhds 1)
  have heq : (fun n : ℕ => eventProb p n (fun r => Finset.univ.image r=fullSupport ∧ Feasible truth 3 (Finset.univ.image r))) =
      (fun n : ℕ => 1 - eventProb p n (fun r => ¬ (Finset.univ.image r=fullSupport ∧ Feasible truth 3 (Finset.univ.image r)))) := funext hcompl
  rw [heq]
  simpa using tendsto_const_nhds.sub hlim

#print axioms complete_historical
#print axioms not_complete_and_feasible_probability_bound
#print axioms complete_and_historical_success_tendsto_one
end Historical

#print axioms aaatt_binomial_bound
#print axioms aaatt_rate
#print axioms truth_primitive
#print axioms aaatt_success_tendsto_zero
#print axioms maximality_forces_count
#print axioms strict_competitor_of_count_ne
end AssemblyP1.AAATTCountBound
