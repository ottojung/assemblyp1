import AssemblyP1.UnrestrictedFlowSupremum

/-! An observed-only real balanced law satisfying the potential certificate
is the unique maximizing balanced law, not merely one maximizer. -/
namespace AssemblyP1.StrictFlowCertificate
open SourceFaithfulIs ExactReadLikelihood OrientedRigidity
open RationalBalancedDensity UnrestrictedFlowSupremum UnrestrictedLikelihoodStationarity
open scoped BigOperators

variable {α : Type} [DecidableEq α] [Fintype α]

theorem unique_max_of_certificate (L n : ℕ) (t : Fin n → Fin L → α)
    (p : (Fin L → α) → ℝ) (hp : RealBalancedLaw L p)
    (hobs : ∀ i, 0<p (t i))
    (hsupp : ∀ e, observedCount t e=0 → p e=0)
    (φ : (Fin (L-1) → α) → ℝ)
    (hcert : ∀ e, (observedCount t e:ℝ)/p e ≤
      (n:ℝ)-(φ (winSuffix e)-φ (winPrefix e))) :
    ∀ q, RealBalancedLaw L q →
      sampleProduct L n t q ≤ sampleProduct L n t p ∧
      (sampleProduct L n t q = sampleProduct L n t p → q=p) := by
  classical
  intro q hq
  have hc : ∀ e, (∑ i, if t i=e then (1:ℝ) else 0)/p e ≤
      (Fintype.card (Fin n):ℝ)-(φ (winSuffix e)-φ (winPrefix e)) := by
    intro e
    have hh := hcert e
    unfold observedCount at hh
    push_cast at hh
    simpa using hh
  refine ⟨product_le_of_potential_certificate winPrefix winSuffix p q t φ
    hobs hq.1 hq.2.1 hq.2.2 hc,?_⟩
  intro heq
  have hpp : 0<sampleProduct L n t p := Finset.prod_pos (fun i _ => hobs i)
  have hqp : 0<sampleProduct L n t q := heq ▸ hpp
  have hqobs : ∀ i,0<q (t i) := by
    intro i
    by_contra! hn
    have hz := le_antisymm hn (hq.1 (t i))
    unfold sampleProduct at hqp
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz] at hqp
    exact (lt_irrefl 0) hqp
  have hsum : (∑ i,q (t i)/p (t i)) =
      ∑ e,q e*((observedCount t e:ℝ)/p e) := by
    calc
      _ = ∑ i, ∑ e, if t i=e then q e/p e else 0 := by simp
      _ = ∑ e, ∑ i, if t i=e then q e/p e else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        unfold observedCount
        push_cast
        rw [Finset.sum_div,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> ring
  have hscore : (∑ i,q (t i)/p (t i)) ≤ (n:ℝ) := by
    rw [hsum]
    calc
      _ ≤ ∑ e,q e*((n:ℝ)-(φ (winSuffix e)-φ (winPrefix e))) :=
        Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hcert e) (hq.1 e))
      _ = _ := by
        have hz := balanced_potential_cancellation winPrefix winSuffix q φ hq.2.2
        simp only [mul_sub,Finset.sum_sub_distrib] at hz ⊢
        rw [← Finset.sum_mul,hq.2.1,one_mul,hz,sub_zero]
  have hlog := congrArg Real.log heq
  unfold sampleProduct at hlog
  rw [Real.log_prod (fun i _ => (hqobs i).ne'),Real.log_prod (fun i _ => (hobs i).ne')] at hlog
  have hlogsum : (∑ i, Real.log (q (t i)/p (t i))) = 0 := by
    calc
      _ = ∑ i, (Real.log (q (t i)) - Real.log (p (t i))) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Real.log_div (hqobs i).ne' (hobs i).ne'
      _ = 0 := by rw [Finset.sum_sub_distrib,hlog,sub_self]
  have hterm : ∀ i, Real.log (q (t i)/p (t i)) ≤ q (t i)/p (t i)-1 :=
    fun i => Real.log_le_sub_one_of_pos (div_pos (hqobs i) (hobs i))
  have hratio : ∀ i, q (t i)=p (t i) := by
    intro i
    by_contra hn
    have hne : q (t i)/p (t i)≠1 := by
      intro hh
      exact hn ((div_eq_one_iff_eq (hobs i).ne').mp hh)
    have hlt := Finset.sum_lt_sum (fun j _ => hterm j)
      ⟨i,Finset.mem_univ i,Real.log_lt_sub_one_of_pos (div_pos (hqobs i) (hobs i)) hne⟩
    rw [hlogsum,Finset.sum_sub_distrib] at hlt
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hlt
    linarith
  have hle : ∀ e,p e≤q e := by
    intro e
    by_cases hx : 0<observedCount t e
    · obtain ⟨i,hi⟩ := (UnrestrictedPotentialCertificate.observed_pos_iff L n t e).mp hx
      rw [← hi,hratio i]
    · rw [hsupp e (Nat.eq_zero_of_not_pos hx)]
      exact hq.1 e
  have htotal : (∑ e, (q e-p e))=0 := by rw [Finset.sum_sub_distrib,hq.2.1,hp.2.1,sub_self]
  funext e
  have hh := Finset.single_le_sum (f:=fun e => q e-p e)
    (fun i _ => sub_nonneg.mpr (hle i)) (Finset.mem_univ e)
  rw [htotal] at hh
  linarith [hle e]

#print axioms unique_max_of_certificate
end AssemblyP1.StrictFlowCertificate
