import AssemblyP1.CountTupleFibre
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Uniform local lower bound for multinomial atoms within a square-root
window of their positive mean counts. This is a finite bound, not an
appeal to a multivariate local limit theorem. -/
namespace AssemblyP1.MultinomialLocalLower
open CountTupleFibre FiniteReadRecovery
open scoped Classical BigOperators

theorem log_factorial_upper (n : ℕ) (hn : 0<n) :
    Real.log (n.factorial:ℝ) ≤
      (n:ℝ)*Real.log n-n+Real.log n/2+1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  change Stirling.stirlingSeq  (k+1) ≤ Stirling.stirlingSeq 1 at h
  have hpos : 0 < Stirling.stirlingSeq (k+1) :=
    (Real.sqrt_pos.mpr Real.pi_pos).trans_le (Stirling.sqrt_pi_le_stirlingSeq (by omega))
  have hlog := Real.log_le_log hpos h
  rw [Stirling.log_stirlingSeq_formula,Stirling.stirlingSeq_one,
    Real.log_div (Real.exp_ne_zero _) (by positivity),Real.log_exp,
    Real.log_sqrt (by norm_num : (0:ℝ)≤2),Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity),
    Real.log_div (by positivity) (Real.exp_ne_zero _),Real.log_exp] at hlog
  push_cast at hlog ⊢
  linarith

variable {E : Type} [Fintype E] [DecidableEq E]

noncomputable def typeMass (s : Finset E) (p : E → ℝ) (n : ℕ) (x : E → ℕ) : ℝ :=
  ((n.factorial:ℝ)/(∏ e ∈ s, ((x e).factorial:ℝ))) *
    ∏ e ∈ s, p e ^ x e

noncomputable def lowerConstant (s : Finset E) (p : E → ℝ) (K : ℝ) : ℝ :=
  Real.log (2*Real.pi)/2 - s.card - K^2 * ∑ e ∈ s, 1/p e

omit [Fintype E] [DecidableEq E] in
/-- A uniform lower bound for the probability of any central type.
All coordinates in s have positive truth mass and positive counts. -/
theorem typeMass_lower (s : Finset E) (p : E → ℝ) (n : ℕ) (x : E → ℕ) (K : ℝ)
    (hn : 0<n) (hK : 0≤K) (hp : ∀ e ∈ s, 0<p e) (hp1 : ∑ e ∈ s,p e=1)
    (hx : ∀ e ∈ s, 0<x e) (hxsum : ∑ e ∈ s,x e=n)
    (hclose : ∀ e ∈ s, |(x e:ℝ)-(n:ℝ)*p e| ≤ K*Real.sqrt n) :
    Real.exp (lowerConstant s p K)*(n:ℝ)^((1-(s.card:ℝ))/2) ≤ typeMass s p n x := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hxR : ∀ e ∈ s, 0 < (x e:ℝ) := fun e he => by exact_mod_cast hx e he
  have hsumR : ∑ e ∈ s, (x e:ℝ) = n := by exact_mod_cast hxsum
  have hfactorPos : 0 < ∏ e ∈ s, ((x e).factorial:ℝ) :=
    Finset.prod_pos (fun e _ => by positivity)
  have hprodPos : 0 < ∏ e ∈ s,p e ^ x e :=
    Finset.prod_pos (fun e he => pow_pos (hp e he) _)
  have hmassPos : 0 < typeMass s p n x := by
    unfold typeMass
    positivity
  have hlogMass : Real.log (typeMass s p n x) =
      Real.log (n.factorial:ℝ) - ∑ e ∈ s,Real.log ((x e).factorial:ℝ) +
        ∑ e ∈ s,(x e:ℝ)*Real.log (p e) := by
    unfold typeMass
    rw [Real.log_mul (ne_of_gt (div_pos (by positivity) hfactorPos)) hprodPos.ne',
      Real.log_div (by positivity) hfactorPos.ne',
      Real.log_prod (fun e _ => by positivity),Real.log_prod (fun e he => pow_ne_zero _ (hp e he).ne')]
    simp_rw [Real.log_pow]
  have hlogBound := Finset.sum_le_sum (fun e he => log_factorial_upper (x e) (hx e he))
  have hlogn : ∀ e ∈ s, Real.log (x e:ℝ) ≤ Real.log n := by
    intro e he
    apply Real.log_le_log (hxR e he)
    exact_mod_cast (Finset.single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) he).trans_eq hxsum
  have hlogSum : ∑ e ∈ s,Real.log (x e:ℝ) ≤ (s.card:ℝ)*Real.log n := by
    calc
      _ ≤ ∑ _e ∈ s,Real.log n := Finset.sum_le_sum hlogn
      _ = _ := by simp [nsmul_eq_mul]
  have hdivBound : ∑ e ∈ s, (x e:ℝ)*Real.log ((x e:ℝ)/((n:ℝ)*p e)) ≤
      K^2*∑ e ∈ s,1/p e := by
    have hpoint (e : E) (he : e ∈ s) :
        (x e:ℝ)*Real.log ((x e:ℝ)/((n:ℝ)*p e)) ≤
          (x e:ℝ)-(n:ℝ)*p e+K^2/p e := by
      have hnp : 0 < (n:ℝ)*p e := mul_pos hnR (hp e he)
      have hl := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (hxR e he) hnp)) (hxR e he).le
      have hs : ((x e:ℝ)-(n:ℝ)*p e)^2 ≤ K^2*n := by
        have hh := hclose e he
        have hsq := sq_le_sq₀ (abs_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _)) |>.mpr hh
        rw [sq_abs,mul_pow,Real.sq_sqrt hnR.le] at hsq
        exact hsq
      have heq : (x e:ℝ)*((x e:ℝ)/((n:ℝ)*p e)-1) =
          (x e:ℝ)-(n:ℝ)*p e+((x e:ℝ)-(n:ℝ)*p e)^2/((n:ℝ)*p e) := by
        field_simp [hnR.ne', (hp e he).ne']
        ring
      rw [heq] at hl
      apply hl.trans
      apply add_le_add_right
      apply (div_le_iff₀ hnp).mpr
      have hpne := (hp e he).ne'
      calc
        _ ≤ K^2*(n:ℝ) := hs
        _ = _ := by field_simp [hpne]
    have h := Finset.sum_le_sum hpoint
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      hsumR,hp1,mul_one,sub_self,zero_add] at h
    have heq : ∑ e ∈ s,K^2/p e = K^2*∑ e ∈ s,1/p e := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    rwa [heq] at h
  have hdivEq :
      ∑ e ∈ s,(x e:ℝ)*Real.log ((x e:ℝ)/((n:ℝ)*p e)) =
        (∑ e ∈ s,(x e:ℝ)*Real.log (x e:ℝ)) -
        (n:ℝ)*Real.log n - ∑ e ∈ s,(x e:ℝ)*Real.log (p e) := by
    calc
      _ = ∑ e ∈ s, ((x e:ℝ)*Real.log (x e:ℝ) -
          (x e:ℝ)*Real.log n - (x e:ℝ)*Real.log (p e)) := by
        apply Finset.sum_congr rfl
        intro e he
        rw [Real.log_div (hxR e he).ne' (mul_ne_zero hnR.ne' (hp e he).ne'),
          Real.log_mul hnR.ne' (hp e he).ne']
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,hsumR]
  rw [hdivEq] at hdivBound
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,hsumR,
    Finset.sum_const, nsmul_eq_mul,mul_one] at hlogBound
  have hstir := Stirling.le_log_factorial_stirling hn.ne'
  have hlogLower : lowerConstant s p K + (1-(s.card:ℝ))/2*Real.log n ≤
      Real.log (typeMass s p n x) := by
    rw [hlogMass]
    unfold lowerConstant
    linarith only [hlogBound,hstir,hdivBound,hlogSum]
  have h := Real.exp_le_exp.mpr hlogLower
  rw [Real.exp_add,Real.exp_log hmassPos] at h
  rw [Real.rpow_def_of_pos hnR,mul_comm (Real.log (n:ℝ))]
  exact h

/-- Count event mass on a finite positive support. -/
theorem count_event_probability_on (s : Finset E) (p : E → ℝ) (n : ℕ) (x : E → ℕ)
    (hsum : ∑ e ∈ s,x e=n) (hz : ∀ e ∉ s,x e=0) :
    eventProb p n (fun r => ∀ e,count r e=x e) = typeMass s p n x := by
  have hsum' : ∑ e,x e=n := by
    rw [← hsum]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun e _ he => hz e he)
  rw [count_event_probability p n x hsum']
  unfold typeMass
  have hf : ∏ e, ((x e).factorial:ℝ) = ∏ e ∈ s, ((x e).factorial:ℝ) := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro e _ he
    simp [hz e he]
  have hg : ∏ e, p e^x e = ∏ e ∈ s,p e^x e := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro e _ he
    simp [hz e he]
  rw [hf,hg]

#print axioms typeMass_lower
#print axioms count_event_probability_on
end AssemblyP1.MultinomialLocalLower
