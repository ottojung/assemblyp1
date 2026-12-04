import AssemblyP1.FairCoinAtomBound
import AssemblyP1.FiniteProductMass

/-! Quantitative averaging of the masked fair-coin bound. The inverse
count identity follows directly from the binomial theorem. -/
namespace AssemblyP1.BernoulliInverseCount

open Finset FairCoinAtomBound FiniteProductMass
open scoped BigOperators Classical

noncomputable def bern (θ : ℝ) (b : Bool) : ℝ := if b = true then θ else 1-θ

theorem bern_nonneg (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (b : Bool) :
    0 ≤ bern θ b := by cases b <;> simp [bern,h0,sub_nonneg.mpr h1]

theorem bern_sum (θ : ℝ) : ∑ b, bern θ b = 1 := by
  rw [Fintype.sum_bool]; simp [bern]

def countTrue {n : ℕ} (r : Fin n → Bool) : ℕ := maskedCount Finset.univ r

theorem countTrue_le {n : ℕ} (r : Fin n → Bool) : countTrue r ≤ n := by
  unfold countTrue maskedCount
  simpa using Finset.card_le_card (Finset.filter_subset (fun i : Fin n => r i = true) Finset.univ)

theorem bern_weight (θ : ℝ) (n : ℕ) (r : Fin n → Bool) :
    weight (fun _ : Fin n => bern θ) r = θ^(countTrue r) * (1-θ)^(n-countTrue r) := by
  unfold weight bern countTrue maskedCount
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => r i = true)
  rw [Finset.card_univ,Fintype.card_fin] at h
  congr 1
  congr 1
  omega

/-- Exact expectation of an arbitrary function of the count. -/
theorem expect_count (θ : ℝ) (n : ℕ) (F : ℕ → ℝ) :
    (∑ r : Fin n → Bool, weight (fun _ : Fin n => bern θ) r * F (countTrue r)) =
      ∑ k ∈ Finset.range (n+1),
        ((n.choose k : ℝ) * θ^k * (1-θ)^(n-k)) * F k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n → Bool))) (t := Finset.range (n+1))
    (g := countTrue) (fun r _ => Finset.mem_range.mpr (by have := countTrue_le r; omega))]
  apply Finset.sum_congr rfl
  intro k _
  have hinner :
      (∑ r ∈ Finset.univ.filter (fun r : Fin n → Bool => countTrue r = k),
        weight (fun _ : Fin n => bern θ) r * F (countTrue r)) =
      ∑ _r ∈ Finset.univ.filter (fun r : Fin n → Bool => countTrue r = k),
        (θ^k * (1-θ)^(n-k)) * F k := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [bern_weight, (Finset.mem_filter.mp hr).2]
  rw [hinner,Finset.sum_const,nsmul_eq_mul]
  unfold countTrue
  rw [card_maskedCount,Finset.card_univ,Fintype.card_fin,Nat.sub_self,pow_zero,mul_one]
  ring

/-- If K is the count of true bits in n iid Bernoulli(lambda) draws,
then E[1/(K+1)] <= 1/((n+1)lambda). -/
theorem inverse_count_bound (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (n : ℕ) :
    (∑ r : Fin n → Bool, weight (fun _ : Fin n => bern θ) r /
      ((countTrue r:ℝ)+1)) ≤ 1 / (((n:ℝ)+1)*θ) := by
  simp_rw [div_eq_mul_inv]
  rw [expect_count θ n (fun k => ((k:ℝ)+1)⁻¹)]
  rw [← div_eq_mul_inv 1]
  let F : ℕ → ℝ := fun i => θ^i * (1-θ)^((n+1)-i) * ((n+1).choose i:ℝ)
  have ht : 0 < ((n:ℝ)+1)*θ := by positivity
  apply (le_div_iff₀ ht).mpr
  rw [Finset.sum_mul]
  have hterm (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
      ((n.choose k:ℝ)*θ^k*(1-θ)^(n-k)*((k:ℝ)+1)⁻¹) * (((n:ℝ)+1)*θ) =
      F (k+1) := by
    have hch : (n+1).choose (k+1) * (k+1) = n.choose k * (n+1) :=
      (Nat.choose_succ_right_eq (n+1) k).trans (Nat.choose_mul_succ_eq n k).symm
    have hcast : ((n+1).choose (k+1):ℝ)*((k:ℝ)+1) =
        (n.choose k:ℝ)*((n:ℝ)+1) := by exact_mod_cast hch
    have hkpos : 0 < (k:ℝ)+1 := by positivity
    unfold F
    rw [show n+1-(k+1)=n-k by omega, pow_succ]
    have hc : (n.choose k:ℝ)*((n:ℝ)+1)*((k:ℝ)+1)⁻¹ =
        ((n+1).choose (k+1):ℝ) := by
      rw [← div_eq_mul_inv]
      exact (div_eq_iff hkpos.ne').mpr hcast.symm
    calc
      _ = ((n.choose k:ℝ)*((n:ℝ)+1)*((k:ℝ)+1)⁻¹) *
          (θ^k*θ*(1-θ)^(n-k)) := by ring
      _ = _ := by rw [hc]; ring
  rw [Finset.sum_congr rfl (fun k hk => hterm k hk)]
  have hsum : (∑ i ∈ Finset.range (n+2), F i) = 1 := by
    unfold F
    rw [← add_pow, show θ + (1-θ) = 1 by ring, one_pow]
  rw [Finset.sum_range_succ'] at hsum
  have hzero : 0 ≤ F 0 := by unfold F; positivity
  linarith

/-- Weighted finite Cauchy-Schwarz, with weights of total mass one. -/
theorem weighted_sqrt_le {T : Type*} [Fintype T] (w q : T → ℝ)
    (hw : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1) (hq : ∀ r, 0 ≤ q r)
    (B : ℝ) (hB : 0 ≤ B) (hsum : ∑ r, w r*q r ≤ B) :
    (∑ r, w r*Real.sqrt (q r)) ≤ Real.sqrt B := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset T) (fun r => Real.sqrt (w r))
    (fun r => Real.sqrt (w r)*Real.sqrt (q r))
  have hleft : (∑ r, Real.sqrt (w r)*(Real.sqrt (w r)*Real.sqrt (q r))) =
      ∑ r, w r*Real.sqrt (q r) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw r)]
  have hright : (∑ r, (Real.sqrt (w r)*Real.sqrt (q r))^2) = ∑ r, w r*q r := by
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_pow, Real.sq_sqrt (hw r), Real.sq_sqrt (hq r)]
  have hsw : (∑ r, (Real.sqrt (w r))^2) = 1 := by
    calc
      _ = ∑ r, w r := Finset.sum_congr rfl (fun r _ => Real.sq_sqrt (hw r))
      _ = 1 := hw1
  rw [hleft,hsw,hright,one_mul] at hCS
  apply (Real.le_sqrt (Finset.sum_nonneg (fun r _ => mul_nonneg (hw r) (Real.sqrt_nonneg _))) hB).mpr
  exact hCS.trans hsum

/-- Averaging sqrt(2/(K+1)) gives the desired square-root rate directly,
by finite Cauchy-Schwarz and the inverse-count expectation. -/
theorem sqrt_inverse_count_bound (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (n : ℕ) :
    (∑ r : Fin n → Bool, weight (fun _ : Fin n => bern θ) r *
      Real.sqrt (2 / ((countTrue r:ℝ)+1))) ≤
      Real.sqrt (2 / (((n:ℝ)+1)*θ)) := by
  let w : (Fin n → Bool) → ℝ := weight (fun _ : Fin n => bern θ)
  let q : (Fin n → Bool) → ℝ := fun r => 2 / ((countTrue r:ℝ)+1)
  have hw : ∀ r, 0 ≤ w r := weight_nonneg _ (fun _ => bern_nonneg θ hθ.le hθ1)
  have hw1 : ∑ r, w r = 1 := by
    have hh := expect_count θ n (fun _ => 1)
    simp only [mul_one] at hh
    change (∑ r : Fin n → Bool, weight (fun _ : Fin n => bern θ) r) = 1
    rw [hh]
    calc
      _ = ∑ k ∈ Finset.range (n+1), θ^k*(1-θ)^(n-k)*(n.choose k:ℝ) :=
        Finset.sum_congr rfl (fun k _ => by ring)
      _ = _ := by rw [← add_pow,show θ+(1-θ)=1 by ring,one_pow]
  have hq : ∀ r, 0 ≤ q r := by intro r; dsimp [q]; positivity
  have hsum : ∑ r, w r*q r ≤ 2 / (((n:ℝ)+1)*θ) := by
    have hh := inverse_count_bound θ hθ hθ1 n
    have heq : (∑ r, w r*q r) = 2*(∑ r, w r/((countTrue r:ℝ)+1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      dsimp [q]
      ring
    rw [heq]
    change (∑ r, w r/((countTrue r:ℝ)+1)) ≤ _ at hh
    calc
      _ ≤ 2 * (1 / (((n:ℝ)+1)*θ)) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := by ring
  exact weighted_sqrt_le w q hw hw1 hq _ (by positivity) hsum

#print axioms inverse_count_bound
#print axioms sqrt_inverse_count_bound

end AssemblyP1.BernoulliInverseCount
