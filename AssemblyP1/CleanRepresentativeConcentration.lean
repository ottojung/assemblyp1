import AssemblyP1.EmpiricalDivergence

/-!
# Multiplicity-weighted concentration for the clean #506 estimator

For true chain representatives, the total multiplicity bound is small when
the read length is close to genome length. Summing a variance-sensitive tail
with multiplicity weights avoids a spurious logarithm of genome length.
This module proves the statistical part, independently of the graph lemma
which supplies the representative count sum for actual genomes.
-/
namespace AssemblyP1.CleanRepresentativeConcentration
open Finset FiniteReadRecovery DirectSpectrumRecovery EmpiricalDivergence
open scoped Classical BigOperators
variable {W : Type*} [Fintype W]

/-- A deviation at least a, with a≤p, costs at least a²/(9p) scalar KL.
This follows from the existing square-root gap bound; no external
Bernstein theorem is needed. -/
theorem scalar_gap_of_abs (x p a : ℝ) (hx : 0 ≤ x) (hp : 0 < p)
    (ha : 0 < a) (hap : a ≤ p) (hdev : a ≤ |x-p|) :
    a^2/(9*p) ≤ scalarKL x p := by
  let u := Real.sqrt x
  let v := Real.sqrt p
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 < v := Real.sqrt_pos.2 hp
  have hu2 : u^2 = x := Real.sq_sqrt hx
  have hv2 : v^2 = p := Real.sq_sqrt hp.le
  by_contra! h
  have hgap : (u-v)^2 < a^2/(9*p) :=
    (scalarKL_ge_sqrt_gap x p hx hp.le (fun _ => hp)).trans_lt h
  have hs : (3*v*|u-v|)^2 < a^2 := by
    rw [mul_pow, mul_pow, sq_abs, hv2]
    have ht := (lt_div_iff₀ (show 0<9*p by positivity)).mp hgap
    nlinarith
  have hsmall : 3*v*|u-v| < a :=
    (sq_lt_sq₀ (by positivity) ha.le).mp hs
  have hd : |u-v| ≤ v := by
    by_contra! hbig
    have hm := mul_lt_mul_of_pos_left hbig (show 0<3*v by positivity)
    nlinarith
  have huv : u+v ≤ 3*v := by
    linarith [le_abs_self (u-v)]
  have hid : x-p=(u-v)*(u+v) := by nlinarith
  rw [hid, abs_mul, abs_of_nonneg (add_nonneg hu hv.le)] at hdev
  have hh := mul_le_mul_of_nonneg_left huv (abs_nonneg (u-v))
  linarith

/-- Finite iid coordinate deviation at a relative small threshold. -/
theorem coordinate_tail (p : W → ℝ) (hp : IsPmf p) (w : W)
    (n : ℕ) (hn : 0<n) (a : ℝ) (ha : 0<a) (hap : a ≤ p w) :
    eventProb p n (fun r => a ≤ |freq w n r - p w|) ≤
      2*Real.exp (-(n:ℝ)*(a^2/(9*p w))) := by
  have hpw : 0<p w := ha.trans_le hap
  have hpos : 0<a^2/(9*p w) := by positivity
  have hm := eventProb_mono p hp n
    (fun r => a ≤ |freq w n r-p w|)
    (fun r => a^2/(9*p w) ≤ scalarKL (freq w n r) (p w))
    (fun r hr => scalar_gap_of_abs _ _ _ ((freq_pmf n hn r).1 w) hpw ha hap hr)
  have ht := scalar_empirical_tail p hp w n hn _ hpos
  exact hm.trans ht

/-- Union bound restricted to a finite set of representative read types. -/
theorem finset_union (p : W → ℝ) (hp : IsPmf p) (n : ℕ)
    (C : Finset W) (E : W → (Fin n → W) → Prop) :
    eventProb p n (fun r => ∃ w ∈ C, E w r) ≤
      ∑ w ∈ C, eventProb p n (E w) := by
  classical
  have hpoint (r : Fin n → W) :
      (if ∃ w ∈ C, E w r then tupleLikelihood p n r else 0) ≤
      ∑ w ∈ C, if E w r then tupleLikelihood p n r else 0 := by
    have ha := tupleLikelihood_nonneg p n r hp.1
    have hnon (w : W) (_ : w ∈ C) :
      0 ≤ (if E w r then tupleLikelihood p n r else 0) := by split_ifs <;> positivity
    split_ifs with h
    · obtain ⟨w, hw, he⟩ := h
      simpa only [ite_eq_left he] using Finset.single_le_sum hnon hw
    · exact Finset.sum_nonneg hnon
  calc
    _ ≤ ∑ r : Fin n → W, ∑ w ∈ C, if E w r then tupleLikelihood p n r else 0 := by
      unfold eventProb
      exact Finset.sum_le_sum (fun r _ => hpoint r)
    _ = _ := by
      rw [Finset.sum_comm]
      rfl

/-- The elementary weighting inequality which replaces a cardinality
union factor by a multiplicity budget. -/
theorem weighted_exp (A x : ℝ) (hA : 1 ≤ A) (hx : 1 ≤ x) :
    Real.exp (-A*x) ≤ Real.exp (-A)/x := by
  have hxpos : 0<x := by linarith
  have ht : x ≤ Real.exp (A*(x-1)) := by
    have h1 : x ≤ Real.exp (x-1) := by linarith [Real.add_one_le_exp (x-1)]
    apply h1.trans
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hx)]
  apply (le_div_iff₀ hxpos).mpr
  calc
    Real.exp (-A*x)*x ≤ Real.exp (-A*x)*Real.exp (A*(x-1)) :=
      mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)
    _ = Real.exp (-A) := by rw [← Real.exp_add]; congr 1; ring

/-- At true probabilities c(w)/G, concentration of all representative
frequencies to 1/(100G) follows from their total multiplicity bound R.
This is the exact confidence step of the clean near-full-read proof, with
a conservative explicit constant and no alphabet/cardinality factor. -/
theorem representative_tail (p : W → ℝ) (hp : IsPmf p)
    (n : ℕ) (hn : 0<n) (C : Finset W) (c : W → ℝ) (G R : ℝ)
    (hG : 0<G) (hR : 0<R)
    (hc : ∀ w ∈ C, 1 ≤ c w)
    (hlaw : ∀ w ∈ C, p w=c w/G)
    (hbudget : ∑ w ∈ C, c w ≤ R)
    (hnR : 90000*G*R ≤ (n:ℝ)) :
    eventProb p n (fun r => ∃ w ∈ C, 1/(100*G) ≤ |freq w n r-p w|) ≤
      2*Real.exp (-(n:ℝ)/(90000*G*R)) := by
  let A := (n:ℝ)/(90000*G*R)
  have hA : 1 ≤ A := by
    dsimp [A]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hsum := finset_union p hp n C (fun w r => 1/(100*G) ≤ |freq w n r-p w|)
  apply hsum.trans
  calc
    _ ≤ ∑ w ∈ C, (c w/R)*(2*Real.exp (-A)) := by
      apply Finset.sum_le_sum
      intro w hw
      have hcp : 0<c w := by linarith [hc w hw]
      have hcR : c w ≤ R := (Finset.single_le_sum
        (f := c) (fun w hw => (show 0 ≤ c w by linarith [hc w hw])) hw).trans hbudget
      have ha : 0<1/(100*G) := by positivity
      have hap : 1/(100*G) ≤ p w := by
        rw [hlaw w hw]
        rw [show 1/(100*G)=(1/100:ℝ)/G by ring]
        exact div_le_div_of_nonneg_right (by linarith [hc w hw]) hG.le
      have ht := coordinate_tail p hp w n hn _ ha hap
      rw [hlaw w hw] at ht
      have he : -(n:ℝ)*((1/(100*G))^2/(9*(c w/G))) = -A*(R/c w) := by
        dsimp [A]
        field_simp
        ring
      rw [he] at ht
      have hwexp := weighted_exp A (R/c w) hA ((le_div_iff₀ hcp).mpr (by linarith))
      rw [hlaw w hw]
      apply ht.trans
      have hh := mul_le_mul_of_nonneg_left hwexp (show 0 ≤ (2:ℝ) by norm_num)
      convert hh using 1
      field_simp
    _ ≤ 2*Real.exp (-(n:ℝ)/(90000*G*R)) := by
      rw [← Finset.sum_mul, ← Finset.sum_div]
      have hb : (∑ w ∈ C, c w)/R ≤ 1 := (div_le_iff₀ hR).mpr (by simpa using hbudget)
      calc
        _ ≤ 1*(2*Real.exp (-A)) := mul_le_mul_of_nonneg_right hb (by positivity)
        _ = _ := by dsimp [A]; rw [one_mul]; congr 2; ring

#print axioms scalar_gap_of_abs
#print axioms coordinate_tail
#print axioms weighted_exp
#print axioms representative_tail
end AssemblyP1.CleanRepresentativeConcentration
