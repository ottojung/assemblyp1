import AssemblyP1.DirectSpectrumRecovery

/-! Finite-product bounded differences, derived from the existing
one-coordinate Hoeffding lemma. No concentration inequality is postulated. -/
set_option maxHeartbeats 1200000
namespace AssemblyP1.FiniteBoundedDifferences
open Finset FiniteReadRecovery
open scoped Classical BigOperators
variable {W : Type*} [Fintype W]

noncomputable def avg (p : W → ℝ) (n : ℕ) (f : (Fin n → W) → ℝ) : ℝ :=
  ∑ r, tupleLikelihood p n r * f r

theorem avg_const (p : W → ℝ) (hp : IsPmf p) (n : ℕ) (c : ℝ) :
    avg p n (fun _ => c) = c := by
  unfold avg
  rw [← Finset.sum_mul,sum_tupleLikelihood,hp.2,one_pow,one_mul]

theorem avg_le (p : W → ℝ) (hp : IsPmf p) (n : ℕ)
    (f g : (Fin n → W) → ℝ) (h : ∀ r, f r ≤ g r) :
    avg p n f ≤ avg p n g := by
  exact Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (h r)
    (tupleLikelihood_nonneg p n r hp.1))

theorem avg_add (p : W → ℝ) (n : ℕ) (f g : (Fin n → W) → ℝ) :
    avg p n (fun r => f r+g r) = avg p n f+avg p n g := by
  unfold avg
  simp_rw [mul_add,Finset.sum_add_distrib]

theorem avg_mul (p : W → ℝ) (n : ℕ) (f : (Fin n → W) → ℝ) (a : ℝ) :
    avg p n (fun r => a*f r) = a*avg p n f := by
  unfold avg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem avg_sub (p : W → ℝ) (n : ℕ) (f g : (Fin n → W) → ℝ) :
    avg p n (fun r => f r-g r) = avg p n f-avg p n g := by
  unfold avg
  simp_rw [mul_sub,Finset.sum_sub_distrib]

theorem avg_succ (p : W → ℝ) (n : ℕ) (f : (Fin (n+1) → W) → ℝ) :
    avg p (n+1) f = ∑ x : W, p x * avg p n (fun r => f (Fin.cons x r)) := by
  unfold avg
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => W)) _
    (fun r => tupleLikelihood p (n+1) r * f r) (fun _ => rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  change tupleLikelihood p (n+1) (Fin.cons x r) * f (Fin.cons x r) = _
  unfold tupleLikelihood
  rw [Fin.prod_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]
  ring

/-- Oscillation at a single coordinate is uniformly bounded by c. -/
def BoundedDifferences (n : ℕ) (f : (Fin n → W) → ℝ) (c : ℝ) : Prop :=
  ∀ (j : Fin n) (r s : Fin n → W), (∀ i, i ≠ j → r i = s i) → |f r-f s| ≤ c

theorem avg_abs_diff_le (p : W → ℝ) (hp : IsPmf p) (n : ℕ)
    (f g : (Fin n → W) → ℝ) (c : ℝ) (h : ∀ r, |f r-g r| ≤ c) :
    |avg p n f-avg p n g| ≤ c := by
  rw [← avg_sub]
  unfold avg
  calc
    _ ≤ ∑ r, |tupleLikelihood p n r * (f r-g r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r, tupleLikelihood p n r * c := by
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul,abs_of_nonneg (tupleLikelihood_nonneg p n r hp.1)]
      exact mul_le_mul_of_nonneg_left (h r) (tupleLikelihood_nonneg p n r hp.1)
    _ = c := avg_const p hp n c

theorem scalar_mgf (p X : W → ℝ) (hp : IsPmf p) (c : ℝ) (hc : 0 < c)
    (hX : ∀ x y, |X x-X y| ≤ c) (hmean : ∑ w, p w*X w = 0)
    (t : ℝ) (ht : 0 < t) :
    ∑ w, p w*Real.exp (t*X w) ≤ Real.exp (t^2*c^2/8) := by
  have hne : (Finset.univ : Finset W).Nonempty := by
    by_contra! h
    have he : (Finset.univ : Finset W) = ∅ := h
    have hs := hp.2
    rw [he,Finset.sum_empty] at hs
    norm_num at hs
  obtain ⟨w,_,hw⟩ := Finset.exists_min_image Finset.univ X hne
  let Y := fun v => X v/c
  have hy (v : W) : X w/c ≤ Y v ∧ Y v ≤ X w/c+1 := by
    have h1 := hw v (Finset.mem_univ v)
    have h2 := (abs_le.mp (hX v w)).2
    dsimp [Y]
    constructor
    · exact div_le_div_of_nonneg_right h1 hc.le
    · apply (div_le_iff₀ hc).mpr
      have he : (X w/c+1)*c = X w+c := by field_simp
      rw [he]
      linarith
  have hm : ∑ v, p v*Y v = 0 := by
    dsimp [Y]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div,hmean,zero_div]
  have h := FiniteCategoricalHoeffding.mgf_bound p Y hp (X w/c) hy hm (t*c) (mul_pos ht hc)
  have he (v : W) : t*c*Y v = t*X v := by dsimp [Y]; field_simp
  simp_rw [he] at h
  convert h using 2
  ring

theorem mgf_bound (p : W → ℝ) (hp : IsPmf p) (c : ℝ) (hc : 0 < c)
    (t : ℝ) (ht : 0 < t) (n : ℕ) (f : (Fin n → W) → ℝ)
    (hf : BoundedDifferences n f c) :
    avg p n (fun r => Real.exp (t*(f r-avg p n f))) ≤
      Real.exp ((n:ℝ)*t^2*c^2/8) := by
  induction n with
  | zero =>
    have he (r : Fin 0 → W) : avg p 0 f = f r := by
      have hfun : f = fun _ => f r := by funext q; congr; exact Subsingleton.elim _ _
      rw [hfun,avg_const p hp]
    have hf0 : (fun r : Fin 0 → W => Real.exp (t*(f r-avg p 0 f))) = fun _ => 1 := by
      funext r
      rw [he r,sub_self,mul_zero,Real.exp_zero]
    rw [hf0,avg_const p hp]
    norm_num
  | succ n ih =>
    let g (x : W) (r : Fin n → W) := f (Fin.cons x r)
    let m (x : W) := avg p n (g x)
    let μ := avg p (n+1) f
    have hμ : ∑ x, p x*m x = μ := (avg_succ p n f).symm
    have hg (x : W) : BoundedDifferences n (g x) c := by
      intro j r s hrs
      apply hf j.succ (Fin.cons x r) (Fin.cons x s)
      intro i hi
      refine Fin.cases ?_ (fun k => ?_) i hi
      · intro _; simp
      · intro hne
        simp only [Fin.cons_succ]
        apply hrs
        intro h
        exact hne (congrArg Fin.succ h)
    have hm (x y : W) : |m x-m y| ≤ c := by
      apply avg_abs_diff_le p hp
      intro r
      apply hf 0 (Fin.cons x r) (Fin.cons y r)
      intro i hi
      refine Fin.cases ?_ (fun k => ?_) i hi
      · intro hne; exact (hne rfl).elim
      · intro _; simp
    have hcenter : ∑ x, p x*(m x-μ) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,hμ,hp.2,one_mul,sub_self]
    have hscalar := scalar_mgf p (fun x => m x-μ) hp c hc
      (fun x y => by
        have he : m x-μ-(m y-μ) = m x-m y := by ring
        rw [he]
        exact hm x y) hcenter t ht
    have hsplit (x : W) (r : Fin n → W) :
        Real.exp (t*(g x r-μ)) =
          Real.exp (t*(m x-μ))*Real.exp (t*(g x r-m x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = ∑ x, p x * avg p n (fun r => Real.exp (t*(g x r-μ))) := avg_succ p n _
      _ = ∑ x, p x*(Real.exp (t*(m x-μ)) *
          avg p n (fun r => Real.exp (t*(g x r-m x)))) := by
        apply Finset.sum_congr rfl
        intro x _
        congr 1
        rw [show (fun r => Real.exp (t*(g x r-μ))) = (fun r => Real.exp (t*(m x-μ))*Real.exp (t*(g x r-m x))) from funext (hsplit x)]
        exact avg_mul p n _ _
      _ ≤ ∑ x, p x*(Real.exp (t*(m x-μ))*Real.exp ((n:ℝ)*t^2*c^2/8)) := by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih (g x) (hg x))
          (Real.exp_nonneg _)) (hp.1 x)
      _ = (∑ x, p x*Real.exp (t*(m x-μ))) * Real.exp ((n:ℝ)*t^2*c^2/8) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ ≤ Real.exp (t^2*c^2/8)*Real.exp ((n:ℝ)*t^2*c^2/8) :=
        mul_le_mul_of_nonneg_right hscalar (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add,Nat.cast_succ]; congr 1; ring

/-- Dimension-independent upper tail for any function with bounded differences. -/
theorem tail_bound (p : W → ℝ) (hp : IsPmf p) (n : ℕ) (hn : 0 < n)
    (f : (Fin n → W) → ℝ) (c : ℝ) (hc : 0 < c)
    (hf : BoundedDifferences n f c) (a : ℝ) (ha : 0 < a) :
    eventProb p n (fun r => avg p n f+a ≤ f r) ≤
      Real.exp (-2*a^2/((n:ℝ)*c^2)) := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  let t := 4*a/((n:ℝ)*c^2)
  have ht : 0 < t := by dsimp [t]; positivity
  have hm := mgf_bound p hp c hc t ht n f hf
  calc
    _ ≤ avg p n (fun r => Real.exp (t*(f r-avg p n f)) / Real.exp (t*a)) := by
      unfold eventProb avg
      apply Finset.sum_le_sum
      intro r _
      have hnn := tupleLikelihood_nonneg p n r hp.1
      split_ifs with h
      · calc
          tupleLikelihood p n r = tupleLikelihood p n r * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (Real.exp_pos _)).2 (by
            rw [one_mul]
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_left (by linarith) ht.le)) hnn
      · positivity
    _ = avg p n (fun r => Real.exp (t*(f r-avg p n f))) / Real.exp (t*a) := by
      unfold avg
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ ≤ Real.exp ((n:ℝ)*t^2*c^2/8) / Real.exp (t*a) :=
      div_le_div_of_nonneg_right hm (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [t]
      field_simp
      ring

#print axioms tail_bound
end AssemblyP1.FiniteBoundedDifferences

