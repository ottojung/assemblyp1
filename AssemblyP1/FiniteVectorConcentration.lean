import AssemblyP1.FiniteBoundedDifferences

/-! Dimension-free finite iid vector concentration for spectrum estimation.
The probability model is exactly FiniteReadRecovery.eventProb. -/
namespace AssemblyP1.FiniteVectorConcentration
open Finset FiniteReadRecovery FiniteBoundedDifferences
open scoped Classical BigOperators
variable {W I : Type*} [Fintype W] [Fintype I]

theorem avg_sum (p : W → ℝ) (n : ℕ) (f : I → (Fin n → W) → ℝ) :
    avg p n (fun r => ∑ i, f i r) = ∑ i, avg p n (f i) := by
  unfold avg
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem centered_sum_mean (p X : W → ℝ) (hp : IsPmf p)
    (hm : ∑ w, p w*X w = 0) (n : ℕ) :
    avg p n (fun r => ∑ i, X (r i)) = 0 := by
  induction n with
  | zero => simp [avg_const p hp]
  | succ n ih =>
    rw [avg_succ]
    have h (x : W) :
        avg p n (fun r => ∑ i : Fin (n+1), X (Fin.cons (α := fun _ => W) x r i)) = X x := by
      simp_rw [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      rw [avg_add,avg_const p hp,ih,add_zero]
    simp_rw [h]
    exact hm

theorem centered_sum_second_moment (p X : W → ℝ) (hp : IsPmf p)
    (hm : ∑ w, p w*X w = 0) (n : ℕ) :
    avg p n (fun r => (∑ i, X (r i))^2) =
      (n:ℝ) * ∑ w, p w*(X w)^2 := by
  induction n with
  | zero => simp [avg_const p hp]
  | succ n ih =>
    rw [avg_succ]
    have h (x : W) :
        avg p n (fun r => (∑ i : Fin (n+1), X (Fin.cons (α := fun _ => W) x r i))^2) =
          X x^2 + (n:ℝ)*∑ w, p w*(X w)^2 := by
      simp_rw [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      have he : (fun r : Fin n → W => (X x + ∑ i, X (r i))^2) =
          fun r => (X x^2+ (2*X x)*(∑ i, X (r i))) + (∑ i, X (r i))^2 := by
        funext r; ring
      rw [he,avg_add,avg_add,avg_const p hp,avg_mul,centered_sum_mean p X hp hm,
        mul_zero,add_zero,ih]
    simp_rw [h,mul_add]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,hp.2,one_mul,Nat.cast_succ]
    ring

noncomputable def vector (v : I → ℝ) : EuclideanSpace ℝ I := WithLp.toLp 2 v

theorem vector_norm_sq (v : I → ℝ) :
    ‖vector v‖^2 = ∑ i, (v i)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [vector,Real.norm_eq_abs,sq_abs]

omit [Fintype I] in
theorem vector_sub (v w : I → ℝ) :
    vector (fun i => v i-w i) = vector v-vector w := by
  exact WithLp.toLp_sub 2 v w

omit [Fintype I] in
theorem vector_scale (a : ℝ) (v : I → ℝ) :
    vector (fun i => a*v i) = a • vector v := by
  exact WithLp.toLp_smul 2 a v

noncomputable def sampleError (X : W → I → ℝ) (μ : I → ℝ) (n : ℕ)
    (r : Fin n → W) : ℝ :=
  ‖vector (fun j => (1/(n:ℝ))*∑ i, (X (r i) j-μ j))‖

omit [Fintype W] in
theorem sampleError_nonneg (X : W → I → ℝ) (μ : I → ℝ) (n : ℕ)
    (r : Fin n → W) : 0 ≤ sampleError X μ n r := norm_nonneg _

omit [Fintype W] in
theorem coordinate_le_error (X : W → I → ℝ) (μ : I → ℝ) (n : ℕ)
    (r : Fin n → W) (j : I) :
    |(1/(n:ℝ))*∑ i, (X (r i) j-μ j)| ≤ sampleError X μ n r := by
  have h : ((1/(n:ℝ))*∑ i, (X (r i) j-μ j))^2 ≤ (sampleError X μ n r)^2 := by
    unfold sampleError
    rw [vector_norm_sq]
    exact Finset.single_le_sum (f := fun k : I => ((1/(n:ℝ))*∑ i, (X (r i) k-μ k))^2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  have he := sampleError_nonneg X μ n r
  have ha := abs_nonneg ((1/(n:ℝ))*∑ i, (X (r i) j-μ j))
  rw [← sq_abs] at h
  nlinarith

theorem vector_variance_le (p : W → ℝ) (hp : IsPmf p)
    (X : W → I → ℝ) (μ : I → ℝ)
    (hm : ∀ j, ∑ w, p w*X w j = μ j)
    (b : ℝ) (hb : ∀ w, ‖vector (X w)‖^2 ≤ b^2) :
    ∑ j, ∑ w, p w*(X w j-μ j)^2 ≤ b^2 := by
  have h (j : I) :
      (∑ w, p w*(X w j-μ j)^2) = (∑ w, p w*(X w j)^2)-μ j^2 := by
    calc
      _ = ∑ w, (p w*(X w j)^2-2*μ j*(p w*X w j)+p w*μ j^2) := by
        apply Finset.sum_congr rfl
        intro w _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hm j,← Finset.sum_mul,hp.2]
        ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  have hs : (∑ j, ∑ w, p w*(X w j)^2) ≤ b^2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,← vector_norm_sq]
    calc
      _ ≤ ∑ w, p w*b^2 := Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hb w) (hp.1 w))
      _ = _ := by rw [← Finset.sum_mul,hp.2,one_mul]
  linarith [Finset.sum_nonneg (s := (Finset.univ : Finset I)) (fun j _ => sq_nonneg (μ j))]

theorem sampleError_second_moment (p : W → ℝ) (hp : IsPmf p)
    (X : W → I → ℝ) (μ : I → ℝ)
    (hm : ∀ j, ∑ w, p w*X w j = μ j)
    (b : ℝ) (hb : ∀ w, ‖vector (X w)‖^2 ≤ b^2)
    (n : ℕ) (hn : 0<n) :
    avg p n (fun r => (sampleError X μ n r)^2) ≤ b^2/(n:ℝ) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hc (j : I) : ∑ w, p w*(X w j-μ j) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hm j,hp.2,one_mul,sub_self]
  have he (r : Fin n → W) :
      (sampleError X μ n r)^2 =
        ∑ j, (1/(n:ℝ))^2*(∑ i, (X (r i) j-μ j))^2 := by
    unfold sampleError
    rw [vector_norm_sq]
    simp_rw [mul_pow]
  simp_rw [he]
  rw [avg_sum]
  simp_rw [avg_mul,centered_sum_second_moment p _ hp (hc _)]
  have hsum :
      (∑ j : I, (1/(n:ℝ))^2 * ((n:ℝ)*∑ w, p w*(X w j-μ j)^2)) =
        (∑ j : I, ∑ w, p w*(X w j-μ j)^2)/(n:ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  rw [hsum]
  exact div_le_div_of_nonneg_right (vector_variance_le p hp X μ hm b hb) hnR.le

theorem avg_error_le (p : W → ℝ) (hp : IsPmf p)
    (X : W → I → ℝ) (μ : I → ℝ)
    (hm : ∀ j, ∑ w, p w*X w j = μ j)
    (b : ℝ) (hb0 : 0≤b) (hb : ∀ w, ‖vector (X w)‖^2 ≤ b^2)
    (n : ℕ) (hn : 0<n) :
    avg p n (sampleError X μ n) ≤ b/Real.sqrt (n:ℝ) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  let a := fun r : Fin n → W => Real.sqrt (tupleLikelihood p n r)
  let f := fun r : Fin n → W => a r * sampleError X μ n r
  have ha : ∑ r, a r^2 = 1 := by
    dsimp [a]
    simp_rw [Real.sq_sqrt (tupleLikelihood_nonneg p n _ hp.1)]
    rw [sum_tupleLikelihood,hp.2,one_pow]
  have hf : ∑ r, f r^2 = avg p n (fun r => (sampleError X μ n r)^2) := by
    unfold avg
    apply Finset.sum_congr rfl
    intro r _
    dsimp [f,a]
    rw [mul_pow,Real.sq_sqrt (tupleLikelihood_nonneg p n r hp.1)]
  have hprod : ∑ r, a r*f r = avg p n (sampleError X μ n) := by
    unfold avg
    apply Finset.sum_congr rfl
    intro r _
    dsimp [f,a]
    rw [← mul_assoc,← pow_two,Real.sq_sqrt (tupleLikelihood_nonneg p n r hp.1)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a f
  rw [ha,hf,hprod,one_mul] at hcs
  have h2 := hcs.trans (sampleError_second_moment p hp X μ hm b hb n hn)
  have hnon : 0≤b/Real.sqrt (n:ℝ) := div_nonneg hb0 (Real.sqrt_nonneg _)
  have heq : (b/Real.sqrt (n:ℝ))^2 = b^2/(n:ℝ) := by
    rw [div_pow,Real.sq_sqrt hnR.le]
  rw [← heq] at h2
  nlinarith

omit [Fintype W] in
theorem sampleError_bd (X : W → I → ℝ) (μ : I → ℝ) (n : ℕ)
    (hn : 0<n) (c : ℝ)
    (hc : ∀ x y, ‖vector (X x)-vector (X y)‖ ≤ c) :
    BoundedDifferences n (sampleError X μ n) (c/(n:ℝ)) := by
  intro j r s hrs
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  unfold sampleError
  apply (abs_norm_sub_norm_le _ _).trans
  rw [← vector_sub]
  have he : (fun k : I =>
      (1/(n:ℝ))*∑ i, (X (r i) k-μ k) -
      (1/(n:ℝ))*∑ i, (X (s i) k-μ k)) =
      fun k => (1/(n:ℝ))*(X (r j) k-X (s j) k) := by
    funext k
    rw [← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · ring
    · intro i _ hi
      rw [hrs i hi,sub_self]
    · simp
  rw [he,vector_scale,vector_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h := mul_le_mul_of_nonneg_left (hc (r j) (s j)) (show 0≤1/(n:ℝ) by positivity)
  simpa [div_eq_mul_inv,mul_comm] using h

/-- Dimension-independent concentration of the sample mean. The
separate b and c allow the sharper clean one-hot replacement bound. -/
theorem mean_error_tail (p : W → ℝ) (hp : IsPmf p)
    (X : W → I → ℝ) (μ : I → ℝ)
    (hm : ∀ j, ∑ w, p w*X w j = μ j)
    (b c : ℝ) (hb0 : 0≤b) (hc0 : 0<c)
    (hb : ∀ w, ‖vector (X w)‖^2 ≤ b^2)
    (hc : ∀ x y, ‖vector (X x)-vector (X y)‖ ≤ c)
    (n : ℕ) (hn : 0<n) (a : ℝ) (ha : 0<a)
    (hs : b/Real.sqrt (n:ℝ) ≤ a/2) :
    eventProb p n (fun r => a ≤ sampleError X μ n r) ≤
      Real.exp (-(n:ℝ)*a^2/(2*c^2)) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hmavg := avg_error_le p hp X μ hm b hb0 hb n hn
  have h := tail_bound p hp n hn (sampleError X μ n) (c/(n:ℝ))
    (div_pos hc0 hnR) (sampleError_bd X μ n hn c hc) (a/2) (by linarith)
  refine (DirectSpectrumRecovery.eventProb_mono p hp n _ _ ?_).trans (h.trans_eq ?_)
  · intro r hr
    linarith
  · congr 1
    field_simp

#print axioms mean_error_tail
end AssemblyP1.FiniteVectorConcentration

