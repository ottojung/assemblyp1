import AssemblyP1.PrimitiveP2UniformSeparation

/-! A linear Hellinger separation bound for distinct normalized count
vectors with counts in {0,1,2}. The two-coordinate determinant argument
also covers differing positive supports, without a separate case. -/
namespace AssemblyP1.SmallCountHellinger

open Finset FiniteReadRecovery
open scoped Classical BigOperators

theorem small_product_values (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) :
    a*b=0 ∨ a*b=1 ∨ a*b=2 ∨ a*b=4 := by
  interval_cases a <;> interval_cases b <;> decide

theorem sqrt_small_value_gap (m n : ℕ)
    (hm : m=0 ∨ m=1 ∨ m=2 ∨ m=4)
    (hn : n=0 ∨ n=1 ∨ n=2 ∨ n=4) (hne : m ≠ n) :
    (1:ℝ)/8 ≤ (Real.sqrt (m:ℝ)-Real.sqrt (n:ℝ))^2 := by
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2hi : Real.sqrt 2 ≤ 10/7 := (Real.sqrt_le_iff).mpr (by norm_num)
  have h2lo : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  rcases hm with rfl | rfl | rfl | rfl <;>
    rcases hn with rfl | rfl | rfl | rfl <;>
    (first | exact (hne rfl).elim | (norm_num <;> nlinarith))

/-- Distinct products of two counts in {0,1,2} have squared
square-root separation at least 1/8. -/
theorem sqrt_small_product_gap (a b c d : ℕ)
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2)
    (hne : a*b ≠ c*d) :
    (1:ℝ)/8 ≤ (Real.sqrt ((a*b:ℕ):ℝ) - Real.sqrt ((c*d:ℕ):ℝ))^2 :=
  sqrt_small_value_gap (a*b) (c*d) (small_product_values a b ha hb)
    (small_product_values c d hc hd) hne

variable {W : Type*} [Fintype W]

/-- Distinct normalized count vectors admit a nonzero two-coordinate
cross-product determinant, regardless of whether their supports agree. -/
theorem determinant_witness (c d : W → ℕ) (G H : ℝ) (hG : 0 < G) (hH : 0 < H)
    (hc : ∑ w, (c w:ℝ) = G) (hd : ∑ w, (d w:ℝ) = H)
    (hne : (fun w => (c w:ℝ)/G) ≠ fun w => (d w:ℝ)/H) :
    ∃ i j : W, c i*d j ≠ c j*d i := by
  by_contra! hn
  apply hne
  funext i
  apply (div_eq_div_iff hG.ne' hH.ne').mpr
  calc
    (c i:ℝ)*H = ∑ j, (c i:ℝ)*(d j:ℝ) := by rw [← Finset.mul_sum,hd]
    _ = ∑ j, (c j:ℝ)*(d i:ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      exact_mod_cast hn i j
    _ = (d i:ℝ)*G := by rw [← Finset.sum_mul,hc,mul_comm]

/-- The exact paper constant follows from a two-coordinate determinant:
its squared magnitude is at least 1/8, while the squared coefficient
norm of the linear functional is at most 4. -/
theorem normalized_small_count_gap (c d : W → ℕ) (G H B : ℝ)
    (hG : 0 < G) (hH : 0 < H) (_hGB : G ≤ B) (hHB : H ≤ B)
    (hc : ∀ w, c w ≤ 2) (hd : ∀ w, d w ≤ 2)
    (hp : IsPmf (fun w => (c w:ℝ)/G))
    (hq : IsPmf (fun w => (d w:ℝ)/H))
    (hne : (fun w => (c w:ℝ)/G) ≠ fun w => (d w:ℝ)/H) :
    1/(64*B) ≤ 1 - hellinger (fun w => (c w:ℝ)/G) (fun w => (d w:ℝ)/H) := by
  classical
  let p : W → ℝ := fun w => (c w:ℝ)/G
  let q : W → ℝ := fun w => (d w:ℝ)/H
  have hcSum : ∑ w, (c w:ℝ) = G := by
    have hh := hp.2
    change (∑ w, (c w:ℝ)/G) = 1 at hh
    rw [← Finset.sum_div] at hh
    exact (div_eq_iff hG.ne').mp hh |>.trans (one_mul _)
  have hdSum : ∑ w, (d w:ℝ) = H := by
    have hh := hq.2
    change (∑ w, (d w:ℝ)/H) = 1 at hh
    rw [← Finset.sum_div] at hh
    exact (div_eq_iff hH.ne').mp hh |>.trans (one_mul _)
  obtain ⟨i,j,hdet⟩ := determinant_witness c d G H hG hH hcSum hdSum hne
  have hij : i ≠ j := by intro h; subst j; exact hdet rfl
  let a := Real.sqrt H / Real.sqrt G
  let x : W → ℝ := fun w => a*Real.sqrt (c w:ℝ) - Real.sqrt (d w:ℝ)
  have hscale (w : W) : x w = Real.sqrt H * (Real.sqrt (p w)-Real.sqrt (q w)) := by
    unfold x a p q
    rw [Real.sqrt_div (Nat.cast_nonneg _),Real.sqrt_div (Nat.cast_nonneg _)]
    have hHp : 0 < Real.sqrt H := Real.sqrt_pos_of_pos hH
    have hGp : 0 < Real.sqrt G := Real.sqrt_pos_of_pos hG
    field_simp
  have hdetEq :
      Real.sqrt (c j:ℝ)*x i-Real.sqrt (c i:ℝ)*x j =
        Real.sqrt ((c i*d j:ℕ):ℝ)-Real.sqrt ((c j*d i:ℕ):ℝ) := by
    unfold x
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg (c i)),Real.sqrt_mul (Nat.cast_nonneg (c j))]
    ring
  have hgap := sqrt_small_product_gap (c i) (d j) (c j) (d i)
    (hc i) (hd j) (hc j) (hd i) hdet
  rw [← hdetEq] at hgap
  have hCS :
      (Real.sqrt (c j:ℝ)*x i-Real.sqrt (c i:ℝ)*x j)^2 ≤
        ((c i:ℝ)+(c j:ℝ))*(x i^2+x j^2) := by
    calc
      _ ≤ _ + (Real.sqrt (c i:ℝ)*x i+Real.sqrt (c j:ℝ)*x j)^2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = ((Real.sqrt (c i:ℝ))^2+(Real.sqrt (c j:ℝ))^2)*(x i^2+x j^2) := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
  have hc4 : (c i:ℝ)+(c j:ℝ) ≤ 4 := by
    have hi : (c i:ℝ) ≤ 2 := by exact_mod_cast hc i
    have hj : (c j:ℝ) ≤ 2 := by exact_mod_cast hc j
    linarith
  have hpair : x i^2+x j^2 ≤ ∑ w, x w^2 := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (s := ({i,j}:Finset W)) (t := Finset.univ) (f := fun w => x w^2)
      (Finset.subset_univ _) (fun w _ _ => sq_nonneg _)
    rwa [Finset.sum_pair hij] at hh
  have hbig : 1/32 ≤ ∑ w, x w^2 := by
    have hh := mul_le_mul_of_nonneg_right hc4 (by positivity : 0 ≤ x i^2+x j^2)
    linarith
  have hsum : ∑ w, x w^2 = H*(∑ w, (Real.sqrt (p w)-Real.sqrt (q w))^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [hscale,mul_pow,Real.sq_sqrt hH.le]
  rw [hsum] at hbig
  have hident := hellinger_sq_identity p q hp.1 hq.1 hp.2 hq.2
  rw [hident] at hbig
  have hB : 0 < B := hH.trans_le hHB
  have hρ : 0 ≤ 1-hellinger p q := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hHB hρ
  change 1/(64*B) ≤ 1-hellinger p q
  apply (div_le_iff₀ (by positivity : 0 < 64*B)).mpr
  nlinarith

#print axioms normalized_small_count_gap

end AssemblyP1.SmallCountHellinger
