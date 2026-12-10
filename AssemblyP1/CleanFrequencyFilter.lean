import Mathlib

/-! Arithmetic of the clean candidate frequency filter. No structural
or sampling hypotheses are hidden in the arithmetic statements. -/
namespace AssemblyP1.CleanFrequencyFilter

/-- The true candidate passes the filter under the representative
accuracy and minimum-frequency bounds from the statistical argument. -/
theorem true_filter (G m p x : ℝ) (hG : 0 < G)
    (hmlo : (0.99:ℝ)/G ≤ m) (hmhi : m ≤ (1.01:ℝ)/G)
    (hacc : |p-x| ≤ (0.01:ℝ)/G) :
    0 < m ∧ (0.9:ℝ)/m ≤ G ∧ G ≤ (1.1:ℝ)/m ∧ |p-x| ≤ m/20 := by
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hmlo
  have hlo := (div_le_iff₀ hG).mp hmlo
  have hhi := (le_div_iff₀ hG).mp hmhi
  refine ⟨hm, (div_le_iff₀ hm).mpr (by linarith), (le_div_iff₀ hm).mpr (by linarith), ?_⟩
  have hh : (0.01:ℝ)/G ≤ ((0.99:ℝ)/G)/20 := by
    rw [div_div]
    apply (div_le_div_iff₀ hG (by positivity)).mpr
    linarith
  linarith

/-- The passing length interval on the true support is uniformly
within the range required by the separation argument. -/
theorem passing_length (G h m : ℝ) (hG : 0 < G)
    (hmlo : (0.99:ℝ)/G ≤ m) (hmhi : m ≤ (1.01:ℝ)/G)
    (hlo : (0.9:ℝ)/m ≤ h) (hhi : h ≤ (1.1:ℝ)/m) :
    (0.89:ℝ)*G ≤ h ∧ h ≤ (1.12:ℝ)*G := by
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hmlo
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hlo
  have h₁ := (div_le_iff₀ hm).mp hlo
  have h₂ := (le_div_iff₀ hm).mp hhi
  have h₃ := (div_le_iff₀ hG).mp hmlo
  have h₄ := (le_div_iff₀ hG).mp hmhi
  constructor
  · by_contra! hc
    have ht := mul_lt_mul_of_pos_right hc hm
    nlinarith
  · by_contra! hc
    have ht := mul_lt_mul_of_pos_right hc hm
    nlinarith

/-- Passing representative counts at a common length are unique:
both are strictly within half an integer of the same empirical count. -/
theorem passing_count_unique (a b : ℕ) (h m x : ℝ)
    (hh : 0 < h) (hm : 0 < m) (hhi : h ≤ (1.1:ℝ)/m)
    (ha : |(a:ℝ)/h-x| ≤ m/20) (hb : |(b:ℝ)/h-x| ≤ m/20) :
    a=b := by
  have hhm := (le_div_iff₀ hm).mp hhi
  have hab : |(a:ℝ)/h-(b:ℝ)/h| ≤ m/10 := by
    have ht := abs_sub_le ((a:ℝ)/h) x ((b:ℝ)/h)
    rw [abs_sub_comm x ((b:ℝ)/h)] at ht
    linarith
  rw [← sub_div, abs_div, abs_of_pos hh] at hab
  have hdiff := (div_le_iff₀ hh).mp hab
  have hlt : |(a:ℝ)-(b:ℝ)| < 1 := by nlinarith
  have hbounds := abs_lt.mp hlt
  by_contra hne
  rcases lt_or_gt_of_ne hne with hc|hc
  · have hcast : (a:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast hc
    linarith
  · have hcast : (b:ℝ)+1 ≤ (a:ℝ) := by exact_mod_cast hc
    linarith

/-- On the true support, empirical accuracy and passing the filter
imply the coordinatewise proximity used by the separation argument. -/
theorem passing_close (G m p x y : ℝ) (hG : 0 < G)
    (hmhi : m ≤ (1.01:ℝ)/G)
    (hacc : |p-x| ≤ (0.01:ℝ)/G) (hpass : |y-x| ≤ m/20) :
    |p-y| ≤ (0.061:ℝ)/G := by
  have h := abs_sub_le p x y
  rw [abs_sub_comm x y] at h
  have hc : ((0.01:ℝ)/G)+((1.01:ℝ)/G)/20 ≤ (0.061:ℝ)/G := by
    field_simp
    norm_num
  linarith

#print axioms true_filter
#print axioms passing_length
#print axioms passing_count_unique
#print axioms passing_close
end AssemblyP1.CleanFrequencyFilter
