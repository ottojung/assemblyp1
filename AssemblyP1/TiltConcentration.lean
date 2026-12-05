import AssemblyP1.OneSidedTilt

/-! Finite concentration for a bounded score under the exact iid law,
specialized to a typical set with positive likelihood-ratio drift. -/
namespace AssemblyP1.TiltConcentration
open FiniteReadRecovery FiniteCategoricalHoeffding Filter Finset
open scoped Classical BigOperators Topology

variable {W : Type*} [Fintype W]

/-- The sample mean belongs to an open interval around the expectation. -/
def Typical (X : W → ℝ) (μ ε : ℝ) (n : ℕ) (r : Fin n → W) : Prop :=
  |(∑ i, X (r i)) - (n:ℝ)*μ| < (n:ℝ)*ε

theorem typical_eventually_half (p X : W → ℝ) (hp : IsPmf p)
    (μ ε : ℝ) (hm : ∑ w, p w*X w = μ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1/2:ℝ) ≤ eventProb p n (Typical X μ ε n) := by
  let B : ℝ := 1+∑ w, |X w-μ|
  have hB : 0 < B := by
    dsimp [B]
    have h : 0 ≤ ∑ w, |X w-μ| := sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  let Y : W → ℝ := fun w => (X w-μ)/(2*B)
  let Z : W → ℝ := fun w => (μ-X w)/(2*B)
  let δ : ℝ := ε/(2*B)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hbound (w : W) : |X w-μ| ≤ B := by
    have h := single_le_sum (f:=fun w => |X w-μ|) (fun _ _ => abs_nonneg _) (mem_univ w)
    dsimp [B]
    linarith
  have hY (w : W) : -(1:ℝ)/2 ≤ Y w ∧ Y w ≤ -(1:ℝ)/2+1 := by
    have hb := abs_le.mp (hbound w)
    dsimp [Y]
    constructor
    · apply (le_div_iff₀ (by positivity : 0 < 2*B)).2
      linarith
    · apply (div_le_iff₀ (by positivity : 0 < 2*B)).2
      linarith
  have hZ (w : W) : -(1:ℝ)/2 ≤ Z w ∧ Z w ≤ -(1:ℝ)/2+1 := by
    have hb := abs_le.mp (hbound w)
    dsimp [Z]
    constructor
    · apply (le_div_iff₀ (by positivity : 0 < 2*B)).2
      linarith
    · apply (div_le_iff₀ (by positivity : 0 < 2*B)).2
      linarith
  have hmY : ∑ w, p w*Y w = 0 := by
    dsimp [Y]
    simp_rw [← mul_div_assoc]
    rw [← sum_div]
    simp [mul_sub,sum_sub_distrib,← sum_mul,hp.2,hm]
  have hmZ : ∑ w, p w*Z w = 0 := by
    dsimp [Z]
    simp_rw [← mul_div_assoc]
    rw [← sum_div]
    simp [mul_sub,sum_sub_distrib,← sum_mul,hp.2,hm]
  have hy (n : ℕ) := eventProb_sum_ge p Y hp (-1/2) hY hmY n δ hδ
  have hz (n : ℕ) := eventProb_sum_ge p Z hp (-1/2) hZ hmZ n δ hδ
  have hsum (n : ℕ) (r : Fin n → W) :
      (∑ i, Y (r i)) = ((∑ i, X (r i))-(n:ℝ)*μ)/(2*B) ∧
      (∑ i, Z (r i)) = ((n:ℝ)*μ-(∑ i, X (r i)))/(2*B) := by
    constructor <;> simp [Y,Z,← sum_div,sum_sub_distrib]
  have hcover (n : ℕ) :
      1 ≤ eventProb p n (Typical X μ ε n) +
        eventProb p n (fun r => (n:ℝ)*δ ≤ ∑ i, Y (r i)) +
        eventProb p n (fun r => (n:ℝ)*δ ≤ ∑ i, Z (r i)) := by
    rw [← eventProb_univ p n hp]
    unfold eventProb
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro r _
    simp only [ite_true]
    have hp0 := tupleLikelihood_nonneg p n r hp.1
    by_cases hT : Typical X μ ε n r
    · simp only [hT,ite_true]
      split_ifs <;> linarith
    · have hb : (n:ℝ)*δ ≤ ∑ i, Y (r i) ∨
          (n:ℝ)*δ ≤ ∑ i, Z (r i) := by
        unfold Typical at hT
        rw [abs_lt] at hT
        obtain ⟨h1,h2⟩ := hsum n r
        rw [h1,h2]
        dsimp [δ]
        simp_rw [← mul_div_assoc]
        rw [div_le_div_iff_of_pos_right (by positivity : 0 < 2*B),
          div_le_div_iff_of_pos_right (by positivity : 0 < 2*B)]
        by_cases h : -(↑n * ε) < ∑ i, X (r i) - ↑n * μ
        · left; exact le_of_not_gt (fun h' => hT ⟨h,h'⟩)
        · right; linarith [le_of_not_gt h]
      simp only [hT,ite_false,zero_add]
      rcases hb with h | h
      · simp only [h,ite_true]
        split_ifs <;> linarith
      · simp only [h,ite_true]
        split_ifs <;> linarith
  let a : ℝ := Real.exp (-2*δ^2)
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have ha1 : a < 1 := by
    dsimp [a]
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1
  have hev := hlim.eventually_lt_const (show (0:ℝ)<1/4 by norm_num)
  filter_upwards [hev] with n hn
  have he : Real.exp (-2*(n:ℝ)*δ^2) = a^n := by
    dsimp [a]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h1 := hy n
  have h2 := hz n
  rw [he] at h1 h2
  linarith [hcover n]

#print axioms typical_eventually_half
end AssemblyP1.TiltConcentration
