import AssemblyP1.MultinomialLocalLower
import AssemblyP1.ExactMLIntervalUpper
import AssemblyP1.TiltConcentration
import AssemblyP1.ExactMLFiniteRisk

/-! Local lower estimates for centered finite iid scores via the same
fair-coin mixture used for the upper bound. -/
namespace AssemblyP1.ExactMLIntervalLower

open FiniteReadRecovery FiniteProductMass FairCoinAtomBound PairMaskLaw
open IndependentScoreAntiConcentration MultinomialLocalLower
open Finset Filter
open scoped BigOperators Classical Topology

/-- Uniform local fair-binomial lower bound in a fixed square-root window. -/
theorem fair_binomial_lower (K : ℝ) (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 0 < k → k < n →
      |(k:ℝ) - (n:ℝ)/2| ≤ K * Real.sqrt n →
      c / Real.sqrt n ≤ binomialMass n k := by
  let p : Bool → ℝ := fun _ => 1/2
  let c := Real.exp (lowerConstant (univ : Finset Bool) p K)
  refine ⟨c,Real.exp_pos _,?_⟩
  intro n k hk hkn hclose
  let x : Bool → ℕ := fun b => if b then k else n-k
  have hn : 0 < n := by omega
  have hkn' : k ≤ n := hkn.le
  have hx (b : Bool) (_ : b ∈ (univ : Finset Bool)) : 0 < x b := by
    cases b <;> simp [x] <;> omega
  have hsum : ∑ b ∈ (univ : Finset Bool), x b = n := by
    rw [Fintype.sum_bool]
    simp [x]
    omega
  have hcl (b : Bool) (_ : b ∈ (univ : Finset Bool)) :
      |(x b:ℝ)-(n:ℝ)*p b| ≤ K*Real.sqrt n := by
    cases b
    · simp only [x,p,Bool.false_eq_true,ite_false,Nat.cast_sub hkn']
      rwa [show (n:ℝ)-(k:ℝ)-(n:ℝ)*(1/2) = -((k:ℝ)-(n:ℝ)/2) by ring,abs_neg]
    · simpa [x,p,div_eq_mul_inv] using hclose
  have hh := typeMass_lower (univ : Finset Bool) p n x K hn hK
    (by intro b _; norm_num [p]) (by simp [p]) hx hsum hcl
  have he : typeMass (univ : Finset Bool) p n x = binomialMass n k := by
    unfold typeMass binomialMass
    rw [Fintype.prod_bool,Fintype.prod_bool]
    simp only [x,p,Bool.false_eq_true,ite_false,ite_true]
    have hchoose := Nat.choose_mul_factorial_mul_factorial hkn'
    have hchooseR : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by
      exact_mod_cast hchoose
    have hpow : (1/2:ℝ)^(n-k) * (1/2:ℝ)^k = 1/2^n := by
      rw [← pow_add,Nat.sub_add_cancel hkn',div_pow,one_pow]
    rw [mul_comm ((1/2:ℝ)^k) ((1/2:ℝ)^(n-k)),hpow,← hchooseR]
    field_simp
  rw [he] at hh
  change c * (n:ℝ)^((1-((univ : Finset Bool).card:ℝ))/2) ≤ _ at hh
  have hexp : ((1-((univ : Finset Bool).card:ℝ))/2) = -(1/2) := by norm_num
  rw [hexp,Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,← div_eq_mul_inv] at hh
  exact hh

section Concentration
variable {W : Type*} [Fintype W]

/-- A centered finite score lies in a fixed square-root window with
probability at least three quarters, uniformly in positive sample size. -/
theorem centered_sqrt_typical (p X : W → ℝ) (hp : IsPmf p)
    (hm : ∑ w, p w * X w = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n →
      (3/4:ℝ) ≤ eventProb p n (fun r => |∑ i, X (r i)| ≤ K * Real.sqrt n) := by
  classical
  let B := 1 + ∑ w, |X w|
  have hB : 0 < B := by
    dsimp [B]
    linarith [sum_nonneg (s := (univ : Finset W)) (f := fun w => |X w|)
      (fun _ _ => abs_nonneg _)]
  let Y := fun w => X w / (2*B)
  let Z := fun w => -X w / (2*B)
  have hb (w : W) : |X w| ≤ B := by
    dsimp [B]
    linarith [single_le_sum (f:=fun w => |X w|) (fun _ _ => abs_nonneg _) (mem_univ w)]
  have hY (w : W) : -(1:ℝ)/2 ≤ Y w ∧ Y w ≤ -(1:ℝ)/2+1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hb w)
    dsimp [Y]
    constructor
    · apply (le_div_iff₀ (by positivity : 0 < 2*B)).mpr
      linarith
    · apply (div_le_iff₀ (by positivity : 0 < 2*B)).mpr
      linarith
  have hZ (w : W) : -(1:ℝ)/2 ≤ Z w ∧ Z w ≤ -(1:ℝ)/2+1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hb w)
    dsimp [Z]
    constructor
    · apply (le_div_iff₀ (by positivity : 0 < 2*B)).mpr
      linarith
    · apply (div_le_iff₀ (by positivity : 0 < 2*B)).mpr
      linarith
  have hmY : ∑ w, p w*Y w = 0 := by
    dsimp [Y]
    simp_rw [← mul_div_assoc,← sum_div,hm,zero_div]
  have hmZ : ∑ w, p w*Z w = 0 := by
    dsimp [Z]
    simp_rw [← mul_div_assoc,mul_neg,← sum_div,sum_neg_distrib,hm,neg_zero,zero_div]
  refine ⟨4*B,by positivity,fun n hn => ?_⟩
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hsq := Real.sq_sqrt hnR.le
  let δ := (2:ℝ)/Real.sqrt n
  have hδ : 0 < δ := div_pos (by norm_num) hs
  have hscale : (n:ℝ)*δ = 2*Real.sqrt n := by
    dsimp [δ]
    field_simp
    nlinarith
  have hexp : -2*(n:ℝ)*δ^2 = -8 := by
    dsimp [δ]
    field_simp
    nlinarith
  have hy := FiniteCategoricalHoeffding.eventProb_sum_ge p Y hp (-1/2) hY hmY n δ hδ
  have hz := FiniteCategoricalHoeffding.eventProb_sum_ge p Z hp (-1/2) hZ hmZ n δ hδ
  rw [hexp] at hy hz
  have hsmall : Real.exp (-8) ≤ (1:ℝ)/9 := by
    rw [Real.exp_neg]
    have h := Real.add_one_le_exp (8:ℝ)
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hc : 1 ≤ eventProb p n (fun r => |∑ i, X (r i)| ≤ (4*B)*Real.sqrt n) +
      eventProb p n (fun r => (n:ℝ)*δ ≤ ∑ i, Y (r i)) +
      eventProb p n (fun r => (n:ℝ)*δ ≤ ∑ i, Z (r i)) := by
    rw [← eventProb_univ p n hp]
    unfold eventProb
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro r _
    simp only [ite_true]
    have hw := tupleLikelihood_nonneg p n r hp.1
    by_cases ht : |∑ i, X (r i)| ≤ (4*B)*Real.sqrt n
    · simp only [ht,ite_true]
      split_ifs <;> linarith
    · have hh : (n:ℝ)*δ ≤ ∑ i, Y (r i) ∨ (n:ℝ)*δ ≤ ∑ i, Z (r i) := by
        rw [abs_le] at ht
        rw [hscale]
        have heY : (∑ i, Y (r i)) = (∑ i, X (r i))/(2*B) := by
          simp [Y,← sum_div]
        have heZ : (∑ i, Z (r i)) = -(∑ i, X (r i))/(2*B) := by
          simp [Z,← sum_div,← sum_neg_distrib]
        rw [heY,heZ,le_div_iff₀ (by positivity : 0 < 2*B),
          le_div_iff₀ (by positivity : 0 < 2*B)]
        by_cases h : (∑ i, X (r i)) ≤ (4*B)*Real.sqrt n
        · right
          have h' : ¬ -(4*B*Real.sqrt n) ≤ ∑ i, X (r i) := fun h' => ht ⟨h',h⟩
          nlinarith
        · left
          nlinarith [le_of_not_ge h]
      simp only [ht,ite_false,zero_add]
      rcases hh with hh | hh
      · simp only [hh,ite_true]
        split_ifs <;> linarith
      · simp only [hh,ite_true]
        split_ifs <;> linarith
  linarith

end Concentration

section Mask
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Score conditional on the mark, averaging over the independent fair coin. -/
noncomputable def maskScore (X : W → ℝ) (a b : W) : Option W → ℝ
  | none => (X a+X b)/2
  | some w => X w

theorem mask_score_mean (p X : W → ℝ) (a b : W) (hab : a ≠ b) :
    ∑ m, maskLaw p a b m * maskScore X a b m = ∑ w, p w * X w := by
  classical
  rw [Fintype.sum_option]
  simp only [maskLaw, maskScore, sub_mul, sum_sub_distrib]
  have he (w : W) :
      (if w=a ∨ w=b then pairMass p a b else 0) * X w =
        (if w=a then pairMass p a b * X a else 0) +
        (if w=b then pairMass p a b * X b else 0) := by
    by_cases ha : w=a
    · subst w
      simp [hab]
    · by_cases hb : w=b
      · subst w
        simp [Ne.symm hab]
      · simp [ha,hb]
  simp_rw [he, sum_add_distrib, sum_ite_eq',mem_univ,ite_true]
  ring

omit [Fintype W] [DecidableEq W] in
theorem mask_score_sum (X : W → ℝ) (a b : W) {n : ℕ} (m : Fin n → Option W) :
    (∑ i, maskScore X a b (m i)) =
      (∑ i, X (emit a b (m i) false)) +
        ((active m).card:ℝ)/2 * (X a-X b) := by
  classical
  have he (i : Fin n) : maskScore X a b (m i) =
      X (emit a b (m i) false) + (if m i=none then (X a-X b)/2 else 0) := by
    cases hm : m i <;> simp [maskScore,emit]
    ring
  simp_rw [he,sum_add_distrib]
  congr 1
  rw [← sum_filter,sum_const]
  simp [active,nsmul_eq_mul]
  ring

/-- The mark indicators have the expected count under the mark law. -/
theorem mask_count_centered (p : W → ℝ) (a b : W) (hp : IsPmf p) (hab : a ≠ b) :
    ∑ m, maskLaw p a b m *
      ((if m=none then (1:ℝ) else 0) - maskLaw p a b none) = 0 := by
  classical
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul,maskLaw_sum p a b hab hp.2,one_mul,
    mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,sub_self]

omit [Fintype W] [DecidableEq W] in
theorem mask_count_sum (θ : ℝ) {n : ℕ} (m : Fin n → Option W) :
    (∑ i, ((if m i=none then (1:ℝ) else 0)-θ)) =
      ((active m).card:ℝ)-(n:ℝ)*θ := by
  classical
  simp [sum_sub_distrib,sum_boole,active,nsmul_eq_mul]

/-- For sufficiently many draws, a set of marks of probability at least
one half has many active coins and a central conditional mean. -/
theorem good_masks (p X : W → ℝ) (hp : IsPmf p)
    (a b : W) (hab : a ≠ b) (ha : 0 < p a) (hb : 0 < p b)
    (hm : ∑ w, p w*X w = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (1/2:ℝ) ≤ eventProb (maskLaw p a b) n (fun m =>
        |∑ i, maskScore X a b (m i)| ≤ K*Real.sqrt n ∧
        (n:ℝ)*maskLaw p a b none/2 ≤ ((active m).card:ℝ)) := by
  classical
  let q := maskLaw p a b
  let θ := q none
  have hθ : 0 < θ := mask_active_pos p a b ha hb
  have hq : IsPmf q := ⟨maskLaw_nonneg p a b hp.1,maskLaw_sum p a b hab hp.2⟩
  obtain ⟨K,hK,hscore⟩ := centered_sqrt_typical q (maskScore X a b) hq
    (by rw [mask_score_mean p X a b hab,hm])
  obtain ⟨J,hJ,hcount⟩ := centered_sqrt_typical q
    (fun m => (if m=none then (1:ℝ) else 0)-θ) hq
    (mask_count_centered p a b hp hab)
  obtain ⟨N,hN⟩ := exists_nat_ge ((2*J/θ)^2)
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n hn hnpos
  have hnR : (0:ℝ) < n := by exact_mod_cast hnpos
  have hN' : (2*J/θ)^2 ≤ (n:ℝ) := hN.trans (by exact_mod_cast hn)
  have hroot : 2*J/θ ≤ Real.sqrt n := by
    have hs := Real.sq_sqrt hnR.le
    have hp' : 0 ≤ 2*J/θ := by positivity
    nlinarith [Real.sqrt_nonneg (n:ℝ)]
  have hth : J*Real.sqrt n ≤ (n:ℝ)*θ/2 := by
    have h := (div_le_iff₀ hθ).mp hroot
    have hs := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (n:ℝ))
    nlinarith [Real.sq_sqrt hnR.le]
  let A : (Fin n → Option W) → Prop := fun m => |∑ i, maskScore X a b (m i)| ≤ K*Real.sqrt n
  let B : (Fin n → Option W) → Prop := fun m =>
    |((active m).card:ℝ)-(n:ℝ)*θ| ≤ J*Real.sqrt n
  have hA : (3/4:ℝ) ≤ eventProb q n A := hscore n hnpos
  have hB : (3/4:ℝ) ≤ eventProb q n B := by
    simpa only [B,mask_count_sum] using hcount n hnpos
  have hboth : (1/2:ℝ) ≤ eventProb q n (fun m => A m ∧ B m) := by
    have he : eventProb q n A + eventProb q n B ≤ 1 +
        eventProb q n (fun m => A m ∧ B m) := by
      rw [← eventProb_univ q n hq]
      unfold eventProb
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro m _
      have hw := tupleLikelihood_nonneg q n m hq.1
      by_cases ha : A m <;> by_cases hb : B m <;> simp [ha,hb]
      linarith
    linarith
  refine hboth.trans ?_
  apply ExactMLFiniteRisk.positive_event_mono _ _ _ _ hq.1
  intro m _ h
  refine ⟨h.1,?_⟩
  have hc := (abs_le.mp h.2).1
  change (n:ℝ)*θ/2 ≤ ((active m).card:ℝ)
  linarith

end Mask

/-- For central conditional mean and a linear number of fair coins, a
central integer coin count places the total score in one positive interval. -/
theorem choose_central_count (K θ d : ℝ) (hK : 0 < K) (hθ : 0 < θ) (hd : 0 < d) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (n:ℝ)*θ/2 ≤ (m:ℝ) → ∀ μ : ℝ, |μ| ≤ K*Real.sqrt n →
      ∃ k : ℕ, 0 < k ∧ k < m ∧
        |(k:ℝ)-(m:ℝ)/2| ≤ J*Real.sqrt m ∧
        0 ≤ μ+((k:ℝ)-(m:ℝ)/2)*d ∧ μ+((k:ℝ)-(m:ℝ)/2)*d < d := by
  let J := (K/d)*Real.sqrt (2/θ)+1
  have hJ : 0 < J := by dsimp [J]; positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (max ((8*K/(d*θ))^2) (8/θ))
  refine ⟨J,hJ,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n hn hnpos
  intro m hm μ hμ
  have hnR : (0:ℝ) < n := by exact_mod_cast hnpos
  have hN' : max ((8*K/(d*θ))^2) (8/θ) ≤ (n:ℝ) := hN.trans (by exact_mod_cast hn)
  have hn4 : 8/θ ≤ (n:ℝ) := (le_max_right _ _).trans hN'
  have h4 : (4:ℝ) ≤ m := by
    have hh := (div_le_iff₀ hθ).mp hn4
    linarith
  have hmR : 0 < (m:ℝ) := by linarith
  have hroot : 8*K/(d*θ) ≤ Real.sqrt n := by
    have hh : (8*K/(d*θ))^2 ≤ (n:ℝ) := (le_max_left _ _).trans hN'
    have hs := Real.sq_sqrt hnR.le
    have hz : 0 ≤ 8*K/(d*θ) := by positivity
    nlinarith [Real.sqrt_nonneg (n:ℝ)]
  have hKroot : 8*K*Real.sqrt n ≤ d*θ*(n:ℝ) := calc
    _ ≤ (Real.sqrt n*(d*θ))*Real.sqrt n :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos hd hθ)).mp hroot) (Real.sqrt_nonneg _)
    _ = _ := by
      calc
        _ = d*θ*(Real.sqrt n)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hnR.le]
  have hμ4 : |μ|/d ≤ (m:ℝ)/4 := by
    apply (div_le_iff₀ hd).mpr
    have hh := mul_le_mul_of_nonneg_right hm hd.le
    nlinarith
  let u := (m:ℝ)/2-μ/d
  have habs : |μ/d| ≤ (m:ℝ)/4 := by rwa [abs_div,abs_of_pos hd]
  have hu0 : 0 < u := by
    dsimp [u]
    linarith [(abs_le.mp habs).2]
  have hu1 : u+1 ≤ (m:ℝ) := by
    dsimp [u]
    linarith [(abs_le.mp habs).1]
  let k := ⌈u⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr hu0
  have hlo : u ≤ (k:ℝ) := Nat.le_ceil u
  have hhi : (k:ℝ) < u+1 := Nat.ceil_lt_add_one hu0.le
  have hkm : k < m := by
    exact_mod_cast hhi.trans_le hu1
  have hscore : 0 ≤ μ+((k:ℝ)-(m:ℝ)/2)*d ∧ μ+((k:ℝ)-(m:ℝ)/2)*d < d := by
    have hh1 := mul_le_mul_of_nonneg_right hlo hd.le
    have hh2 := mul_lt_mul_of_pos_right hhi hd
    have he : u*d = (m:ℝ)/2*d-μ := by
      dsimp [u]
      field_simp
    rw [he] at hh1
    rw [add_mul,he,one_mul] at hh2
    constructor <;> linarith
  have hdev : |(k:ℝ)-(m:ℝ)/2| ≤ |μ|/d+1 := by
    have hh := abs_le.mp (le_refl |μ/d|)
    rw [abs_div,abs_of_pos hd] at hh
    dsimp [u] at hlo hhi
    apply abs_le.mpr
    constructor <;> linarith
  have hsqrt : Real.sqrt n ≤ Real.sqrt (2/θ)*Real.sqrt m := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2/θ)]
    apply Real.sqrt_le_sqrt
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hθ).mpr (by linarith)
  have hone : 1 ≤ Real.sqrt m := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ m by linarith)
  refine ⟨k,hk,hkm,?_,hscore⟩
  apply hdev.trans
  dsimp [J]
  have hh := div_le_div_of_nonneg_right hμ hd.le
  have hss := mul_le_mul_of_nonneg_left hsqrt (div_nonneg hK.le hd.le)
  rw [show K*Real.sqrt n/d = (K/d)*Real.sqrt n by ring] at hh
  linarith

section Lower
variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- The mass of any chosen masked count contributes to the interval
containing its score. -/
theorem chosen_count_mass (X : W → ℝ) (a b : W) (n : ℕ)
    (m : Fin n → Option W) (k : ℕ)
    (h : 0 ≤ (∑ i, maskScore X a b (m i)) +
      ((k:ℝ)-((active m).card:ℝ)/2)*(X a-X b) ∧
      (∑ i, maskScore X a b (m i)) +
      ((k:ℝ)-((active m).card:ℝ)/2)*(X a-X b) < X a-X b) :
    binomialMass (active m).card k ≤
      ∑ c : Fin n → Bool, if 0 ≤ ∑ i, X (emit a b (m i) (c i)) ∧
        (∑ i, X (emit a b (m i) (c i))) < X a-X b then coinRow n c else 0 := by
  classical
  rw [← maskedCount_mass (active m) k]
  simp only [Fintype.card_fin]
  apply sum_le_sum
  intro c _
  by_cases hc : maskedCount (active m) c = k
  · have hs := row_score_decomp X a b m c
    simp only [Rat.smul_def,Rat.cast_natCast,hc] at hs
    have hm := mask_score_sum X a b m
    have he : (∑ i, X (emit a b (m i) (c i))) =
        (∑ i, maskScore X a b (m i)) +
        ((k:ℝ)-((active m).card:ℝ)/2)*(X a-X b) := by
      rw [hs,hm]
      ring
    rw [he]
    simp [hc,h,coinRow]
  · simp only [hc,ite_false]
    split_ifs <;> simp [coinRow]

/-- The missing local lower estimate, without a lattice assumption or
Berry--Esseen: a centered nonconstant finite iid score has mass of order
at least n^(-1/2) in one fixed positive interval. -/
theorem finite_iid_interval_lower (p X : W → ℝ) (hp : IsPmf p)
    (a b : W) (ha : 0 < p a) (hb : 0 < p b) (hd : 0 < X a-X b)
    (hm : ∑ w, p w*X w = 0) :
    ∃ c h : ℝ, 0 < c ∧ 0 < h ∧ ∀ᶠ n : ℕ in atTop,
      c / Real.sqrt ((n:ℝ)+1) ≤
        eventProb p n (fun r => 0 ≤ ∑ i, X (r i) ∧ (∑ i, X (r i)) < h) := by
  classical
  have hab : a ≠ b := by intro he; subst b; simp at hd
  let d := X a-X b
  let q := maskLaw p a b
  let θ := q none
  have hθ : 0 < θ := mask_active_pos p a b ha hb
  have hq : IsPmf q := ⟨maskLaw_nonneg p a b hp.1,maskLaw_sum p a b hab hp.2⟩
  obtain ⟨K,hK,hgood⟩ := good_masks p X hp a b hab ha hb hm
  obtain ⟨J,hJ,hchoose⟩ := choose_central_count K θ d hK hθ hd
  obtain ⟨c,hc,hbin⟩ := fair_binomial_lower J hJ.le
  refine ⟨c/2,d,by positivity,hd,?_⟩
  filter_upwards [hgood,hchoose] with n hgoodn hchoosen
  let E : (Fin n → W) → Prop := fun r => 0 ≤ ∑ i, X (r i) ∧ (∑ i, X (r i)) < d
  let Good : (Fin n → Option W) → Prop := fun m =>
    |∑ i, maskScore X a b (m i)| ≤ K*Real.sqrt n ∧
      (n:ℝ)*θ/2 ≤ ((active m).card:ℝ)
  have hcond (m : Fin n → Option W) (hm : Good m) :
      c / Real.sqrt ((n:ℝ)+1) ≤
        ∑ c' : Fin n → Bool, if E (emitRow a b (m,c')) then coinRow n c' else 0 := by
    obtain ⟨k,hk,hkm,hdev,hscore⟩ := hchoosen (active m).card hm.2
      (∑ i, maskScore X a b (m i)) hm.1
    have hmp : 0 < (active m).card := by omega
    have hmr : 0 < ((active m).card:ℝ) := by exact_mod_cast hmp
    have hmle : (active m).card ≤ n := by
      simpa using card_le_univ (active m)
    have hle : ((active m).card:ℝ) ≤ (n:ℝ)+1 := by
      have hh : ((active m).card:ℝ) ≤ n := by exact_mod_cast hmle
      linarith
    exact (div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr hmr)
      (Real.sqrt_le_sqrt hle)).trans
      ((hbin _ k hk hkm hdev).trans (chosen_count_mass X a b n m k hscore))
  have hpush : eventProb p n E =
      ∑ t : (Fin n → Option W) × (Fin n → Bool),
        if E (emitRow a b t) then pairRow p a b t else 0 := by
    unfold eventProb
    calc
      _ = ∑ r : Fin n → W, ∑ t : (Fin n → Option W) × (Fin n → Bool),
          if emitRow a b t = r ∧ E r then pairRow p a b t else 0 := by
        apply sum_congr rfl
        intro r _
        by_cases h : E r
        · simp only [h, and_true, ↓reduceIte]
          exact (row_emit_mass p a b hab n r).symm
        · simp [h]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        rw [sum_eq_single_of_mem (emitRow a b t) (mem_univ _)]
        · simp
        · intro r _ hr
          simp [Ne.symm hr]
  have hfactor : eventProb p n E =
      ∑ m : Fin n → Option W, maskRow p a b m *
        (∑ c' : Fin n → Bool, if E (emitRow a b (m,c')) then coinRow n c' else 0) := by
    rw [hpush,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro m _
    rw [mul_sum]
    apply sum_congr rfl
    intro c' _
    by_cases h : E (emitRow a b (m,c')) <;> simp [h,pairRow]
  have hlow : (c / Real.sqrt ((n:ℝ)+1)) * eventProb q n Good ≤ eventProb p n E := by
    rw [hfactor]
    unfold eventProb
    rw [mul_sum]
    apply sum_le_sum
    intro m _
    have hw : 0 ≤ maskRow p a b m := weight_nonneg _ (fun _ => hq.1) m
    by_cases h : Good m
    · simp only [h,ite_true]
      change c / Real.sqrt ((n:ℝ)+1) * maskRow p a b m ≤ _
      rw [mul_comm (c / Real.sqrt ((n:ℝ)+1))]
      exact mul_le_mul_of_nonneg_left (hcond m h) hw
    · simp only [h,ite_false,mul_zero]
      apply mul_nonneg hw
      apply sum_nonneg
      intro c' _
      split_ifs <;> simp [coinRow]
  have hlast := mul_le_mul_of_nonneg_left hgoodn
    (div_nonneg hc.le (Real.sqrt_nonneg ((n:ℝ)+1)))
  change c / Real.sqrt ((n:ℝ)+1) * (1/2:ℝ) ≤
      c / Real.sqrt ((n:ℝ)+1) * eventProb q n Good at hlast
  change c/2 / Real.sqrt ((n:ℝ)+1) ≤ eventProb p n E
  calc
    _ = c / Real.sqrt ((n:ℝ)+1) * (1/2:ℝ) := by ring
    _ ≤ _ := hlast.trans hlow

end Lower

#print axioms fair_binomial_lower
#print axioms centered_sqrt_typical
#print axioms good_masks
#print axioms choose_central_count
#print axioms finite_iid_interval_lower
end AssemblyP1.ExactMLIntervalLower
