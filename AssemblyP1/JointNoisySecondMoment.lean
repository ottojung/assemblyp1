import AssemblyP1.NoisyRecovery

/-! Uniform-in-read-length inverse-channel second-moment separation.
The two laws may be arbitrary clean PMFs; singleton structure is needed
only later to relate a coordinate gap to unknown-length reconstruction. -/
namespace AssemblyP1.JointNoisySecondMoment

open Finset FiniteReadRecovery NoisyReadModel NoisyRecovery
open ResearchQuestions SourceFaithfulIs
open scoped Classical BigOperators

/-- Unnormalised one-letter inverse statistic second moment. -/
noncomputable def baseSecond (ε : ℝ) (x a : DNA) : ℝ :=
  ∑ y : DNA, baseChannel ε x y * (inverseBase ε y a)^2

theorem baseSecond_formula (ε : ℝ) (x a : DNA) :
    baseSecond ε x a =
      if x=a then (signal ε)^2+ε*(1-ε) else (ε/3)*(1-ε/3) := by
  fin_cases x <;> fin_cases a <;>
    simp [baseSecond,baseChannel,inverseBase,signal,Fin.sum_univ_succ] <;> ring

noncomputable def rawMomentBound (ε : ℝ) : ℝ :=
  max ((signal ε)^2+ε*(1-ε)) ((ε/3)*(1-ε/3))

theorem baseSecond_le (ε : ℝ) (x a : DNA) :
    baseSecond ε x a ≤ rawMomentBound ε := by
  rw [baseSecond_formula]
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem baseSecond_nonneg (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) (x a : DNA) :
    0≤baseSecond ε x a :=
  Finset.sum_nonneg (fun y _ => mul_nonneg (baseChannel_nonneg ε h0 h1 x y) (sq_nonneg _))

/-- Exact factorization by independent noise across coordinates. -/
theorem conditional_second (ε : ℝ) {L : ℕ} (x a : DNARead L) :
    (∑ y : DNARead L, readChannel ε x y * (inverseRead ε y a)^2) =
      ∏ i : Fin L, baseSecond ε (x i) (a i) := by
  unfold baseSecond
  rw [← NoisyReadModel.sum_product]
  apply Finset.sum_congr rfl
  intro y _
  unfold readChannel inverseRead
  simp_rw [pow_two,← Finset.prod_mul_distrib]

theorem conditional_second_le (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    {L : ℕ} (x a : DNARead L) :
    (∑ y : DNARead L, readChannel ε x y * (inverseRead ε y a)^2) ≤
      (rawMomentBound ε)^L := by
  rw [conditional_second]
  calc
    _ ≤ ∏ _i : Fin L, rawMomentBound ε :=
      Finset.prod_le_prod₀ (fun i _ => baseSecond_nonneg ε h0 h1 (x i) (a i))
        (fun i _ => baseSecond_le ε (x i) (a i))
    _ = _ := by simp

theorem marginal_second_le (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    {L : ℕ} (p : DNARead L → ℝ) (hp : IsPmf p) (a : DNARead L) :
    (∑ y : DNARead L, transform ε p y * (inverseRead ε y a)^2) ≤
      (rawMomentBound ε)^L := by
  unfold transform
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,← Finset.mul_sum]
  calc
    _ ≤ ∑ x : DNARead L, p x * (rawMomentBound ε)^L :=
      Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_left (conditional_second_le ε h0 h1 x a) (hp.1 x))
    _ = _ := by rw [← Finset.sum_mul,hp.2,one_mul]

/-- The expectation gap of an arbitrary statistic is controlled by its
two second moments, without a worst-case range bound. -/
theorem moment_hellinger {W : Type*} [Fintype W] (p q f : W → ℝ)
    (hp : IsPmf p) (hq : IsPmf q) :
    (∑ y, (p y-q y)*f y)^2 ≤
      4*(1-hellinger p q)*((∑ y, p y*(f y)^2)+(∑ y, q y*(f y)^2)) := by
  let a := fun y => Real.sqrt (p y)-Real.sqrt (q y)
  let b := fun y => (Real.sqrt (p y)+Real.sqrt (q y))*f y
  have hab (y : W) : a y*b y=(p y-q y)*f y := by
    dsimp [a,b]
    calc
      _ = ((Real.sqrt (p y))^2-(Real.sqrt (q y))^2)*f y := by ring
      _ = _ := by rw [Real.sq_sqrt (hp.1 y),Real.sq_sqrt (hq.1 y)]
  have ha : (∑ y, (a y)^2)=2-2*hellinger p q :=
    hellinger_sq_identity p q hp.1 hq.1 hp.2 hq.2
  have hb : (∑ y, (b y)^2) ≤
      2*((∑ y, p y*(f y)^2)+(∑ y, q y*(f y)^2)) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    have h : (Real.sqrt (p y)+Real.sqrt (q y))^2≤2*(p y+q y) := by
      nlinarith [Real.sq_sqrt (hp.1 y),Real.sq_sqrt (hq.1 y),
        sq_nonneg (Real.sqrt (p y)-Real.sqrt (q y))]
    dsimp [b]
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simp_rw [hab] at hc
  rw [ha] at hc
  have hnon : 0≤2-2*hellinger p q := by linarith [hellinger_le_one p q hp hq]
  exact hc.trans ((mul_le_mul_of_nonneg_left hb hnon).trans_eq (by ring))

/-- A stronger, variance-sensitive substitute for coordinate_gap_bound.
No positivity of individual noisy outcomes is assumed. -/
theorem coordinate_gap_second (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    (hne : ε≠3/4) {L : ℕ} (p q : DNARead L → ℝ)
    (hp : IsPmf p) (hq : IsPmf q) (x : DNARead L) :
    (signal ε^L*(p x-q x))^2 ≤
      8*(rawMomentBound ε)^L*
        (1-hellinger (transform ε p) (transform ε q)) := by
  let P := transform ε p
  let Q := transform ε q
  have hP := transform_isPmf ε h0 h1 p hp
  have hQ := transform_isPmf ε h0 h1 q hq
  have hc := moment_hellinger P Q (fun y => inverseRead ε y x) hP hQ
  have he : (∑ y, (P y-Q y)*inverseRead ε y x) =
      signal ε^L*(p x-q x) := by
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    rw [reconstruct_coordinate ε hne p x,reconstruct_coordinate ε hne q x]
    ring
  rw [he] at hc
  have hm1 := marginal_second_le ε h0 h1 p hp x
  have hm2 := marginal_second_le ε h0 h1 q hq x
  have hρ : 0≤1-hellinger P Q := sub_nonneg.mpr (hellinger_le_one P Q hP hQ)
  have hs : (∑ y, P y*(inverseRead ε y x)^2)+(∑ y,Q y*(inverseRead ε y x)^2)
      ≤ 2*(rawMomentBound ε)^L := by linarith
  exact hc.trans ((mul_le_mul_of_nonneg_left hs (by positivity : 0≤4*(1-hellinger P Q))).trans_eq (by ring))

noncomputable def varianceBase (ε : ℝ) : ℝ := rawMomentBound ε/(signal ε)^2

theorem coordinate_gap_normalized (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    (hne : ε≠3/4) {L : ℕ} (p q : DNARead L → ℝ)
    (hp : IsPmf p) (hq : IsPmf q) (x : DNARead L) :
    (p x-q x)^2 ≤ 8*(varianceBase ε)^L*
      (1-hellinger (transform ε p) (transform ε q)) := by
  have hs : signal ε≠0 := by unfold signal; intro h; apply hne; linarith
  have hd : 0<(signal ε^L)^2 := sq_pos_of_ne_zero (pow_ne_zero L hs)
  have h := coordinate_gap_second ε h0 h1 hne p q hp hq x
  rw [mul_pow] at h
  apply le_of_mul_le_mul_left _ hd
  unfold varianceBase
  rw [div_pow,← pow_mul (signal ε) 2 L,show 2*L=L*2 by omega,pow_mul (signal ε) L 2]
  calc
    _ ≤ 8*(rawMomentBound ε)^L*(1-hellinger (transform ε p) (transform ε q)) := h
    _ = _ := by field_simp [hd.ne']

#print axioms conditional_second
#print axioms marginal_second_le
#print axioms moment_hellinger
#print axioms coordinate_gap_normalized
end AssemblyP1.JointNoisySecondMoment
