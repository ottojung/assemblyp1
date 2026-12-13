import AssemblyP1.EmpiricalDivergence
import AssemblyP1.AssemblyMinimax
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Jensen

/-! Generic finite-distribution information lemmas for the #506 lower bounds.

This module formalizes items 1-4 of the `ln L` plan in
`docs/research/noisy5-full-length-lower-506.md` §4:

1. tensorization of the categorical divergence over iid reads;
2. convexity of the divergence in its second argument (KL to a mixture);
3. the mutual-information bound by average pairwise divergence;
4. Fano's inequality for a uniform finite hypothesis.

Everything is stated for finite-support distributions in the same
`IsPmf`/`tupleLikelihood` vocabulary as milestone 1. No 5%-noise-specific
constant appears here; the two-defect KL computation is the remaining
noise-specific input.
-/

namespace AssemblyP1.StatisticalFano

open Finset FiniteReadRecovery EmpiricalDivergence
open scoped Classical BigOperators

variable {W : Type*} [Fintype W]

/-! ## Elementary pmf facts -/

theorem IsPmf.le_one {p : W → ℝ} (hp : IsPmf p) (w : W) : p w ≤ 1 := by
  have h := Finset.single_le_sum (f := p) (fun i _ => hp.1 i) (Finset.mem_univ w)
  simpa [hp.2] using h

theorem IsPmf.mix {ι : Type*} [Fintype ι] {π : ι → ℝ} (hπ0 : ∀ j, 0 ≤ π j)
    (hπ1 : ∑ j, π j = 1) {q : ι → W → ℝ} (hq : ∀ j, IsPmf (q j)) :
    IsPmf (fun w => ∑ j, π j * q j w) := by
  constructor
  · intro w
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hπ0 j) ((hq j).1 w))
  · rw [Finset.sum_comm]
    calc ∑ j : ι, ∑ w : W, π j * q j w
        = ∑ j : ι, π j * ∑ w : W, q j w := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
      _ = ∑ j : ι, π j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [(hq j).2, mul_one]
      _ = 1 := hπ1

/-! ## Entropy -/

/-- Shannon entropy of a finite real vector, in nats, with the convention
`0 log 0 = 0` supplied by `Real.negMulLog`. -/
noncomputable def entropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (p i)

theorem entropy_eq_neg_sum_mul_log {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    entropy p = -∑ i, p i * Real.log (p i) := by
  unfold entropy Real.negMulLog
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem entropy_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : IsPmf p) :
    0 ≤ entropy p := by
  unfold entropy
  exact Finset.sum_nonneg (fun i _ =>
    Real.negMulLog_nonneg (hp.1 i) (IsPmf.le_one hp i))

/-- Every pmf has entropy at most `log` of the size of its support universe. -/
theorem entropy_le_log_card {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : IsPmf p) :
    entropy p ≤ Real.log (Fintype.card ι) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := hι
    simp [entropy]
  set s : Finset ι := Finset.univ.filter (fun i => p i ≠ 0) with hs
  have hmem : ∀ i ∈ s, (p i)⁻¹ ∈ Set.Ioi (0 : ℝ) := by
    intro i hi
    exact inv_pos.2 ((hp.1 i).lt_of_ne' (Finset.mem_filter.mp hi).2)
  have hsum : ∑ i ∈ s, p i = 1 := by
    rw [← hp.2]
    exact Finset.sum_subset (Finset.subset_univ s) (by
      intro i _ hi
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact not_not.mp hi)
  have hjensen := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum
    (t := s) (w := p) (p := fun i => (p i)⁻¹) (fun i _ => hp.1 i) hsum hmem
  have hleft : (∑ i ∈ s, p i • Real.log ((p i)⁻¹)) = entropy p := by
    rw [entropy]
    rw [← Finset.sum_subset (Finset.subset_univ s)]
    · apply Finset.sum_congr rfl
      intro i hi
      have hpos : 0 < p i := (hp.1 i).lt_of_ne' (Finset.mem_filter.mp hi).2
      rw [smul_eq_mul, Real.log_inv, Real.negMulLog]
      ring
    · intro i _ hi
      have hpi : p i = 0 := by simpa [hs] using hi
      simp [hpi]
  have hright : Real.log (∑ i ∈ s, p i • (p i)⁻¹) = Real.log ((s.card : ℕ) : ℝ) := by
    have h : ∑ i ∈ s, p i • (p i)⁻¹ = (s.card : ℝ) := by
      rw [Finset.sum_congr rfl (fun i hi => by
        rw [smul_eq_mul, mul_inv_cancel₀ (Finset.mem_filter.mp hi).2])]
      simp
    rw [h]
  have hcard : ((s.card : ℕ) : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Finset.card_le_univ s
  have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    rintro h
    rw [h] at hsum
    simp at hsum)
  rw [hleft, hright] at hjensen
  refine hjensen.trans (Real.log_le_log (by positivity) hcard)

/-- Binary entropy is at most `log 2`. -/
theorem binEntropy_le_log_two (x : ℝ) : Real.binEntropy x ≤ Real.log 2 :=
  Real.binEntropy_le_log_two

/-! ## Tensorization of the divergence -/

omit [Fintype W] in
theorem tupleLikelihood_cons {p : W → ℝ} {n : ℕ} (w : W) (t : Fin n → W) :
    tupleLikelihood p (n + 1) (Fin.cons w t) = p w * tupleLikelihood p n t := by
  simp [tupleLikelihood, Fin.prod_univ_succ]

theorem sum_fin_succ {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : (Fin (n + 1) → W) → M) :
    ∑ t : Fin (n + 1) → W, f t = ∑ w : W, ∑ u : Fin n → W, f (Fin.cons w u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => W)) f, Fintype.sum_prod_type]
  simp [Fin.consEquiv]

/-- The weighted tuple sum that appears in the tensorization proof. -/
theorem sum_tuple_mul_sum {p g : W → ℝ} (hp : IsPmf p) (n : ℕ) :
    ∑ t : Fin n → W, (∏ i, p (t i)) * (∑ i, g (t i)) =
      (n : ℝ) * ∑ w : W, p w * g w := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_fin_succ]
      have hprod (w : W) (u : Fin n → W) :
          (∏ i : Fin (n + 1), p ((Fin.cons w u : Fin (n + 1) → W) i)) =
            p w * ∏ i, p (u i) := by
        simp [Fin.prod_univ_succ]
      have hsum (w : W) (u : Fin n → W) :
          (∑ i : Fin (n + 1), g ((Fin.cons w u : Fin (n + 1) → W) i)) =
            g w + ∑ i, g (u i) := by
        simp [Fin.sum_univ_succ]
      simp_rw [hprod, hsum, mul_add, Finset.sum_add_distrib]
      have hpoweq : ∑ u : Fin n → W, ∏ i, p (u i) = 1 :=
        (sum_tupleLikelihood p n).trans (by rw [hp.2, one_pow])
      have h1 : ∑ w : W, ∑ u : Fin n → W, (p w * ∏ i, p (u i)) * g w =
          ∑ w : W, p w * g w := by
        apply Finset.sum_congr rfl
        intro w _
        rw [← Finset.sum_mul]
        have hinner : ∑ u : Fin n → W, p w * ∏ i, p (u i) = p w := by
          rw [← Finset.mul_sum, hpoweq, mul_one]
        rw [hinner]
      have h2 : ∑ w : W, ∑ u : Fin n → W, (p w * ∏ i, p (u i)) * ∑ i, g (u i) =
          (n : ℝ) * ∑ w : W, p w * g w := by
        rw [show ∑ w : W, ∑ u : Fin n → W, (p w * ∏ i, p (u i)) * ∑ i, g (u i)
            = ∑ u : Fin n → W, (∏ i, p (u i)) * ∑ i, g (u i) from by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro u _
          rw [← Finset.sum_mul, ← Finset.sum_mul, hp.2, one_mul]]
        exact ih
      rw [h1, h2]
      push_cast
      ring

/-- Marginalizing a product law at one fixed coordinate. -/
theorem sum_tuple_mul_single {p g : W → ℝ} (hp : IsPmf p) (n : ℕ) (i : Fin n) :
    ∑ t : Fin n → W, (∏ j, p (t j)) * g (t i) = ∑ w : W, p w * g w := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      rw [sum_fin_succ]
      have hprod (w : W) (u : Fin n → W) :
          (∏ j : Fin (n + 1), p ((Fin.cons w u : Fin (n + 1) → W) j)) =
            p w * ∏ j, p (u j) := by
        simp [Fin.prod_univ_succ]
      have hpoweq : ∑ u : Fin n → W, ∏ j, p (u j) = 1 :=
        (sum_tupleLikelihood p n).trans (by rw [hp.2, one_pow])
      match i with
      | ⟨0, _⟩ =>
          simp only [hprod]
          calc ∑ w : W, ∑ u : Fin n → W, (p w * ∏ j, p (u j)) * g w
              = ∑ w : W, p w * g w * (∑ u : Fin n → W, ∏ j, p (u j)) := by
                apply Finset.sum_congr rfl
                intro w _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro u _
                ring
            _ = ∑ w : W, p w * g w := by simp [hpoweq]
      | ⟨k + 1, hk⟩ =>
          have hk' : k < n := by omega
          simp only [hprod]
          calc ∑ w : W, ∑ u : Fin n → W, (p w * ∏ j, p (u j)) * g (u ⟨k, hk'⟩)
              = ∑ w : W, p w * (∑ u : Fin n → W, (∏ j, p (u j)) * g (u ⟨k, hk'⟩)) := by
                apply Finset.sum_congr rfl
                intro w _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro u _
                ring
            _ = ∑ w : W, p w * (∑ a : W, p a * g a) := by rw [ih ⟨k, hk'⟩]
            _ = ∑ a : W, p a * g a := by rw [← Finset.sum_mul, hp.2, one_mul]

/-- Tensorization of the categorical divergence over `n` iid reads. -/
theorem divergence_tupleLikelihood {p q : W → ℝ} (hp : IsPmf p) (hq : IsPmf q)
    (hpos : ∀ w, 0 < q w) (n : ℕ) :
    divergence (tupleLikelihood p n) (tupleLikelihood q n) = n * divergence p q := by
  classical
  have hqne : ∀ w, q w ≠ 0 := fun w => (hpos w).ne'
  have hP : ∑ t : Fin n → W, ∏ i, p (t i) = 1 :=
    (sum_tupleLikelihood p n).trans (by rw [hp.2, one_pow])
  have hQ : ∑ t : Fin n → W, ∏ i, q (t i) = 1 :=
    (sum_tupleLikelihood q n).trans (by rw [hq.2, one_pow])
  have hterm : ∀ t : Fin n → W,
      (∏ i, p (t i)) * (Real.log (∏ i, p (t i)) - Real.log (∏ i, q (t i))) =
        (∏ i, p (t i)) * ∑ i, (Real.log (p (t i)) - Real.log (q (t i))) := by
    intro t
    by_cases hall : ∀ i, p (t i) ≠ 0
    · rw [Real.log_prod (fun i _ => hall i),
        Real.log_prod (fun i _ => hqne (t i))]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hz : ∏ j, p (t j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      simp [hz]
  have hdiv : divergence (tupleLikelihood p n) (tupleLikelihood q n) =
      ∑ t : Fin n → W,
        (∏ i, p (t i)) * (Real.log (∏ i, p (t i)) - Real.log (∏ i, q (t i))) := by
    unfold divergence scalarKL tupleLikelihood
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hP, hQ]
    ring
  rw [hdiv]
  simp_rw [hterm]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n,
      ∑ t : Fin n → W, (∏ j, p (t j)) * (Real.log (p (t i)) - Real.log (q (t i))) =
        divergence p q := by
    intro i
    rw [divergence_eq_log p q hp hq]
    exact sum_tuple_mul_single (g := fun w => Real.log (p w) - Real.log (q w)) hp n i
  simp_rw [hinner]
  simp [Finset.sum_const, nsmul_eq_mul]


/-! ## Convexity in the second argument -/

/-- `KL(p || sum_j pi_j q_j) <= sum_j pi_j KL(p || q_j)`: the divergence is
convex in its second argument (Jensen for `log`). -/
theorem divergence_le_average {ι : Type*} [Fintype ι] {π : ι → ℝ}
    (hπ0 : ∀ j, 0 ≤ π j) (hπ1 : ∑ j, π j = 1) {q : ι → W → ℝ}
    (hq : ∀ j, IsPmf (q j)) (hqpos : ∀ j w, 0 < q j w) (d : ι) :
    divergence (q d) (fun w => ∑ j, π j * q j w) ≤
      ∑ j, π j * divergence (q d) (q j) := by
  classical
  have hqd := hq d
  have hmix := IsPmf.mix hπ0 hπ1 hq
  have hrhs : ∑ j, π j * divergence (q d) (q j) =
      ∑ w, q d w * ∑ j, π j * (Real.log (q d w) - Real.log (q j w)) := by
    calc ∑ j, π j * divergence (q d) (q j)
        = ∑ j, π j * ∑ w, q d w * (Real.log (q d w) - Real.log (q j w)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [divergence_eq_log (q d) (q j) hqd (hq j)]
      _ = ∑ w, q d w * ∑ j, π j * (Real.log (q d w) - Real.log (q j w)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro w _
          apply Finset.sum_congr rfl
          intro j _
          ring
  rw [divergence_eq_log (q d) (fun w => ∑ j, π j * q j w) hqd hmix, hrhs]
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (hqd.1 w)
  have hlog : ∑ j, π j * Real.log (q j w) ≤ Real.log (∑ j, π j * q j w) := by
    have h := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum
      (t := Finset.univ) (w := π) (p := fun j => q j w)
      (fun j _ => hπ0 j) hπ1 (fun j _ => hqpos j w)
    simpa [smul_eq_mul] using h
  have hA : ∑ j, π j * (Real.log (q d w) - Real.log (q j w)) =
      Real.log (q d w) - ∑ j, π j * Real.log (q j w) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, one_mul]
  rw [hA]
  linarith

/-! ## Mutual information -/

/-- Mutual information between the uniform hypothesis and `n` iid reads,
written as the average divergence from each hypothesis law to the mixture. -/
noncomputable def mutualInformation {ι : Type*} [Fintype ι] (π : ι → ℝ)
    (q : ι → W → ℝ) (n : ℕ) : ℝ :=
  ∑ d, π d * divergence (tupleLikelihood (q d) n)
    (fun t => ∑ e, π e * tupleLikelihood (q e) n t)

/-- The mutual-information bound by average pairwise divergence. -/
theorem mutualInformation_le_average_pairwise_kl {ι : Type*} [Fintype ι]
    {π : ι → ℝ} (hπ0 : ∀ j, 0 ≤ π j) (hπ1 : ∑ j, π j = 1)
    {q : ι → W → ℝ} (hq : ∀ j, IsPmf (q j)) (hqpos : ∀ j w, 0 < q j w) (n : ℕ) :
    mutualInformation π q n ≤
      (n : ℝ) * ∑ d, ∑ e, π d * π e * divergence (q d) (q e) := by
  classical
  have htuple (e : ι) : IsPmf (tupleLikelihood (q e) n) :=
    AssemblyP1.AssemblyMinimax.tuple_pmf (q e) (hq e) n
  have htuplepos (e : ι) (t : Fin n → W) : 0 < tupleLikelihood (q e) n t := by
    unfold tupleLikelihood
    exact Finset.prod_pos (fun i _ => hqpos e (t i))
  unfold mutualInformation
  calc ∑ d, π d * divergence (tupleLikelihood (q d) n)
        (fun t => ∑ e, π e * tupleLikelihood (q e) n t)
      ≤ ∑ d, π d * ∑ e, π e * divergence (tupleLikelihood (q d) n)
          (tupleLikelihood (q e) n) := by
        apply Finset.sum_le_sum
        intro d _
        apply mul_le_mul_of_nonneg_left _ (hπ0 d)
        exact divergence_le_average hπ0 hπ1 htuple htuplepos d
    _ = ∑ d, π d * ∑ e, π e * ((n : ℝ) * divergence (q d) (q e)) := by
        apply Finset.sum_congr rfl
        intro d _
        congr 1
        apply Finset.sum_congr rfl
        intro e _
        rw [divergence_tupleLikelihood (hq d) (hq e) (hqpos e) n]
    _ = (n : ℝ) * ∑ d, ∑ e, π d * π e * divergence (q d) (q e) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring


/-! ## Fano's inequality for a uniform finite hypothesis -/

section Fano

variable {Ω : Type*} [Fintype Ω] {M : ℕ}

/-- The marginal read law of a uniform mixture over `M` hypotheses. -/
noncomputable def mixture (Q : Fin M → Ω → ℝ) (y : Ω) : ℝ :=
  ∑ e, (1 / (M : ℝ)) * Q e y

/-- The posterior over hypotheses given one observation. -/
noncomputable def posterior (Q : Fin M → Ω → ℝ) (y : Ω) (d : Fin M) : ℝ :=
  ((1 / (M : ℝ)) * Q d y) / mixture Q y

/-- Average divergence from each hypothesis law to the mixture. -/
noncomputable def klMixture (Q : Fin M → Ω → ℝ) : ℝ :=
  ∑ d, (1 / (M : ℝ)) * divergence (Q d) (mixture Q)

/-- Conditional entropy `H(D | Y)` of the uniform-prior joint law. -/
noncomputable def conditionalEntropy (Q : Fin M → Ω → ℝ) : ℝ :=
  -∑ y, ∑ d, ((1 / (M : ℝ)) * Q d y) *
    Real.log (((1 / (M : ℝ)) * Q d y) / mixture Q y)

/-- Average error of a decoder `hat` under the uniform-prior joint law. -/
noncomputable def errorProb (Q : Fin M → Ω → ℝ) (hat : Ω → Fin M) : ℝ :=
  ∑ d, ∑ y, (1 / (M : ℝ)) * Q d y * (if hat y = d then 0 else 1)

theorem mixture_nonneg {Q : Fin M → Ω → ℝ} (hQ : ∀ d, IsPmf (Q d)) (y : Ω) :
    0 ≤ mixture Q y := by
  unfold mixture
  exact Finset.sum_nonneg (fun d _ => mul_nonneg (by positivity) ((hQ d).1 y))

omit [Fintype Ω] in
theorem mixture_pos {Q : Fin M → Ω → ℝ} (hM : 0 < M)
    (hQpos : ∀ d y, 0 < Q d y) (y : Ω) : 0 < mixture Q y := by
  unfold mixture
  apply Finset.sum_pos
  · intro d _
    exact mul_pos (by positivity) (hQpos d y)
  · exact ⟨⟨0, hM⟩, Finset.mem_univ _⟩

theorem mixture_sum {Q : Fin M → Ω → ℝ} (hM : 0 < M)
    (hQ : ∀ d, IsPmf (Q d)) : ∑ y, mixture Q y = 1 := by
  unfold mixture
  rw [Finset.sum_comm]
  have hrow (d : Fin M) : ∑ y : Ω, (1 / (M : ℝ)) * Q d y = 1 / (M : ℝ) := by
    rw [← Finset.mul_sum, (hQ d).2, mul_one]
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem mixture_isPmf {Q : Fin M → Ω → ℝ} (hM : 0 < M)
    (hQ : ∀ d, IsPmf (Q d)) : IsPmf (mixture Q) :=
  ⟨mixture_nonneg hQ, mixture_sum hM hQ⟩

omit [Fintype Ω] in
theorem posterior_nonneg {Q : Fin M → Ω → ℝ} (hM : 0 < M)
    (hQpos : ∀ d y, 0 < Q d y) (y : Ω) (d : Fin M) :
    0 ≤ posterior Q y d := by
  unfold posterior
  exact div_nonneg (mul_nonneg (by positivity) (hQpos d y).le)
    (mixture_pos hM hQpos y).le

omit [Fintype Ω] in
theorem posterior_sum_one {Q : Fin M → Ω → ℝ} (hM : 0 < M)
    (hQpos : ∀ d y, 0 < Q d y) (y : Ω) :
    ∑ d, posterior Q y d = 1 := by
  unfold posterior
  rw [← Finset.sum_div]
  have hmix : ∑ d : Fin M, (1 / (M : ℝ)) * Q d y = mixture Q y := rfl
  rw [hmix]
  exact div_self (mixture_pos hM hQpos y).ne'

omit [Fintype Ω] in
theorem posterior_isPmf {Q : Fin M → Ω → ℝ} (hM : 0 < M)
    (hQpos : ∀ d y, 0 < Q d y) (y : Ω) : IsPmf (posterior Q y) :=
  ⟨posterior_nonneg hM hQpos y, posterior_sum_one hM hQpos y⟩

theorem conditionalEntropy_eq_sum_entropy {Q : Fin M → Ω → ℝ} (hM : 0 < M)
    (hQpos : ∀ d y, 0 < Q d y) :
    conditionalEntropy Q = ∑ y, mixture Q y * entropy (posterior Q y) := by
  unfold conditionalEntropy entropy posterior
  have hterm (y : Ω) :
      mixture Q y * ∑ d : Fin M,
          Real.negMulLog (((1 / (M : ℝ)) * Q d y) / mixture Q y) =
        -∑ d : Fin M, ((1 / (M : ℝ)) * Q d y) *
          Real.log (((1 / (M : ℝ)) * Q d y) / mixture Q y) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [Real.negMulLog]
    field_simp [(mixture_pos hM hQpos y).ne']
  simp_rw [hterm]
  rw [← Finset.sum_neg_distrib]

theorem klMixture_eq_log_sub_conditionalEntropy {Q : Fin M → Ω → ℝ} (hM : 0 < M)
    (hQ : ∀ d, IsPmf (Q d)) (hQpos : ∀ d y, 0 < Q d y) :
    klMixture Q = Real.log M - conditionalEntropy Q := by
  have hmix := mixture_isPmf hM hQ
  have hmixpos (y : Ω) : 0 < mixture Q y := mixture_pos hM hQpos y
  have hPpos (d : Fin M) (y : Ω) : 0 < (1 / (M : ℝ)) * Q d y :=
    mul_pos (by positivity) (hQpos d y)
  unfold klMixture conditionalEntropy
  calc ∑ d, (1 / (M : ℝ)) * divergence (Q d) (mixture Q)
      = ∑ d, (1 / (M : ℝ)) * ∑ y, Q d y *
          (Real.log (Q d y) - Real.log (mixture Q y)) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [divergence_eq_log (Q d) (mixture Q) (hQ d) hmix]
    _ = ∑ y, ∑ d, ((1 / (M : ℝ)) * Q d y) *
          (Real.log (Q d y) - Real.log (mixture Q y)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro d _
        ring
    _ = ∑ y, ∑ d, (((1 / (M : ℝ)) * Q d y) *
          Real.log (((1 / (M : ℝ)) * Q d y) / mixture Q y) +
            ((1 / (M : ℝ)) * Q d y) * Real.log M) := by
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro d _
        have hlogdiv := Real.log_div (hPpos d y).ne' (hmixpos y).ne'
        have hlogmul := Real.log_mul (by positivity : (1 / (M : ℝ)) ≠ 0) (hQpos d y).ne'
        have hinv : Real.log (1 / (M : ℝ)) = -Real.log M := by
          rw [one_div, Real.log_inv]
        rw [hlogdiv, hlogmul, hinv]
        ring
    _ = (∑ y, ∑ d, ((1 / (M : ℝ)) * Q d y) *
          Real.log (((1 / (M : ℝ)) * Q d y) / mixture Q y)) + Real.log M := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        simp_rw [← Finset.sum_mul]
        simp_rw [show ∀ y : Ω, (∑ d : Fin M, (1 / (M : ℝ)) * Q d y) = mixture Q y from
          fun y => rfl]
        rw [mixture_sum hM hQ, one_mul]
    _ = Real.log M - -∑ y, ∑ d, ((1 / (M : ℝ)) * Q d y) *
          Real.log (((1 / (M : ℝ)) * Q d y) / mixture Q y) := by
        rw [sub_neg_eq_add]
        exact add_comm _ _

/-! ### Entropy at one distinguished point -/

theorem entropy_eq_binEntropy_add {M : ℕ} {p : Fin M → ℝ} (hp : IsPmf p)
    (d0 : Fin M) :
    entropy p = Real.binEntropy (p d0) +
      (1 - p d0) * entropy (fun d : {d // d ≠ d0} => p d / (1 - p d0)) := by
  classical
  have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun d : Fin M => Real.negMulLog (p d)) d0
  have hsum_rest : (∑ d : {d // d ≠ d0}, p d) = 1 - p d0 := by
    have h := Fintype.sum_eq_add_sum_subtype_ne (fun d : Fin M => p d) d0
    rw [hp.2] at h
    linarith
  by_cases he : 1 - p d0 = 0
  · have hp0 : p d0 = 1 := by linarith
    have hothers : ∀ d : {d // d ≠ d0}, p d = 0 := by
      intro d
      have hnonneg := hp.1 d
      have hle : ∑ e : {e // e ≠ d0}, p e = 0 := by rw [hsum_rest, hp0]; ring
      have hsingle : p d ≤ ∑ e : {e // e ≠ d0}, p e :=
        Finset.single_le_sum (s := Finset.univ) (f := fun e : {e // e ≠ d0} => p e)
          (fun e _ => hp.1 e) (Finset.mem_univ d)
      rw [hle] at hsingle
      exact le_antisymm hsingle hnonneg
    have hent : entropy p = Real.binEntropy (p d0) := by
      rw [entropy, hsplit, hp0]
      simp [hothers, Real.binEntropy_one]
    rw [hent, he]
    simp
  · have hr : IsPmf (fun d : {d // d ≠ d0} => p d / (1 - p d0)) := by
      constructor
      · intro d
        exact div_nonneg (hp.1 d) (sub_nonneg.mpr (IsPmf.le_one hp d0))
      · rw [← Finset.sum_div, hsum_rest]
        field_simp
    have hdecomp : ∀ d : {d // d ≠ d0}, p d = (1 - p d0) * (p d / (1 - p d0)) := by
      intro d
      field_simp
    have hrest : ∑ d : {d // d ≠ d0}, Real.negMulLog (p d) =
        (∑ d : {d // d ≠ d0}, (p d / (1 - p d0))) * Real.negMulLog (1 - p d0) +
          (1 - p d0) * entropy (fun d : {d // d ≠ d0} => p d / (1 - p d0)) := by
      rw [entropy]
      calc ∑ d : {d // d ≠ d0}, Real.negMulLog (p d)
          = ∑ d : {d // d ≠ d0}, Real.negMulLog
              ((1 - p d0) * (p d / (1 - p d0))) := by
            apply Finset.sum_congr rfl
            intro d _
            conv_lhs => rw [hdecomp]
        _ = ∑ d : {d // d ≠ d0}, ((p d / (1 - p d0)) * Real.negMulLog (1 - p d0) +
              (1 - p d0) * Real.negMulLog (p d / (1 - p d0))) := by
            apply Finset.sum_congr rfl
            intro d _
            exact Real.negMulLog_mul _ _
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
    have hsumr : ∑ d : {d // d ≠ d0}, (p d / (1 - p d0)) = 1 := by
      rw [← Finset.sum_div, hsum_rest]
      field_simp
    rw [entropy, hsplit, hrest, hsumr, one_mul]
    have hbin := Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub (p d0)
    rw [hbin]
    ring

theorem entropy_le_binEntropy_add {M : ℕ} (hM : 0 < M) {p : Fin M → ℝ}
    (hp : IsPmf p) (d0 : Fin M) :
    entropy p ≤ Real.binEntropy (p d0) + (1 - p d0) * Real.log M := by
  classical
  by_cases he : 1 - p d0 = 0
  · have hp0 : p d0 = 1 := by linarith
    have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun d : Fin M => Real.negMulLog (p d)) d0
    have hothers : ∀ d : {d // d ≠ d0}, p d = 0 := by
      intro d
      have hsum : ∑ e : {e // e ≠ d0}, p e = 0 := by
        have h := Fintype.sum_eq_add_sum_subtype_ne (fun d : Fin M => p d) d0
        rw [hp.2, hp0] at h
        linarith
      have hsingle : p d ≤ ∑ e : {e // e ≠ d0}, p e :=
        Finset.single_le_sum (s := Finset.univ) (f := fun e : {e // e ≠ d0} => p e)
          (fun e _ => hp.1 e) (Finset.mem_univ d)
      rw [hsum] at hsingle
      exact le_antisymm hsingle (hp.1 d)
    have hent : entropy p = 0 := by
      rw [entropy, hsplit, hp0]
      simp [hothers, Real.negMulLog_zero]
    rw [hent, hp0]
    simp [Real.binEntropy_one]
  · have hepos : 0 < 1 - p d0 := lt_of_le_of_ne (sub_nonneg.mpr (IsPmf.le_one hp d0)) (Ne.symm he)
    have hr : IsPmf (fun d : {d // d ≠ d0} => p d / (1 - p d0)) := by
      constructor
      · intro d
        exact div_nonneg (hp.1 d) hepos.le
      · have hsum_rest : (∑ d : {d // d ≠ d0}, p d) = 1 - p d0 := by
          have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun d : Fin M => p d) d0
          rw [hp.2] at hsplit
          linarith
        rw [← Finset.sum_div, hsum_rest]
        field_simp
    have hcard : Fintype.card {d : Fin M // d ≠ d0} = M - 1 := by
      rw [Fintype.card_subtype]
      have hfilter : (Finset.univ.filter (fun d : Fin M => d ≠ d0)) = Finset.univ.erase d0 := by
        ext d
        simp [Ne]
      rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ d0), Finset.card_univ,
        Fintype.card_fin]
    have hlog : Real.log ((M - 1 : ℕ) : ℝ) ≤ Real.log (M : ℝ) := by
      rcases Nat.eq_zero_or_pos M with hM0 | hM1
      · omega
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hM1) with hM | hM
        · have : M = 1 := by omega
          subst this
          simp
        · apply Real.log_le_log
          · have hpos : 0 < M - 1 := by omega
            exact_mod_cast hpos
          · exact_mod_cast Nat.sub_le M 1
    have hlogcard : Real.log (Fintype.card {d : Fin M // d ≠ d0} : ℝ) ≤ Real.log (M : ℝ) := by
      rw [hcard]
      exact hlog
    have hent := entropy_eq_binEntropy_add hp d0
    rw [hent]
    have hbound : entropy (fun d : {d // d ≠ d0} => p d / (1 - p d0)) ≤ Real.log (M : ℝ) :=
      (entropy_le_log_card hr).trans hlogcard
    have hnonneg : 0 ≤ 1 - p d0 := hepos.le
    nlinarith [mul_le_mul_of_nonneg_left hbound hnonneg]


theorem errorProb_eq {Q : Fin M → Ω → ℝ} (hM : 0 < M)
    (hQpos : ∀ d y, 0 < Q d y) (hat : Ω → Fin M) :
    errorProb Q hat = ∑ y, mixture Q y * (1 - posterior Q y (hat y)) := by
  classical
  unfold errorProb
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  have hsplit := Fintype.sum_eq_add_sum_subtype_ne
    (fun d : Fin M => (1 / (M : ℝ)) * Q d y * (if hat y = d then 0 else 1)) (hat y)
  have hzero : (1 / (M : ℝ)) * Q (hat y) y * (if hat y = hat y then 0 else 1) = 0 := by
    simp
  have hrest : (∑ d : {d // d ≠ hat y},
        (1 / (M : ℝ)) * Q d y * (if hat y = d then 0 else 1)) =
      ∑ d : {d // d ≠ hat y}, (1 / (M : ℝ)) * Q d y := by
    apply Finset.sum_congr rfl
    intro d _
    have hne : hat y ≠ d := d.2.symm
    simp [hne]
  rw [hsplit, hzero, zero_add, hrest]
  have hsplit2 := Fintype.sum_eq_add_sum_subtype_ne
    (fun d : Fin M => (1 / (M : ℝ)) * Q d y) (hat y)
  have hmix : ∑ d : Fin M, (1 / (M : ℝ)) * Q d y = mixture Q y := rfl
  rw [hmix] at hsplit2
  have hsub : (∑ d : {d // d ≠ hat y}, (1 / (M : ℝ)) * Q d y) =
      mixture Q y - (1 / (M : ℝ)) * Q (hat y) y := by
    linarith
  rw [hsub]
  unfold posterior
  field_simp [(mixture_pos hM hQpos y).ne']

/-- Fano's inequality for a uniform finite hypothesis with a decoder `hat`:
`log M <= I(D;Y) + h(P_e) + P_e log M`, where `I(D;Y)` is written as the
average divergence to the mixture. -/
theorem fano_uniform {Q : Fin M → Ω → ℝ} (hM : 0 < M)
    (hQ : ∀ d, IsPmf (Q d)) (hQpos : ∀ d y, 0 < Q d y) (hat : Ω → Fin M) :
    Real.log M ≤ klMixture Q + Real.binEntropy (errorProb Q hat) +
      errorProb Q hat * Real.log M := by
  classical
  have hce := conditionalEntropy_eq_sum_entropy hM hQpos
  have hkl := klMixture_eq_log_sub_conditionalEntropy hM hQ hQpos
  have hperr := errorProb_eq hM hQpos hat
  have hbound : conditionalEntropy Q ≤ Real.binEntropy (errorProb Q hat) +
      errorProb Q hat * Real.log M := by
    rw [hce]
    have hmem (y : Ω) : posterior Q y (hat y) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨posterior_nonneg hM hQpos y _, ?_⟩
      have hsum := posterior_sum_one hM hQpos y
      exact (Finset.single_le_sum
        (fun d _ => posterior_nonneg hM hQpos y d)
        (Finset.mem_univ (hat y))).trans_eq hsum
    have hterm (y : Ω) : entropy (posterior Q y) ≤
        Real.binEntropy (posterior Q y (hat y)) +
          (1 - posterior Q y (hat y)) * Real.log M :=
      entropy_le_binEntropy_add hM (posterior_isPmf hM hQpos y) (hat y)
    calc ∑ y, mixture Q y * entropy (posterior Q y)
        ≤ ∑ y, mixture Q y * (Real.binEntropy (posterior Q y (hat y)) +
            (1 - posterior Q y (hat y)) * Real.log M) :=
          Finset.sum_le_sum (fun y _ =>
            mul_le_mul_of_nonneg_left (hterm y) (mixture_nonneg hQ y))
      _ = (∑ y, mixture Q y * Real.binEntropy (posterior Q y (hat y))) +
            Real.log M * errorProb Q hat := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib]
          congr 1
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul, hperr]
          ring
      _ ≤ Real.binEntropy (errorProb Q hat) + errorProb Q hat * Real.log M := by
          have hjensen := (Real.strictConcave_binEntropy.concaveOn).le_map_sum
            (t := Finset.univ) (w := mixture Q)
            (p := fun y => posterior Q y (hat y))
            (fun y _ => mixture_nonneg hQ y) (mixture_sum hM hQ) (fun y _ => hmem y)
          have hpostsum : ∑ y, mixture Q y * posterior Q y (hat y) = 1 - errorProb Q hat := by
            rw [hperr]
            simp_rw [mul_sub, mul_one]
            rw [Finset.sum_sub_distrib, mixture_sum hM hQ]
            ring
          have hjensen' : ∑ y, mixture Q y * Real.binEntropy (posterior Q y (hat y)) ≤
              Real.binEntropy (errorProb Q hat) := by
            have h := hjensen
            simp only [smul_eq_mul] at h
            rw [hpostsum, Real.binEntropy_one_sub] at h
            exact h
          nlinarith [hjensen']
  linarith

/-- The packaged Fano step used by the `ln L` lower bound:
if the average error is at most `1/8`, then
`(7/8) log M - h(1/8) <= I(D;Y)` in the average-divergence form. -/
theorem fano_mutualInformation {Q : Fin M → Ω → ℝ} (hM : 0 < M)
    (hQ : ∀ d, IsPmf (Q d)) (hQpos : ∀ d y, 0 < Q d y) (hat : Ω → Fin M)
    (hPe : errorProb Q hat ≤ 1 / 8) :
    (7 / 8) * Real.log M - Real.binEntropy (1 / 8) ≤ klMixture Q := by
  have hfano := fano_uniform hM hQ hQpos hat
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hPe0 : 0 ≤ errorProb Q hat := by
    unfold errorProb
    exact Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun y _ =>
      mul_nonneg (mul_nonneg (by positivity) (hQpos d y).le) (by split <;> norm_num)))
  have hh : Real.binEntropy (errorProb Q hat) ≤ Real.binEntropy (1 / 8) :=
    Real.binEntropy_strictMonoOn.monotoneOn
      ⟨hPe0, by linarith⟩ (by norm_num) hPe
  have hmul : errorProb Q hat * Real.log M ≤ (1 / 8) * Real.log M :=
    mul_le_mul_of_nonneg_right hPe hlog
  have hstep : Real.log M ≤ klMixture Q + Real.binEntropy (1 / 8) +
      (1 / 8) * Real.log M := by linarith
  linarith


/-- The Fano step for `n` iid reads: if a decoder on the tuple space has
average error at most `1/8`, then `(7/8) log M - h(1/8)` is bounded by the
average pairwise divergence of the one-read laws (times `n`). -/
theorem fano_average_pairwise_kl {M : ℕ} (hM : 0 < M) {q : Fin M → W → ℝ}
    (hq : ∀ d, IsPmf (q d)) (hqpos : ∀ d w, 0 < q d w) (n : ℕ)
    (hat : (Fin n → W) → Fin M)
    (hPe : errorProb (fun d t => tupleLikelihood (q d) n t) hat ≤ 1 / 8) :
    (7 / 8) * Real.log M - Real.binEntropy (1 / 8) ≤
      (n : ℝ) * ∑ d, ∑ e, (1 / (M : ℝ)) * (1 / (M : ℝ)) * divergence (q d) (q e) := by
  have hQ (d : Fin M) : IsPmf (fun t : Fin n → W => tupleLikelihood (q d) n t) :=
    AssemblyP1.AssemblyMinimax.tuple_pmf (q d) (hq d) n
  have hQpos (d : Fin M) (t : Fin n → W) : 0 < tupleLikelihood (q d) n t := by
    unfold tupleLikelihood
    exact Finset.prod_pos (fun i _ => hqpos d (t i))
  have hfano := fano_mutualInformation hM hQ hQpos hat hPe
  have hmi := mutualInformation_le_average_pairwise_kl
    (π := fun _ : Fin M => 1 / (M : ℝ))
    (fun _ => by positivity) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp) hq hqpos n
  have hEq : klMixture (fun d t => tupleLikelihood (q d) n t) =
      mutualInformation (fun _ : Fin M => 1 / (M : ℝ)) q n := rfl
  rw [hEq] at hfano
  exact hfano.trans hmi

/-- The same Fano step when every pairwise divergence is at most `K`:
`(7/8) log M - h(1/8) <= n K`. -/
theorem fano_of_pairwise_kl {M : ℕ} (hM : 0 < M) {q : Fin M → W → ℝ}
    (hq : ∀ d, IsPmf (q d)) (hqpos : ∀ d w, 0 < q d w) (n : ℕ)
    (hat : (Fin n → W) → Fin M)
    (hPe : errorProb (fun d t => tupleLikelihood (q d) n t) hat ≤ 1 / 8)
    {K : ℝ} (hKL : ∀ d e, divergence (q d) (q e) ≤ K) :
    (7 / 8) * Real.log M - Real.binEntropy (1 / 8) ≤ (n : ℝ) * K := by
  have h := fano_average_pairwise_kl hM hq hqpos n hat hPe
  have hsum : ∑ d : Fin M, ∑ e : Fin M,
      (1 / (M : ℝ)) * (1 / (M : ℝ)) * divergence (q d) (q e) ≤ K := by
    calc ∑ d : Fin M, ∑ e : Fin M,
          (1 / (M : ℝ)) * (1 / (M : ℝ)) * divergence (q d) (q e)
        ≤ ∑ d : Fin M, ∑ e : Fin M, (1 / (M : ℝ)) * (1 / (M : ℝ)) * K := by
          apply Finset.sum_le_sum
          intro d _
          apply Finset.sum_le_sum
          intro e _
          exact mul_le_mul_of_nonneg_left (hKL d e) (by positivity)
      _ = K := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
          field_simp
  calc (7 / 8) * Real.log M - Real.binEntropy (1 / 8)
      ≤ (n : ℝ) * ∑ d, ∑ e, (1 / (M : ℝ)) * (1 / (M : ℝ)) * divergence (q d) (q e) := h
    _ ≤ (n : ℝ) * K := mul_le_mul_of_nonneg_left hsum (by positivity)

#print axioms divergence_tupleLikelihood
#print axioms divergence_le_average
#print axioms mutualInformation_le_average_pairwise_kl
#print axioms fano_uniform
#print axioms fano_mutualInformation
#print axioms fano_average_pairwise_kl
#print axioms fano_of_pairwise_kl

end Fano

end AssemblyP1.StatisticalFano
