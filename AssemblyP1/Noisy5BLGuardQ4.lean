import AssemblyP1.Noisy5BLGuardQ3

/-!
# Closing the `(Q)` chain (#506 milestone 3, exactly `epsilon = 1/20`)

This module continues `AssemblyP1/Noisy5BLGuardQ3.lean`.  At `h = L` it
formalizes, in order:

1. `Qhat_j <= A_j` over the balanced group `qGroup`, where `A_j` is the group
   average of the per-read statistic `Z*` about the true letter mean;
2. the block factorization of the group average: its second moment about the
   true mean is `Var(Z*)/m`;
3. Chebyshev for one group, giving `Pr[A_j - E Z* > tau_Q] <= G_Q/(49(u+2))`;
4. the binomial tail
   `C(G_Q, G_Q/2+1) q^(G_Q/2+1) <= 2^-(u+2)` for every `u >= 3`.

Exactly `epsilon = 1/20`; no other noise rate is considered.  No `sorry`,
`admit` or `axiom` is used.
-/

namespace AssemblyP1.Noisy5BLGuardQ4

open Finset
open scoped BigOperators
open AssemblyP1.Noisy5BLGuardCore
open AssemblyP1.Noisy5BLGuardRandom
open AssemblyP1.Noisy5BLGuardRandomRepair
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLGuardConc
open AssemblyP1.Noisy5BLGuardLag
open AssemblyP1.Noisy5BLGuardQ2
open AssemblyP1.Noisy5BLGuardQ3
open AssemblyP1.NoisyReadModel
open AssemblyP1.Noisy5AdjacentLower
open AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions
open AssemblyP1.FiniteReadRecovery

noncomputable section

/-! ## 0. The group average of a one-read statistic -/

/-- The average of a one-coordinate statistic `f` over a group `s` of indices. -/
noncomputable def groupAvg {ι : Type*} {n : ℕ} (f : ι → ℝ) (r : Fin n → ι)
    (s : Finset (Fin n)) : ℝ :=
  (1 / (s.card : ℝ)) * ∑ i ∈ s, f (r i)

/-- Congruence of `avgP` in the integrand. -/
theorem avgP_congr {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    {f g : (Fin n → W) → ℝ} (h : ∀ r, f r = g r) : avgP p f = avgP p g := by
  unfold avgP
  exact Finset.sum_congr rfl (fun r _ => by rw [h r])

/-! ## 1. `Qhat_j <= A_j` over a group -/

/-- The group average `A_j` of the per-read statistic `Z*` about the true
letter mean `mLetter`. -/
noncomputable def groupA {L n : ℕ} (S : DNAGenome) (r : Fin n → DNARead L)
    (s : Finset (Fin n)) : ℝ :=
  groupAvg (Zstar S) r s

/-- For a finite set, the sample variance about the sample mean is at most the
mean square about any centre `c`. -/
theorem sum_sq_sub_mean_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (c : ℝ) :
    ∑ i ∈ s, (x i - (1 / (s.card : ℝ)) * ∑ i ∈ s, x i) ^ 2 ≤
      ∑ i ∈ s, (x i - c) ^ 2 := by
  classical
  by_cases hm : (s.card : ℝ) = 0
  · have hcard : s.card = 0 := by exact_mod_cast hm
    have hempty : s = ∅ := Finset.card_eq_zero.mp hcard
    simp [hempty]
  set m : ℝ := (s.card : ℝ) with hmdef
  have hmne : m ≠ 0 := by rw [hmdef]; exact hm
  set xbar : ℝ := (1 / m) * ∑ i ∈ s, x i with hxbardef
  have hxbar : m * xbar = ∑ i ∈ s, x i := by
    rw [hxbardef]
    field_simp
  have hsum0 : ∑ i ∈ s, (x i - xbar) = 0 := by
    rw [Finset.sum_sub_distrib, ← hxbar, Finset.sum_const, nsmul_eq_mul, sub_self]
  have hmain : ∑ i ∈ s, (x i - c) ^ 2 =
      ∑ i ∈ s, (x i - xbar) ^ 2 + m * (xbar - c) ^ 2 := by
    have hsplit : ∀ i ∈ s, (x i - c) ^ 2 =
        (x i - xbar) ^ 2 + 2 * (x i - xbar) * (xbar - c) + (xbar - c) ^ 2 := by
      intro i _
      ring
    calc ∑ i ∈ s, (x i - c) ^ 2
        = ∑ i ∈ s, ((x i - xbar) ^ 2 + 2 * (x i - xbar) * (xbar - c) +
            (xbar - c) ^ 2) := Finset.sum_congr rfl hsplit
      _ = ∑ i ∈ s, (x i - xbar) ^ 2 +
            ∑ i ∈ s, 2 * (x i - xbar) * (xbar - c) +
            ∑ i ∈ s, (xbar - c) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = ∑ i ∈ s, (x i - xbar) ^ 2 +
            2 * (xbar - c) * ∑ i ∈ s, (x i - xbar) +
            ∑ i ∈ s, (xbar - c) ^ 2 := by
          have h2 : ∑ i ∈ s, 2 * (x i - xbar) * (xbar - c) =
              2 * (xbar - c) * ∑ i ∈ s, (x i - xbar) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          rw [h2]
      _ = ∑ i ∈ s, (x i - xbar) ^ 2 + m * (xbar - c) ^ 2 := by
          rw [hsum0, Finset.sum_const, nsmul_eq_mul]
          ring
  rw [hmain]
  have hnonneg : 0 ≤ m * (xbar - c) ^ 2 := by positivity
  linarith

/-- **Item 1**: the group statistic `Qhat_j` is at most the group average
`A_j` of `Z*` about the true mean. -/
theorem groupQhat_le_groupA {L n : ℕ} (S : DNAGenome) (r : Fin n → DNARead L)
    (s : Finset (Fin n)) :
    groupQhat r s ≤ groupA S r s := by
  classical
  unfold groupQhat groupA
  have hletter : ∀ a : DNA,
      ∑ i ∈ s, ((readCount (r i) a : ℝ) - groupXbar r s a) ^ 2 ≤
        ∑ i ∈ s, ((readCount (r i) a : ℝ) - mLetter S L a) ^ 2 :=
    fun a => sum_sq_sub_mean_le s (fun i => (readCount (r i) a : ℝ))
      (mLetter S L a)
  calc (1 / (s.card : ℝ)) *
        ∑ i ∈ s, ∑ a : DNA, ((readCount (r i) a : ℝ) - groupXbar r s a) ^ 2
      = (1 / (s.card : ℝ)) *
          ∑ a : DNA, ∑ i ∈ s, ((readCount (r i) a : ℝ) - groupXbar r s a) ^ 2 := by
        rw [Finset.sum_comm]
    _ ≤ (1 / (s.card : ℝ)) *
          ∑ a : DNA, ∑ i ∈ s, ((readCount (r i) a : ℝ) - mLetter S L a) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun a _ => hletter a)
    _ = (1 / (s.card : ℝ)) * ∑ i ∈ s, Zstar S (r i) := by
        rw [Finset.sum_comm]
        rfl

/-- **Item 1**, in `Qhat_j` form: for every `j`, `Qhat_j <= A_j`. -/
theorem Qhat_le_groupA {L n u : ℕ} (S : DNAGenome) (r : Fin n → DNARead L)
    (j : Fin (GQ u)) :
    Qhat u r j ≤ groupA S r (qGroup n (GQ u) j.val) :=
  groupQhat_le_groupA S r (qGroup n (GQ u) j.val)

/-! ## 2. Block factorization: the second moment of the group average -/

/-- Centring a group average: subtracting `c` is averaging the centred values. -/
theorem groupAvg_sub_const {ι : Type*} {n : ℕ} (f : ι → ℝ) (r : Fin n → ι)
    (s : Finset (Fin n)) (c : ℝ) (hm : (s.card : ℝ) ≠ 0) :
    groupAvg f r s - c = (1 / (s.card : ℝ)) * ∑ i ∈ s, (f (r i) - c) := by
  unfold groupAvg
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- **Item 2** (block factorization for one group): if every coordinate has
the same law `p` and `c = E f`, then the second moment of the group average
about `c` is the one-read variance divided by the group size. -/
theorem avgP_groupAvg_centered_sq {W : Type*} [Fintype W] {n : ℕ} (p : W → ℝ)
    (hp : IsPmf p) (q : Fin n → W → ℝ) (hq : ∀ i, q i = p) (f : W → ℝ)
    (s : Finset (Fin n)) (hm : (s.card : ℝ) ≠ 0) (c : ℝ)
    (hc : ∑ w, p w * f w = c) :
    avgP q (fun r => (groupAvg f r s - c) ^ 2) =
      (1 / (s.card : ℝ)) * ((∑ w, p w * (f w) ^ 2) - c ^ 2) := by
  classical
  set u : Fin n → W → ℝ := fun i w => if i ∈ s then (f w - c) else 0 with hu
  have hq_pmf : ∀ i, IsPmf (q i) := fun i => by rw [hq i]; exact hp
  have hpoint : ∀ r, groupAvg f r s - c = (1 / (s.card : ℝ)) * ∑ i, u i (r i) := by
    intro r
    rw [groupAvg_sub_const f r s c hm, hu, Finset.sum_ite_mem, Finset.univ_inter]
  have hcentered : ∀ i, ∑ w, q i w * u i w = 0 := by
    intro i
    by_cases hi : i ∈ s
    · rw [hu]
      simp only [hi, ite_true]
      rw [hq i]
      have hsplit : ∑ w, p w * (f w - c) = ∑ w, p w * f w - c * ∑ w, p w := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro w _
        ring
      rw [hsplit, hc, hp.2]
      ring
    · rw [hu]
      simp [hi]
  have hV : ∑ w, p w * (f w - c) ^ 2 = (∑ w, p w * (f w) ^ 2) - c ^ 2 := by
    have h : ∀ w, p w * (f w - c) ^ 2 =
        p w * (f w) ^ 2 - 2 * c * (p w * f w) + c ^ 2 * p w := by
      intro w
      ring
    simp_rw [h]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hp.2, hc]
    ring
  have hsum : ∑ i, ∑ w, q i w * (u i w) ^ 2 =
      ∑ i ∈ s, ∑ w, p w * (f w - c) ^ 2 := by
    have hfun : ∀ i, (∑ w, q i w * (u i w) ^ 2) =
        if i ∈ s then (∑ w, p w * (f w - c) ^ 2) else 0 := by
      intro i
      by_cases hi : i ∈ s
      · rw [ite_eq_left hi, hu]
        simp only [hi, ite_true]
        rw [hq i]
      · rw [ite_eq_right hi, hu]
        simp [hi]
    simp_rw [hfun, Finset.sum_ite_mem, Finset.univ_inter]
  calc avgP q (fun r => (groupAvg f r s - c) ^ 2)
      = avgP q (fun r => ((1 / (s.card : ℝ)) * ∑ i, u i (r i)) ^ 2) :=
        avgP_congr q (fun r => by rw [hpoint r])
    _ = (1 / (s.card : ℝ)) ^ 2 * avgP q (fun r => (∑ i, u i (r i)) ^ 2) := by
        have hpow : (fun r : Fin n → W =>
            ((1 / (s.card : ℝ)) * ∑ i, u i (r i)) ^ 2) =
            (fun r : Fin n → W =>
              (1 / (s.card : ℝ)) ^ 2 * (∑ i, u i (r i)) ^ 2) := by
          funext r
          ring
        rw [hpow, avgP_mul]
    _ = (1 / (s.card : ℝ)) ^ 2 * ∑ i, ∑ w, q i w * (u i w) ^ 2 := by
        rw [avgP_sq_sum q hq_pmf u hcentered]
    _ = (1 / (s.card : ℝ)) ^ 2 * ∑ i ∈ s, ∑ w, p w * (f w - c) ^ 2 := by
        rw [hsum]
    _ = (1 / (s.card : ℝ)) * ((∑ w, p w * (f w) ^ 2) - c ^ 2) := by
        rw [hV, Finset.sum_const, nsmul_eq_mul]
        field_simp

/-- **Item 2** for the noisy law: the second moment of `A_j` about `E Z*` is
`Var(Z*)/m`, where `m` is the group size. -/
theorem avgP_noisy_groupA_centered_sq {L n : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (s : Finset (Fin n)) (hm : (s.card : ℝ) ≠ 0) :
    avgP (fun _ : Fin n => noisy5Law S L)
        (fun r => (groupA S r s - 29 * (L : ℝ) / 300) ^ 2) =
      (1 / (s.card : ℝ)) * varNoisy (L := L) S (Zstar (L := L) S) := by
  have hc : ∑ w, noisy5Law S L w * Zstar (L := L) S w = 29 * (L : ℝ) / 300 := by
    simpa [AssemblyP1.Noisy5BLGuardRandom.expect] using expect_Zstar (L := L) S hSL
  have h := avgP_groupAvg_centered_sq (noisy5Law S L) (noisy5Law_isPmf S L)
    (fun _ : Fin n => noisy5Law S L) (fun _ => rfl) (Zstar (L := L) S) s hm
    (29 * (L : ℝ) / 300) hc
  unfold groupA
  rw [h]
  unfold varNoisy AssemblyP1.Noisy5BLGuardRandom.expect
  rw [hc]

/-! ## 3. Chebyshev for one group -/

/-- The iid event probability is the product expectation of the indicator. -/
theorem eventProb_eq_avgP {W : Type*} [Fintype W] (p : W → ℝ) (n : ℕ)
    (E : (Fin n → W) → Prop) [DecidablePred E] :
    eventProb p n E = avgP (fun _ : Fin n => p) (fun r => if E r then (1 : ℝ) else 0) := by
  classical
  unfold eventProb avgP tupleLikelihood
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : E t <;> simp [h]

/-- Monotonicity of `avgP`. -/
theorem avgP_le {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (hp : ∀ i, IsPmf (p i)) {f g : (Fin n → W) → ℝ} (h : ∀ r, f r ≤ g r) :
    avgP p f ≤ avgP p g := by
  unfold avgP
  apply Finset.sum_le_sum
  intro r _
  exact mul_le_mul_of_nonneg_left (h r)
    (Finset.prod_nonneg (fun i _ => (hp i).1 (r i)))

/-- Markov's inequality for `avgP`: for a nonnegative `Y` and `t > 0`,
`Pr[t <= Y] <= E Y / t`. -/
theorem avgP_indicator_le {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (hp : ∀ i, IsPmf (p i)) (Y : (Fin n → W) → ℝ) (hY : ∀ r, 0 ≤ Y r)
    {t : ℝ} (ht : 0 < t) :
    avgP p (fun r => if t ≤ Y r then (1 : ℝ) else 0) ≤ avgP p Y / t := by
  rw [le_div_iff₀ ht]
  have hpt : ∀ r, (if t ≤ Y r then (1 : ℝ) else 0) * t ≤ Y r := by
    intro r
    by_cases h : t ≤ Y r
    · rw [ite_eq_left h, one_mul]
      exact h
    · rw [ite_eq_right h, zero_mul]
      exact hY r
  calc avgP p (fun r => if t ≤ Y r then (1 : ℝ) else 0) * t
      = avgP p (fun r => (if t ≤ Y r then (1 : ℝ) else 0) * t) := by
        rw [show (fun r => (if t ≤ Y r then (1 : ℝ) else 0) * t) =
            (fun r => t * (if t ≤ Y r then (1 : ℝ) else 0)) by
          funext r
          ring,
          avgP_mul]
        ring
    _ ≤ avgP p Y := avgP_le p hp hpt

/-- **Item 3**: Chebyshev for one group.  If the group has size `m` with
`n <= 2 G_Q m`, then
`Pr[A_j - E Z* > tau_Q] <= G_Q/(49(u+2))`. -/
theorem avgP_bad_group_le {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (s : Finset (Fin n)) (hm : (s.card : ℝ) ≠ 0) (hn : 0 < n)
    (hmn : (n : ℝ) ≤ 2 * (GQ u : ℝ) * (s.card : ℝ)) :
    avgP (fun _ : Fin n => noisy5Law S L)
        (fun r => if 29 * (L : ℝ) / 300 + tauQ L n u < groupA S r s then
          (1 : ℝ) else 0) ≤
      (GQ u : ℝ) / (49 * ((u : ℝ) + 2)) := by
  classical
  have hL : 0 < L := by rw [← hSL]; exact S.len_pos
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hL
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmpos : (0 : ℝ) < (s.card : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hm)
  have htau0 : 0 ≤ tauQ L n u := tauQ_nonneg L n u
  have htau2pos : 0 < tauQ L n u ^ 2 := by
    rw [tauQ_sq]
    positivity
  have hbad : ∀ r : Fin n → DNARead L,
      (if 29 * (L : ℝ) / 300 + tauQ L n u < groupA S r s then (1 : ℝ) else 0) ≤
        (if tauQ L n u ^ 2 ≤ (groupA S r s - 29 * (L : ℝ) / 300) ^ 2 then
          (1 : ℝ) else 0) := by
    intro r
    by_cases h : 29 * (L : ℝ) / 300 + tauQ L n u < groupA S r s
    · have h2 : tauQ L n u ^ 2 ≤ (groupA S r s - 29 * (L : ℝ) / 300) ^ 2 := by
        have hle : tauQ L n u ≤ groupA S r s - 29 * (L : ℝ) / 300 := by linarith
        nlinarith [sq_nonneg (groupA S r s - 29 * (L : ℝ) / 300 - tauQ L n u),
          sq_nonneg (tauQ L n u)]
      rw [ite_eq_left h, ite_eq_left h2]
    · rw [ite_eq_right h]
      split <;> norm_num
  calc avgP (fun _ : Fin n => noisy5Law S L)
        (fun r => if 29 * (L : ℝ) / 300 + tauQ L n u < groupA S r s then
          (1 : ℝ) else 0)
      ≤ avgP (fun _ : Fin n => noisy5Law S L)
          (fun r => if tauQ L n u ^ 2 ≤
            (groupA S r s - 29 * (L : ℝ) / 300) ^ 2 then (1 : ℝ) else 0) :=
        avgP_le _ (fun _ => noisy5Law_isPmf S L) hbad
    _ ≤ avgP (fun _ : Fin n => noisy5Law S L)
          (fun r => (groupA S r s - 29 * (L : ℝ) / 300) ^ 2) / tauQ L n u ^ 2 :=
        avgP_indicator_le _ (fun _ => noisy5Law_isPmf S L) _ (fun r => sq_nonneg _) htau2pos
    _ = ((1 / (s.card : ℝ)) * varNoisy (L := L) S (Zstar (L := L) S)) /
          tauQ L n u ^ 2 := by
        rw [avgP_noisy_groupA_centered_sq S hSL s hm]
    _ ≤ ((1 / (s.card : ℝ)) * ((L : ℝ) ^ 2 / 2)) / tauQ L n u ^ 2 := by
        apply div_le_div_of_nonneg_right _ htau2pos.le
        apply mul_le_mul_of_nonneg_left (varNoisy_Zstar_le S hSL)
        positivity
    _ ≤ (GQ u : ℝ) / (49 * ((u : ℝ) + 2)) := by
        rw [tauQ_sq]
        have hu2 : ((u : ℝ) + 2) ≠ 0 := by positivity
        have hL2 : (L : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hL0
        field_simp
        have hu : ((u + 2 : ℕ) : ℝ) = (u : ℝ) + 2 := by push_cast; ring
        nlinarith [hmn, hmpos, hu]

/-- The arithmetic `G_Q/(49(u+2)) <= 1/4` for `u >= 1`. -/
theorem GQ_div_le_quarter (u : ℕ) (hu : 1 ≤ u) :
    (GQ u : ℝ) / (49 * ((u : ℝ) + 2)) ≤ 1 / 4 := by
  unfold GQ
  have hG : ((6 * u + 25 : ℕ) : ℝ) = 6 * (u : ℝ) + 25 := by push_cast; ring
  rw [hG]
  rw [div_le_iff₀ (by positivity)]
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  nlinarith

/-! ## 4. The binomial tail for all `u >= 3` -/

/-- **Item 4**: `C(G_Q, G_Q/2+1) q^(G_Q/2+1) <= 2^-(u+2)` with
`q = G_Q/(49(u+2))`, for every `u >= 3`.  This closes the finite range
`u = 3..500` of the earlier verifier. -/
theorem binom_tail_le (u : ℕ) (hu : 3 ≤ u) :
    (Nat.choose (GQ u) (GQ u / 2 + 1) : ℝ) *
        ((GQ u : ℝ) / (49 * ((u : ℝ) + 2))) ^ (GQ u / 2 + 1) ≤
      (1 / 2 : ℝ) ^ (u + 2) := by
  have hG : GQ u = 6 * u + 25 := rfl
  have hk : GQ u / 2 + 1 = 3 * u + 13 := by unfold GQ; omega
  have hGcast : (GQ u : ℝ) = 6 * (u : ℝ) + 25 := by unfold GQ; push_cast; ring
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast (le_trans (by norm_num) hu)
  have hq0 : 0 ≤ (GQ u : ℝ) / (49 * ((u : ℝ) + 2)) := by positivity
  have hq_le : (GQ u : ℝ) / (49 * ((u : ℝ) + 2)) ≤ 43 / 245 := by
    rw [hGcast, div_le_iff₀ (by positivity)]
    have hu3 : (3 : ℝ) ≤ u := by exact_mod_cast hu
    nlinarith
  have hchoose : (Nat.choose (GQ u) (GQ u / 2 + 1) : ℝ) ≤ (2 : ℝ) ^ (GQ u) := by
    exact_mod_cast Nat.choose_le_two_pow (GQ u) (GQ u / 2 + 1)
  have hpow : ((GQ u : ℝ) / (49 * ((u : ℝ) + 2))) ^ (GQ u / 2 + 1) ≤
      (43 / 245 : ℝ) ^ (GQ u / 2 + 1) :=
    pow_le_pow_left₀ hq0 hq_le _
  refine (mul_le_mul hchoose hpow (by positivity) (by positivity)).trans ?_
  rw [hk, hG]
  have hstep : (2 : ℝ) ^ 7 ≤ (245 / 43 : ℝ) ^ 3 := by norm_num
  have hmain : ∀ d : ℕ,
      (2 : ℝ) ^ (7 * (3 + d) + 27) ≤ (245 / 43 : ℝ) ^ (3 * (3 + d) + 13) := by
    intro d
    induction d with
    | zero => norm_num
    | succ d ih =>
        have e1 : 7 * (3 + (d + 1)) + 27 = (7 * (3 + d) + 27) + 7 := by ring
        have e2 : 3 * (3 + (d + 1)) + 13 = (3 * (3 + d) + 13) + 3 := by ring
        rw [e1, e2,
          show (2 : ℝ) ^ ((7 * (3 + d) + 27) + 7) =
            2 ^ (7 * (3 + d) + 27) * 2 ^ 7 from pow_add _ _ _,
          show (245 / 43 : ℝ) ^ ((3 * (3 + d) + 13) + 3) =
            (245 / 43) ^ (3 * (3 + d) + 13) * (245 / 43) ^ 3 from pow_add _ _ _]
        calc (2 : ℝ) ^ (7 * (3 + d) + 27) * 2 ^ 7
            ≤ (245 / 43 : ℝ) ^ (3 * (3 + d) + 13) * 2 ^ 7 :=
              mul_le_mul_of_nonneg_right ih (by positivity)
          _ ≤ (245 / 43 : ℝ) ^ (3 * (3 + d) + 13) * (245 / 43) ^ 3 :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
  have hd : (2 : ℝ) ^ (7 * u + 27) ≤ (245 / 43 : ℝ) ^ (3 * u + 13) := by
    obtain ⟨d, rfl⟩ : ∃ d, u = 3 + d := ⟨u - 3, by omega⟩
    exact hmain d
  have hinv : (43 / 245 : ℝ) ^ (3 * u + 13) ≤ 1 / 2 ^ (7 * u + 27) := by
    rw [show (43 / 245 : ℝ) = (245 / 43)⁻¹ by norm_num, inv_pow, one_div]
    exact inv_anti₀ (by positivity) hd
  calc (2 : ℝ) ^ (6 * u + 25) * (43 / 245) ^ (3 * u + 13)
      ≤ (2 : ℝ) ^ (6 * u + 25) * (1 / 2 ^ (7 * u + 27)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (1 / 2 : ℝ) ^ (u + 2) := by
        rw [show 7 * u + 27 = 6 * u + 25 + (u + 2) by ring, pow_add]
        rw [show (1 / 2 : ℝ) ^ (u + 2) = 1 / 2 ^ (u + 2) by rw [div_pow, one_pow]]
        field_simp
        rw [← pow_add, ← pow_add]

end

end AssemblyP1.Noisy5BLGuardQ4
