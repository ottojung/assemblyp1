import AssemblyP1.Noisy5UnrestrictedComparator
import AssemblyP1.CleanBoundaryL

/-! Full-length (`B = L`) lower bound at exactly 5% noise (milestone 3 of
#506, algorithm-independent part).

This file formalizes the `t` term of the two-point lower bound in
`docs/research/full-read-nstar-sharp-506.md` §3.2: the one-defect pair
`A^(L-1)C` versus `A^(L-1)G`, read through the 5% channel. Writing `P0`
for the all-`A` product law and `ZC`, `ZG` for the sums of the centred
one-coordinate likelihood-ratio increments (`57`, `1/57`, `1` ratios), the
two full-length laws are `P0 (1 + ZC/L)` and `P0 (1 + ZG/L)`. Hence, with
`q_G/P0 >= 1/57` and `w = E[(Z^C-Z^G)^2] = 1568/15` per coordinate,

  `KL(q_C || q_G) <= chi^2(q_C,q_G) <= 57 w / L`,

and binary testing forces `log (1/(4 delta)) <= (57 w / L) n` for every
`Feasible5` comparator with maximal error `<= delta`. In particular

  `(ln 2 / (3 * 57 w)) * L * log_2(1/delta) <= n`.

The `ln L` term of the note (Fano over two-defect spacings) is not
formalized here; see `docs/research/noisy5-full-length-lower-506.md` for
the precise remaining lemmas. No 5% upper bound, algorithm or runtime
bound is claimed.
-/

namespace AssemblyP1.Noisy5FullLengthLower

open Finset FiniteReadRecovery
open SourceFaithfulIs ResearchQuestions
open NoisyReadModel Noisy5AdjacentLower Noisy5UnrestrictedComparator CleanBoundaryL UnbridgeableIdentifiability
open ResearchPopulation FiniteReadRecoveryGenome ExactReadLikelihood EmpiricalDivergence
open scoped BigOperators Classical

/-- One-coordinate likelihood ratio `K_b(a)/K_A(a)` at 5% noise, for a
clean letter `b`. For `b = C` this is `ratio5`. -/
noncomputable def ratioB5 (b a : DNA) : ℝ :=
  baseChannel (1 / 20) b a / baseChannel (1 / 20) 0 a

/-- Centred increment of `ratioB5 b`. -/
noncomputable def incB5 (b a : DNA) : ℝ := ratioB5 b a - 1

/-- Sum of the centred `b` increments over a read. -/
noncomputable def ZB5 (b : DNA) {L : ℕ} (y : DNARead L) : ℝ := ∑ k : Fin L, incB5 b (y k)

/-- Sum of the centred `G` increments over a read. -/
noncomputable def ZG5 {L : ℕ} (y : DNARead L) : ℝ := ∑ k : Fin L, incB5 2 (y k)

/-- The difference increment `incC - incG`, whose read sum is `ZC - ZG`. -/
noncomputable def incD5 (a : DNA) : ℝ := inc5 a - incB5 2 a

/-- The difference of the two read sums, as a sum of difference increments. -/
theorem Z5_sub_ZG5 {L : ℕ} (y : DNARead L) :
    Z5 y - ZG5 y = ∑ k : Fin L, incD5 (y k) := by
  unfold Z5 ZG5 incD5
  rw [← Finset.sum_sub_distrib]

theorem baseChannel_zero_pos (a : DNA) : 0 < baseChannel (1 / 20) 0 a := by
  unfold baseChannel
  split_ifs <;> norm_num

/-- The 5% channel factors through the all-`A` channel and `ratioB5`. -/
theorem baseChannel_eq_base_mul_ratioB (b a : DNA) :
    baseChannel (1 / 20) b a = baseChannel (1 / 20) 0 a * ratioB5 b a := by
  unfold ratioB5
  rw [mul_div_cancel₀]
  exact (baseChannel_zero_pos a).ne'

/-- The one-`b` read has channel ratio `ratioB5 b` at the `b` position. -/
theorem readChannel_oneB (b : DNA) (L : ℕ) (k : Fin L) (y : DNARead L) :
    readChannel (1 / 20) (oneB b L k) y = base5 L y * ratioB5 b (y k) := by
  classical
  have hfac : ∀ i : Fin L,
      baseChannel (1 / 20) (oneB b L k i) (y i) =
        baseChannel (1 / 20) (allA L i) (y i) *
          (if i = k then ratioB5 b (y k) else 1) := by
    intro i
    by_cases hi : i = k
    · rw [hi]
      simp only [ite_true]
      have h1 : oneB b L k k = b := by simp [oneB]
      have h0 : allA L k = 0 := rfl
      rw [h1, h0]
      exact baseChannel_eq_base_mul_ratioB b (y k)
    · simp only [ite_eq_right hi, mul_one]
      have h1 : oneB b L k i = 0 := by simp [oneB, hi]
      have h0 : allA L i = 0 := rfl
      rw [h1, h0]
  unfold readChannel base5
  calc ∏ i : Fin L, baseChannel (1 / 20) (oneB b L k i) (y i)
      = ∏ i : Fin L, (baseChannel (1 / 20) (allA L i) (y i) *
          (if i = k then ratioB5 b (y k) else 1)) :=
        Finset.prod_congr rfl (fun i _ => hfac i)
    _ = (∏ i : Fin L, baseChannel (1 / 20) (allA L i) (y i)) *
          (∏ i : Fin L, (if i = k then ratioB5 b (y k) else 1)) :=
        Finset.prod_mul_distrib
    _ = _ := by
        rw [Finset.prod_ite_eq']
        simp only [Finset.mem_univ, ite_true]
        rfl

/-- Splitting a sum over all read words into the all-`A` word and the
single-`b` words. -/
theorem sum_allA_oneB (b : DNA) (hb : b ≠ 0) (L : ℕ) (f : DNARead L → ℝ)
    (hzero : ∀ w, w ≠ allA L → (∀ k : Fin L, w ≠ oneB b L k) → f w = 0) :
    ∑ w, f w = f (allA L) + ∑ k : Fin L, f (oneB b L k) := by
  have hnot : allA L ∉ Finset.univ.image (oneB b L) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨k, hk⟩
    exact allA_ne_oneB b hb L k hk.symm
  have hset : ∑ w, f w =
      (insert (allA L) (Finset.univ.image (oneB b L))).sum f := by
    exact (Finset.sum_subset (Finset.subset_univ _) (by
      intro w _ hw
      apply hzero w
      · intro h
        apply hw
        rw [h]
        exact Finset.mem_insert_self _ _
      · intro k h
        apply hw
        rw [h]
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))).symm
  rw [hset, Finset.sum_insert hnot]
  congr 1
  exact Finset.sum_image (f := f) (g := oneB b L) (s := Finset.univ)
    (fun a _ c _ h => oneB_injective b hb L h)

/-! ## The full-length one-`b` density -/

/-- Sum of `ratioB5 b` over a read. -/
noncomputable def RB5 {L : ℕ} (b : DNA) (y : DNARead L) : ℝ := ∑ k : Fin L, ratioB5 b (y k)

theorem ZB5_eq {L : ℕ} (b : DNA) (y : DNARead L) :
    ZB5 b y = RB5 b y - (L : ℝ) := by
  unfold ZB5 RB5 incB5
  rw [Finset.sum_sub_distrib]
  simp

/-- Density of the full-length one-`b` law relative to the all-`A` product
law: `q = P0 (1 + Z_b/(m+1))` on `DNARead (m+1)`. -/
theorem noisy5Law_runGenomeSym_succ (b : DNA) (hb : b ≠ 0) (m : ℕ)
    (y : DNARead (m + 1)) :
    noisy5Law (runGenomeSym b m) (m + 1) y =
      base5 (m + 1) y * (1 + ZB5 b y / (((m + 1 : ℕ)) : ℝ)) := by
  classical
  have hlen : (runGenomeSym b m).len = m + 1 := runGenomeSym_len b m
  have hJ : (((m + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
  have hterm : ∀ w : DNARead (m + 1),
      readLaw (runGenomeSym b m) (m + 1) w * readChannel (1 / 20) w y =
        (((readCount (runGenomeSym b m) (m + 1) w : ℕ) : ℝ) /
          (((m + 1 : ℕ)) : ℝ)) * readChannel (1 / 20) w y := by
    intro w
    rw [readLaw, circularReadPMF_eq_count]
    have hlenR : ((runGenomeSym b m).len : ℝ) = ((m + 1 : ℕ) : ℝ) := by rw [hlen]
    rw [hlenR]
    simp [readCount]
  have hsumk : (∑ k : Fin (m + 1),
        (((readCount (runGenomeSym b m) (m + 1) (oneB b (m + 1) k) : ℕ) : ℝ) /
          (((m + 1 : ℕ)) : ℝ)) * readChannel (1 / 20) (oneB b (m + 1) k) y) =
      (base5 (m + 1) y / (((m + 1 : ℕ)) : ℝ)) * RB5 b y := by
    unfold RB5
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [runGenomeSym_readCount_oneB b hb m, readChannel_oneB]
    field_simp
    ring
  unfold noisy5Law noisyLaw transform
  simp_rw [hterm]
  rw [sum_allA_oneB b hb (m + 1) _ (by
    intro w hw hk
    rw [runGenomeSym_readCount_other b m w hw hk, Nat.cast_zero, zero_div, zero_mul])]
  rw [runGenomeSym_readCount_allA b hb m, Nat.cast_zero, zero_div, zero_mul, zero_add]
  rw [hsumk, ZB5_eq]
  have hR : RB5 b y = ZB5 b y + ((m + 1 : ℕ) : ℝ) := by
    rw [ZB5_eq]; ring
  rw [hR]
  field_simp
  ring

/-! ## Second moments of the difference increment -/

/-- The per-coordinate second moment of `Z^C - Z^G`. -/
noncomputable def w5 : ℝ := 1568 / 15

/-- The adjacent-bound constant `K1 = 57 w`. -/
noncomputable def K1_5 : ℝ := 57 * w5

theorem incD5_mean :
    ∑ a : DNA, baseChannel (1 / 20) 0 a * incD5 a = 0 := by
  norm_num [Fin.sum_univ_succ, baseChannel, incD5, inc5, incB5, ratio5, ratioB5]

theorem incD5_second :
    ∑ a : DNA, baseChannel (1 / 20) 0 a * (incD5 a) ^ 2 = w5 := by
  unfold w5
  norm_num [Fin.sum_univ_succ, baseChannel, incD5, inc5, incB5, ratio5, ratioB5]

/-- `E_{P0}[(Z^C - Z^G)^2] = L w`: the difference increments are centred and
independent under the product law. -/
theorem ZD5_second_moment (L : ℕ) :
    ∑ y : DNARead L, base5 L y * (∑ k : Fin L, incD5 (y k)) ^ 2 =
      (L : ℝ) * w5 := by
  classical
  have hp : ∑ a : DNA, baseChannel (1 / 20) 0 a = 1 := baseChannel_sum (1 / 20) 0
  have hterm : ∀ y : DNARead L,
      base5 L y * (∑ k : Fin L, incD5 (y k)) ^ 2 =
        ∑ k : Fin L, ∑ l : Fin L, base5 L y * incD5 (y k) * incD5 (y l) := by
    intro y
    have hexp : (∑ k : Fin L, incD5 (y k)) ^ 2 =
        ∑ k : Fin L, ∑ l : Fin L, incD5 (y k) * incD5 (y l) := by
      rw [sq, Finset.sum_mul_sum]
    rw [hexp]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hinner : ∀ k l : Fin L,
      (∑ y : DNARead L, base5 L y * incD5 (y k) * incD5 (y l)) =
        if k = l then w5 else 0 := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      simp only [ite_true]
      have hreshape : ∀ y : DNARead L,
          base5 L y * incD5 (y k) * incD5 (y k) =
            (∏ i : Fin L, baseChannel (1 / 20) 0 (y i)) * (incD5 (y k)) ^ 2 := by
        intro y
        rw [base5_eq_prod]
        ring
      rw [Finset.sum_congr rfl (fun y _ => hreshape y),
        prod_expect_single (fun a => baseChannel (1 / 20) 0 a) hp
          (fun a => (incD5 a) ^ 2) k]
      exact incD5_second
    · rw [ite_eq_right hkl]
      have hreshape : ∀ y : DNARead L,
          base5 L y * incD5 (y k) * incD5 (y l) =
            (∏ i : Fin L, baseChannel (1 / 20) 0 (y i)) * incD5 (y k) * incD5 (y l) := by
        intro y
        rw [base5_eq_prod]
      rw [Finset.sum_congr rfl (fun y _ => hreshape y),
        prod_expect_pair (fun a => baseChannel (1 / 20) 0 a) hp incD5 incD5 hkl,
        incD5_mean, zero_mul]
  calc ∑ y : DNARead L, base5 L y * (∑ k : Fin L, incD5 (y k)) ^ 2
      = ∑ y : DNARead L, ∑ k : Fin L, ∑ l : Fin L,
          base5 L y * incD5 (y k) * incD5 (y l) :=
        Finset.sum_congr rfl (fun y _ => hterm y)
    _ = ∑ k : Fin L, ∑ l : Fin L, ∑ y : DNARead L,
          base5 L y * incD5 (y k) * incD5 (y l) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.sum_comm
    _ = ∑ k : Fin L, ∑ l : Fin L, (if k = l then w5 else 0) :=
        Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun l _ => hinner k l))
    _ = ∑ _k : Fin L, w5 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_ite_eq]
        simp
    _ = (L : ℝ) * w5 := by
        simp [Finset.sum_const, nsmul_eq_mul]


/-! ## Chi-square and testing bounds for the full-length one-defect pair -/

theorem ratioB5_two_ge (a : DNA) : (1 : ℝ) / 57 ≤ ratioB5 2 a := by
  fin_cases a <;> simp [ratioB5, baseChannel] <;> norm_num

/-- The full-length `G` density is at least `1/57` of `P0`. -/
theorem one_add_ZG5_div_ge (m : ℕ) (y : DNARead (m + 1)) :
    (1 : ℝ) / 57 ≤ 1 + ZG5 y / (((m + 1 : ℕ)) : ℝ) := by
  have hJpos : (0 : ℝ) < (((m + 1 : ℕ)) : ℝ) := by positivity
  have hsum : (((m + 1 : ℕ)) : ℝ) / 57 ≤ RB5 2 y := by
    calc (((m + 1 : ℕ)) : ℝ) / 57 = ∑ _k : Fin (m + 1), (1 / 57 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ∑ k : Fin (m + 1), ratioB5 2 (y k) :=
          Finset.sum_le_sum (fun k _ => ratioB5_two_ge (y k))
  have heq : 1 + ZG5 y / (((m + 1 : ℕ)) : ℝ) =
      RB5 2 y / (((m + 1 : ℕ)) : ℝ) := by
    unfold ZG5 RB5 incB5
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [heq, le_div_iff₀ hJpos]
  simpa [div_eq_mul_inv, mul_comm] using hsum

/-- Chi-square bound for the full-length one-defect pair:
`chi^2(q_C, q_G) <= 57 w / L` with `L = m+1`. -/
theorem noisy5_full_length_chiSq_le (m : ℕ) :
    ∑ y : DNARead (m + 1),
        (noisy5Law (runGenome m) (m + 1) y -
            noisy5Law (runGenomeSym 2 m) (m + 1) y) ^ 2 /
          noisy5Law (runGenomeSym 2 m) (m + 1) y ≤
      57 * w5 / (((m + 1 : ℕ)) : ℝ) := by
  classical
  have hJpos : (0 : ℝ) < (((m + 1 : ℕ)) : ℝ) := by positivity
  have hf1 : ∀ y : DNARead (m + 1),
      noisy5Law (runGenome m) (m + 1) y =
        base5 (m + 1) y * (1 + Z5 y / (((m + 1 : ℕ)) : ℝ)) :=
    fun y => noisy5Law_runGenome_eq m (m + 1) (by omega) y
  have hf2 : ∀ y : DNARead (m + 1),
      noisy5Law (runGenomeSym 2 m) (m + 1) y =
        base5 (m + 1) y * (1 + ZG5 y / (((m + 1 : ℕ)) : ℝ)) :=
    fun y => noisy5Law_runGenomeSym_succ 2 (by decide) m y
  have hterm : ∀ y : DNARead (m + 1),
      (noisy5Law (runGenome m) (m + 1) y -
          noisy5Law (runGenomeSym 2 m) (m + 1) y) ^ 2 /
        noisy5Law (runGenomeSym 2 m) (m + 1) y ≤
      (57 / (((m + 1 : ℕ)) : ℝ) ^ 2) *
        (base5 (m + 1) y * (Z5 y - ZG5 y) ^ 2) := by
    intro y
    have hB : 0 < base5 (m + 1) y := base5_pos (m + 1) y
    have hu : (1 : ℝ) / 57 ≤ 1 + ZG5 y / (((m + 1 : ℕ)) : ℝ) :=
      one_add_ZG5_div_ge m y
    have hu0 : (0 : ℝ) < 1 + ZG5 y / (((m + 1 : ℕ)) : ℝ) :=
      (by norm_num : (0 : ℝ) < 1 / 57).trans_le hu
    have hinv : (1 : ℝ) / (1 + ZG5 y / (((m + 1 : ℕ)) : ℝ)) ≤ 57 := by
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 57) hu
      simpa using h
    have heq : (noisy5Law (runGenome m) (m + 1) y -
          noisy5Law (runGenomeSym 2 m) (m + 1) y) ^ 2 /
        noisy5Law (runGenomeSym 2 m) (m + 1) y =
      (base5 (m + 1) y * (Z5 y - ZG5 y) ^ 2 / (((m + 1 : ℕ)) : ℝ) ^ 2) *
        (1 / (1 + ZG5 y / (((m + 1 : ℕ)) : ℝ))) := by
      rw [hf1 y, hf2 y]
      have hBne : base5 (m + 1) y ≠ 0 := hB.ne'
      have hJne : (((m + 1 : ℕ)) : ℝ) ≠ 0 := hJpos.ne'
      have hun : 1 + ZG5 y / (((m + 1 : ℕ)) : ℝ) ≠ 0 := hu0.ne'
      field_simp
      ring
    rw [heq]
    have hnn : 0 ≤ base5 (m + 1) y * (Z5 y - ZG5 y) ^ 2 /
        (((m + 1 : ℕ)) : ℝ) ^ 2 := by positivity
    calc (base5 (m + 1) y * (Z5 y - ZG5 y) ^ 2 / (((m + 1 : ℕ)) : ℝ) ^ 2) *
          (1 / (1 + ZG5 y / (((m + 1 : ℕ)) : ℝ)))
        ≤ (base5 (m + 1) y * (Z5 y - ZG5 y) ^ 2 / (((m + 1 : ℕ)) : ℝ) ^ 2) * 57 :=
          mul_le_mul_of_nonneg_left hinv hnn
      _ = (57 / (((m + 1 : ℕ)) : ℝ) ^ 2) *
          (base5 (m + 1) y * (Z5 y - ZG5 y) ^ 2) := by ring
  calc ∑ y : DNARead (m + 1),
        (noisy5Law (runGenome m) (m + 1) y -
            noisy5Law (runGenomeSym 2 m) (m + 1) y) ^ 2 /
          noisy5Law (runGenomeSym 2 m) (m + 1) y
      ≤ ∑ y : DNARead (m + 1), (57 / (((m + 1 : ℕ)) : ℝ) ^ 2) *
          (base5 (m + 1) y * (Z5 y - ZG5 y) ^ 2) :=
        Finset.sum_le_sum (fun y _ => hterm y)
    _ = (57 / (((m + 1 : ℕ)) : ℝ) ^ 2) *
          (∑ y : DNARead (m + 1), base5 (m + 1) y * (Z5 y - ZG5 y) ^ 2) := by
        rw [Finset.mul_sum]
    _ = (57 / (((m + 1 : ℕ)) : ℝ) ^ 2) * (((m + 1 : ℕ) : ℝ) * w5) := by
        rw [show (∑ y : DNARead (m + 1), base5 (m + 1) y * (Z5 y - ZG5 y) ^ 2) =
            (∑ y : DNARead (m + 1),
              base5 (m + 1) y * (∑ k : Fin (m + 1), incD5 (y k)) ^ 2) from by
          apply Finset.sum_congr rfl
          intro y _
          rw [Z5_sub_ZG5]]
        rw [ZD5_second_moment]
    _ = 57 * w5 / (((m + 1 : ℕ)) : ℝ) := by
        have hJne : (((m + 1 : ℕ)) : ℝ) ≠ 0 := hJpos.ne'
        field_simp

/-- Per-read KL bound for the full-length one-defect pair. -/
theorem noisy5_full_length_kl (m : ℕ) :
    divergence (noisy5Law (runGenome m) (m + 1))
        (noisy5Law (runGenomeSym 2 m) (m + 1)) ≤
      57 * w5 / (((m + 1 : ℕ)) : ℝ) :=
  (CleanSharpLower.kl_le_chiSq _ _ (noisy5Law_isPmf _ _) (noisy5Law_isPmf _ _)
    (fun _w _ => noisy5Law_pos _ _ _)).trans
    (noisy5_full_length_chiSq_le m)


/-! ## Randomized comparator and packaged `t` term at `B = L` -/

/-- Exact randomized comparator testing lower bound at `B = L`: for the
full-length one-defect pair, `log (1/(4 delta)) <= (57 w / L) n`. -/
theorem noisy5_full_length_testing_lower (m : ℕ) (hm : 1 ≤ m)
    (δ : ℝ) (hδ0 : 0 < δ) (n : ℕ)
    (A : (Fin n → DNARead (m + 1)) → DNAGenome → ℝ) (Cfin : Finset DNAGenome)
    (hA : ∀ r, (∀ D, 0 ≤ A r D) ∧ ∑ D ∈ Cfin, A r D = 1)
    (hsup : ∀ S, InClass (m + 1) (m + 1) S →
      ∑ r, tupleLikelihood (noisy5Law S (m + 1)) n r * errorMass A Cfin r S ≤ δ) :
    Real.log (1 / (4 * δ)) ≤ (57 * w5 / (((m + 1 : ℕ)) : ℝ)) * (n : ℝ) := by
  classical
  have hJ : 2 ≤ m + 1 := by omega
  let S0 := runGenome m
  let T0 := runGenomeSym 2 m
  let f : (Fin n → DNARead (m + 1)) → ℝ := fun r => outputMass A Cfin r S0
  have hS0 : InClass (m + 1) (m + 1) S0 := by
    dsimp [S0]
    simpa using runGenome_mem_class (m + 1) hJ
  have hT0 : InClass (m + 1) (m + 1) T0 := by
    dsimp [T0]
    simpa using runGenomeSym_mem_class (m + 1) hJ
  have hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1 := by
    intro r
    refine ⟨outputMass_nonneg A Cfin hA r S0, ?_⟩
    have h1 := outputMass_add_error A Cfin hA r S0
    have h2 := errorMass_nonneg A Cfin hA r S0
    linarith
  have hlaw : readLaw S0 (m + 1) ≠ readLaw T0 (m + 1) := by
    intro he
    have hrot := SingletonLengthSeparation.equal_law_rotation T0 S0 (m + 1) hJ
      hT0.1 hT0.2.2.2 hS0.1 hS0.2.2.2 he
    exact not_rotation_runGenome_runGenomeSym (m + 1) hJ (by simpa [S0, T0] using hrot)
  have hmain : max
      (∑ r, tupleLikelihood (noisy5Law S0 (m + 1)) n r * (1 - f r))
      (∑ r, tupleLikelihood (noisy5Law T0 (m + 1)) n r * f r) ≤ δ := by
    have h1 : ∑ r, tupleLikelihood (noisy5Law S0 (m + 1)) n r * (1 - f r) =
        ∑ r, tupleLikelihood (noisy5Law S0 (m + 1)) n r *
          errorMass A Cfin r S0 := by
      apply Finset.sum_congr rfl
      intro r _
      have h := outputMass_add_error A Cfin hA r S0
      have hfr : f r = outputMass A Cfin r S0 := rfl
      rw [hfr]
      have he : 1 - outputMass A Cfin r S0 = errorMass A Cfin r S0 := by linarith
      rw [he]
    have h2 : ∑ r, tupleLikelihood (noisy5Law T0 (m + 1)) n r * f r ≤
        ∑ r, tupleLikelihood (noisy5Law T0 (m + 1)) n r *
          errorMass A Cfin r T0 := by
      apply Finset.sum_le_sum
      intro r _
      apply mul_le_mul_of_nonneg_left _
        (tupleLikelihood_nonneg _ _ _ (noisy5Law_isPmf T0 (m + 1)).1)
      have hle1 := outputMass_add_le_one A Cfin hA r S0 T0 hlaw
      have hle2 := outputMass_add_error A Cfin hA r T0
      have hfr : f r = outputMass A Cfin r S0 := rfl
      rw [hfr]
      linarith
    rw [h1]
    exact max_le (hsup S0 hS0) (h2.trans (hsup T0 hT0))
  have hC : 0 ≤ 57 * w5 / (((m + 1 : ℕ)) : ℝ) := by
    apply div_nonneg (mul_nonneg (by norm_num) ?_) (by positivity)
    unfold w5
    norm_num
  exact testing_lower_of_divergence_le (noisy5Law S0 (m + 1)) (noisy5Law T0 (m + 1))
    (noisy5Law_isPmf _ _) (noisy5Law_isPmf _ _)
    (fun w => noisy5Law_pos _ _ w) (fun w => noisy5Law_pos _ _ w)
    _ hC (noisy5_full_length_kl m) n f hf δ hδ0 hmain

/-- The two-point `t` term at `B = L` for every finite-output `Feasible5`
comparator: `(ln 2 / (3 * 57 w)) * L * log_2(1/delta) <= n`. -/
theorem feasible5_full_length_two_point (m : ℕ) (hm : 1 ≤ m)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (n : ℕ)
    (h : Feasible5 (m + 1) (m + 1) n δ) :
    (Real.log 2 / (3 * K1_5)) * (((m + 1 : ℕ)) : ℝ) *
      (Real.log (1 / δ) / Real.log 2) ≤ (n : ℝ) := by
  obtain ⟨Cfin, A, hA, hsup⟩ := h
  have htest := noisy5_full_length_testing_lower m hm δ hδ0 n A Cfin hA hsup
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht3 : 3 ≤ Real.log (1 / δ) / Real.log 2 := by
    have h8 : (8 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith
    have hlog8 : Real.log 8 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h8
    have hlog8' : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [hlog8'] at hlog8
    exact (le_div_iff₀ hlog2).mpr hlog8
  have hK1pos : 0 < K1_5 := by unfold K1_5 w5; norm_num
  have hJpos : (0 : ℝ) < (((m + 1 : ℕ)) : ℝ) := by positivity
  have ht2 : (Real.log (1 / δ) / Real.log 2 - 2) * Real.log 2 =
      Real.log (1 / (4 * δ)) := by
    have h4 : Real.log (4 * δ) = Real.log 4 + Real.log δ :=
      Real.log_mul (by norm_num) hδ0.ne'
    have hinv : Real.log (1 / (4 * δ)) = -Real.log (4 * δ) := by
      rw [one_div, Real.log_inv]
    have hinvδ : Real.log (1 / δ) = -Real.log δ := by
      rw [one_div, Real.log_inv]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [hinv, hinvδ, h4, hlog4]
    field_simp
    ring
  have hn : (((m + 1 : ℕ)) : ℝ) / K1_5 * Real.log (1 / (4 * δ)) ≤ (n : ℝ) := by
    have hcoef : 0 ≤ (((m + 1 : ℕ)) : ℝ) / K1_5 := by positivity
    calc (((m + 1 : ℕ)) : ℝ) / K1_5 * Real.log (1 / (4 * δ))
        ≤ (((m + 1 : ℕ)) : ℝ) / K1_5 *
            ((57 * w5 / (((m + 1 : ℕ)) : ℝ)) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left htest hcoef
      _ = (n : ℝ) := by
          have hw5 : w5 ≠ 0 := by unfold w5; norm_num
          unfold K1_5
          field_simp
  have hstep : (Real.log 2 / (3 * K1_5)) * (((m + 1 : ℕ)) : ℝ) *
        (Real.log (1 / δ) / Real.log 2) ≤
      (((m + 1 : ℕ)) : ℝ) / K1_5 * Real.log (1 / (4 * δ)) := by
    have htdiv : (Real.log (1 / δ) / Real.log 2) / 3 ≤
        Real.log (1 / δ) / Real.log 2 - 2 := by linarith
    have hfac : 0 ≤ (((m + 1 : ℕ)) : ℝ) / K1_5 * Real.log 2 := by positivity
    calc (Real.log 2 / (3 * K1_5)) * (((m + 1 : ℕ)) : ℝ) *
          (Real.log (1 / δ) / Real.log 2)
        = ((((m + 1 : ℕ)) : ℝ) / K1_5 * Real.log 2) *
            ((Real.log (1 / δ) / Real.log 2) / 3) := by
          field_simp
      _ ≤ ((((m + 1 : ℕ)) : ℝ) / K1_5 * Real.log 2) *
            (Real.log (1 / δ) / Real.log 2 - 2) :=
          mul_le_mul_of_nonneg_left htdiv hfac
      _ = (((m + 1 : ℕ)) : ℝ) / K1_5 *
            ((Real.log (1 / δ) / Real.log 2 - 2) * Real.log 2) := by ring
      _ = (((m + 1 : ℕ)) : ℝ) / K1_5 * Real.log (1 / (4 * δ)) := by rw [ht2]
  exact hstep.trans hn

/-- The same `t` term at `B = L` for every `Feasible5U` comparator. -/
theorem feasible5U_full_length_two_point (m : ℕ) (hm : 1 ≤ m)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (n : ℕ)
    (h : Feasible5U (m + 1) (m + 1) n δ) :
    (Real.log 2 / (3 * K1_5)) * (((m + 1 : ℕ)) : ℝ) *
      (Real.log (1 / δ) / Real.log 2) ≤ (n : ℝ) :=
  feasible5_full_length_two_point m hm δ hδ0 hδ n
    ((feasible5U_iff (m + 1) (m + 1) n δ).mp h)

/-- The two-point `t` term at `B = L` in the packet's `L` notation. -/
theorem feasible5_full_length_two_point_L (L n : ℕ) (hL : 2 ≤ L)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (h : Feasible5 L L n δ) :
    (Real.log 2 / (3 * K1_5)) * (L : ℝ) *
      (Real.log (1 / δ) / Real.log 2) ≤ (n : ℝ) := by
  have h' := feasible5_full_length_two_point (L - 1) (by omega) δ hδ0 hδ n (by
    simpa [show (L - 1) + 1 = L by omega] using h)
  simpa [show (L - 1) + 1 = L by omega] using h'

#print axioms noisy5Law_runGenomeSym_succ
#print axioms ZD5_second_moment
#print axioms noisy5_full_length_chiSq_le
#print axioms noisy5_full_length_kl
#print axioms noisy5_full_length_testing_lower
#print axioms feasible5_full_length_two_point
#print axioms feasible5U_full_length_two_point
#print axioms feasible5_full_length_two_point_L

end AssemblyP1.Noisy5FullLengthLower
