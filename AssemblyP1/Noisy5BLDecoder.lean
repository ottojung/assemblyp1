import AssemblyP1.Noisy5BLUniqueness
import AssemblyP1.Noisy5BLCharacter

/-!
# The §4.4 estimator for the `B = L` upper bound (#506)

This module formalizes the unrestricted search estimator of §4.4 of
`full-read-nstar-sharp-506.md` on top of the kernel-checked statistic of
`AssemblyP1.Noisy5BLStatistic` and the uniqueness reduction of
`AssemblyP1.Noisy5BLUniqueness`.

Given the observed reads, the estimator searches the finite set of length-`L`
words for one whose order-`≤ 9` one-hot counts are within `1/2` of the scaled
empirical averages `L · avg(T_{t,c})`, and outputs one if it exists. On the
simultaneous-success event every empirical average is within `1/(2L)` of its
mean, so the truth matches and every matching word has the truth's counts;
uniqueness then makes the output a rotation of the truth.

Main results:

* `estimator_success_prob`: on the audited threshold, the estimator is correct
  up to rotation with probability `≥ 1 − δ`, assuming uniqueness (`huniq`);
* `eventProb_not_isRotation_le`: the error probability is `≤ δ`;
* `feasible5_estimator` and `Nstar5_full_length_le`: the corresponding
  `Feasible5` and `Nstar5` statements;
* the same without the uniqueness hypothesis for `L ≤ 9`
  (`Nstar5_full_length_le_of_le_nine`, via `uniqueProfile_of_le_nine`), and
  for every `L ≥ 2` (`feasible5_estimator_unconditional`,
  `Nstar5_full_length_le_unconditional`, via the phase reconstruction in
  `AssemblyP1.Noisy5BLCharacter`).

No runtime claim is made: the search is over `4^L` words, as in the audited
note.
-/

namespace AssemblyP1.Noisy5BLDecoder

open Finset
open SourceFaithfulIs ResearchQuestions
open FiniteReadRecovery
open Noisy5BLStatistic Noisy5BLUniqueness Noisy5BLUpperConcentration
open Noisy5AdjacentLower CleanBoundaryL
open scoped BigOperators Classical

variable {L : ℕ}

/-! ## The normalized query family -/

/-- The concrete order-`≤ 9` query family with `t 0 = 0`, indexed by the order
itself. This is `QueryIdx` with the `Fin 9` index replaced by the order. -/
def Q0 (L : ℕ) (hL : 0 < L) : Type :=
  Σ r : (Finset.Icc 1 9),
    { p : (Fin r.1 → Fin L) × (Fin r.1 → DNA) //
      Function.Injective p.1 ∧ p.1 ⟨0, (Finset.mem_Icc.mp r.2).1⟩ = ⟨0, hL⟩ }

instance (L : ℕ) (hL : 0 < L) : Fintype (Q0 L hL) := by
  classical
  unfold Q0
  infer_instance

/-- The query family as a `Query`. -/
noncomputable def queryOf0 (L : ℕ) (hL : 0 < L) (q : Q0 L hL) : Query L :=
  { r := q.1.1
    c := q.2.1.2
    t := q.2.1.1
    hr1 := (Finset.mem_Icc.mp q.1.2).1
    hr9 := (Finset.mem_Icc.mp q.1.2).2
    ht := q.2.2.1 }

/-- The normalized query family is no larger than `Qcnt L`. -/
theorem card_Q0_le (L : ℕ) (hL : 0 < L) : Fintype.card (Q0 L hL) ≤ Qcnt L := by
  classical
  change Fintype.card (Σ r : (Finset.Icc 1 9),
    { p : (Fin r.1 → Fin L) × (Fin r.1 → DNA) //
      Function.Injective p.1 ∧ p.1 ⟨0, (Finset.mem_Icc.mp r.2).1⟩ = ⟨0, hL⟩ }) ≤ Qcnt L
  rw [Fintype.card_sigma]
  have hfib : ∀ r : (Finset.Icc 1 9),
      Fintype.card
        { p : (Fin r.1 → Fin L) × (Fin r.1 → DNA) //
          Function.Injective p.1 ∧ p.1 ⟨0, (Finset.mem_Icc.mp r.2).1⟩ = ⟨0, hL⟩ }
      ≤ 4 ^ r.1 * L ^ (r.1 - 1) := by
    intro r
    have hcard : Fintype.card
        { p : (Fin r.1 → Fin L) × (Fin r.1 → DNA) //
          Function.Injective p.1 ∧ p.1 ⟨0, (Finset.mem_Icc.mp r.2).1⟩ = ⟨0, hL⟩ }
        ≤ Fintype.card ((Fin (r.1 - 1) → Fin L) × (Fin r.1 → DNA)) := by
      apply Fintype.card_le_of_injective
        (fun q : { p : (Fin r.1 → Fin L) × (Fin r.1 → DNA) //
          Function.Injective p.1 ∧ p.1 ⟨0, (Finset.mem_Icc.mp r.2).1⟩ = ⟨0, hL⟩ } =>
          (fun j : Fin (r.1 - 1) => q.1.1 ⟨j.val + 1, by have h1 := (Finset.mem_Icc.mp r.2).1; omega⟩, q.1.2))
      intro q1 q2 h
      apply Subtype.ext
      apply Prod.ext
      · funext k
        by_cases hk : k.val = 0
        · have hkk : k = ⟨0, (Finset.mem_Icc.mp r.2).1⟩ := Fin.ext hk
          rw [hkk, q1.2.2, q2.2.2]
        · obtain ⟨j, hj⟩ : ∃ j : Fin (r.1 - 1), j.val + 1 = k.val :=
            ⟨⟨k.val - 1, by have hkk := k.isLt; have h1 := (Finset.mem_Icc.mp r.2).1; omega⟩, by have hkk := k.isLt; have h1 := (Finset.mem_Icc.mp r.2).1; show k.val - 1 + 1 = k.val; omega⟩
          have hjk : q1.1.1 ⟨j.val + 1, by
                have h1 := (Finset.mem_Icc.mp r.2).1; omega⟩
              = q2.1.1 ⟨j.val + 1, by
                have h1 := (Finset.mem_Icc.mp r.2).1; omega⟩ :=
            congrFun (congrArg Prod.fst h) j
          have hkk : k = ⟨j.val + 1, by
              have h1 := (Finset.mem_Icc.mp r.2).1
              have := k.isLt; omega⟩ := Fin.ext hj.symm
          rw [hkk]
          exact hjk
      · have hpair : q1.1.2 = q2.1.2 := by
          simpa using congrArg Prod.snd h
        exact hpair
    refine hcard.trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
    simp
    ring
  calc (∑ r : (Finset.Icc 1 9), Fintype.card
        { p : (Fin r.1 → Fin L) × (Fin r.1 → DNA) //
          Function.Injective p.1 ∧ p.1 ⟨0, (Finset.mem_Icc.mp r.2).1⟩ = ⟨0, hL⟩ })
      ≤ ∑ r : (Finset.Icc 1 9), 4 ^ r.1 * L ^ (r.1 - 1) :=
        Finset.sum_le_sum (fun r _ => hfib r)
    _ = ∑ r ∈ Finset.Icc 1 9, 4 ^ r * L ^ (r - 1) :=
        Finset.sum_coe_sort (Finset.Icc 1 9) (fun i => 4 ^ i * L ^ (i - 1))
    _ = Qcnt L := rfl

/-- Simultaneous success on the normalized query family, with no `hper` and no
query-count hypothesis. -/
theorem simultaneous_success_of_query0 (S : DNAGenome) (hL : 2 ≤ S.len)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (n : ℕ)
    (hn : 14000 * (S.len : ℝ) *
      (Real.log (1 / δ) / Real.log 2 + Real.log (S.len : ℝ)) ≤ (n : ℝ)) :
    1 - δ ≤ eventProb (noisy5Law S S.len) n
      (fun R => ∀ q : Q0 S.len S.len_pos,
        GoodEvent S n (queryOf0 S.len S.len_pos q) R) :=
  simultaneous_success_of_statistic S hL δ hδ0 hδ (queryOf0 S.len S.len_pos)
    (card_Q0_le S.len S.len_pos) n hn

/-! ## The search estimator -/

/-- Empirical average of the statistic over the reads. -/
noncomputable def avgT (n : ℕ) (R : Fin n → DNARead L) (q : Query L) : ℝ :=
  (∑ i, Tstat q.c q.t (R i)) / (n : ℝ)

/-- A word matches the observed averages when every scaled deviation from its
one-hot count is below `1/2` (the rounding radius). -/
noncomputable def Matches (hL : 0 < L) (n : ℕ) (R : Fin n → DNARead L)
    (w : Fin L → DNA) : Prop :=
  ∀ q : Q0 L hL,
    |(L : ℝ) * avgT n R (queryOf0 L hL q) -
      (DcountW w (queryOf0 L hL q).c (queryOf0 L hL q).t : ℝ)| < 1 / 2

/-- The unrestricted search estimator: a matching length-`L` word if one
exists, otherwise the all-`A` word. -/
noncomputable def estimatorWord (hL : 0 < L) (n : ℕ) (R : Fin n → DNARead L) :
    Fin L → DNA :=
  if h : ∃ w : Fin L → DNA, Matches hL n R w then Classical.choose h else fun _ => 0

/-- The estimator as a genome of length `L`. -/
noncomputable def estimator (hL : 0 < L) (n : ℕ) (R : Fin n → DNARead L) :
    DNAGenome :=
  ⟨L, hL, estimatorWord hL n R⟩

/-- The finite output support of the estimator: all length-`L` genomes. -/
noncomputable def candidateSet (L : ℕ) (hL : 0 < L) : Finset DNAGenome :=
  (Finset.univ : Finset (Fin L → DNA)).image (fun w => ⟨L, hL, w⟩)

theorem estimator_mem_candidateSet (hL : 0 < L) (n : ℕ) (R : Fin n → DNARead L) :
    estimator hL n R ∈ candidateSet L hL :=
  Finset.mem_image.mpr ⟨estimatorWord hL n R, Finset.mem_univ _, rfl⟩

/-- The one-hot count of a word-genome is the word count. -/
theorem Dcount_eq_DcountW (hL : 0 < L) (w : Fin L → DNA) {r : ℕ}
    (c : Fin r → DNA) (t : Fin r → Fin L) :
    Dcount (⟨L, hL, w⟩ : DNAGenome) c t = DcountW w c t :=
  rfl

/-! ## Correctness on the simultaneous-success event -/

/-- On the good event, the truth matches the observed averages. -/
theorem goodEvent_imp_matches (S : DNAGenome) (n : ℕ) (hn : 0 < n)
    (R : Fin n → DNARead S.len)
    (hgood : ∀ q : Q0 S.len S.len_pos,
      GoodEvent S n (queryOf0 S.len S.len_pos q) R) :
    Matches S.len_pos n R S.sym := by
  intro q
  have hq := hgood q
  have hD : Dcount S (queryOf0 S.len S.len_pos q).c (queryOf0 S.len S.len_pos q).t
      = DcountW S.sym (queryOf0 S.len S.len_pos q).c
          (queryOf0 S.len S.len_pos q).t :=
    Dcount_eq_DcountW S.len_pos S.sym _ _
  unfold GoodEvent at hq
  rw [hD] at hq
  unfold avgT
  set D : ℝ := (DcountW S.sym (queryOf0 S.len S.len_pos q).c
    (queryOf0 S.len S.len_pos q).t : ℝ)
  have hLpos : (0 : ℝ) < (S.len : ℝ) := by exact_mod_cast S.len_pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : |(∑ i, Tstat (queryOf0 S.len S.len_pos q).c
        (queryOf0 S.len S.len_pos q).t (R i)) / (n : ℝ) - D / (S.len : ℝ)|
      < 1 / (2 * (S.len : ℝ)) := by
    have he : (∑ i, (Tstat (queryOf0 S.len S.len_pos q).c
          (queryOf0 S.len S.len_pos q).t (R i) - D / (S.len : ℝ))) / (n : ℝ)
        = (∑ i, Tstat (queryOf0 S.len S.len_pos q).c
            (queryOf0 S.len S.len_pos q).t (R i)) / (n : ℝ) - D / (S.len : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    rw [← he, abs_div, abs_of_pos hnR, div_lt_iff₀ hnR]
    calc |∑ i, (Tstat (queryOf0 S.len S.len_pos q).c
          (queryOf0 S.len S.len_pos q).t (R i) - D / (S.len : ℝ))|
        < (n : ℝ) / (2 * (S.len : ℝ)) := hq
      _ = 1 / (2 * (S.len : ℝ)) * (n : ℝ) := by ring
  have h2 : |(S.len : ℝ) * ((∑ i, Tstat (queryOf0 S.len S.len_pos q).c
        (queryOf0 S.len S.len_pos q).t (R i)) / (n : ℝ)) - D| < 1 / 2 := by
    have hmul : (S.len : ℝ) * |(∑ i, Tstat (queryOf0 S.len S.len_pos q).c
          (queryOf0 S.len S.len_pos q).t (R i)) / (n : ℝ) - D / (S.len : ℝ)|
        < (S.len : ℝ) * (1 / (2 * (S.len : ℝ))) :=
      mul_lt_mul_of_pos_left h1 hLpos
    have hmul2 : |(S.len : ℝ) * ((∑ i, Tstat (queryOf0 S.len S.len_pos q).c
          (queryOf0 S.len S.len_pos q).t (R i)) / (n : ℝ) - D / (S.len : ℝ))|
        < (S.len : ℝ) * (1 / (2 * (S.len : ℝ))) := by
      rw [abs_mul, abs_of_pos hLpos]
      exact hmul
    have he : (S.len : ℝ) * ((∑ i, Tstat (queryOf0 S.len S.len_pos q).c
          (queryOf0 S.len S.len_pos q).t (R i)) / (n : ℝ) - D / (S.len : ℝ))
        = (S.len : ℝ) * ((∑ i, Tstat (queryOf0 S.len S.len_pos q).c
            (queryOf0 S.len S.len_pos q).t (R i)) / (n : ℝ)) - D := by
      field_simp
    rw [he] at hmul2
    calc |(S.len : ℝ) * ((∑ i, Tstat (queryOf0 S.len S.len_pos q).c
          (queryOf0 S.len S.len_pos q).t (R i)) / (n : ℝ)) - D|
        < (S.len : ℝ) * (1 / (2 * (S.len : ℝ))) := hmul2
      _ = 1 / 2 := by field_simp
  exact h2

/-- Two integers within distance `< 1` are equal. -/
theorem nat_eq_of_abs_sub_lt_one (m k : ℕ) (h : |(m : ℝ) - (k : ℝ)| < 1) :
    m = k := by
  by_contra hne
  rcases le_total m k with hle | hle
  · have hlt : m < k := lt_of_le_of_ne hle hne
    have h1 : m + 1 ≤ k := hlt
    have hR : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
    rw [abs_of_nonpos (by linarith)] at h
    linarith
  · have hlt : k < m := lt_of_le_of_ne hle (Ne.symm hne)
    have h1 : k + 1 ≤ m := hlt
    have hR : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
    rw [abs_of_nonneg (by linarith)] at h
    linarith

/-- Every matching word has the truth's one-hot counts at every normalized
query. -/
theorem matches_imp_counts (S : DNAGenome) (n : ℕ) (hn : 0 < n)
    (R : Fin n → DNARead S.len)
    (hgood : ∀ q : Q0 S.len S.len_pos,
      GoodEvent S n (queryOf0 S.len S.len_pos q) R)
    {w : Fin S.len → DNA} (hw : Matches S.len_pos n R w) :
    ∀ q : Q0 S.len S.len_pos,
      DcountW w (queryOf0 S.len S.len_pos q).c (queryOf0 S.len S.len_pos q).t =
      DcountW S.sym (queryOf0 S.len S.len_pos q).c (queryOf0 S.len S.len_pos q).t := by
  intro q
  have h1 := hw q
  have h2 := goodEvent_imp_matches S n hn R hgood q
  have h3 : |(DcountW w (queryOf0 S.len S.len_pos q).c
        (queryOf0 S.len S.len_pos q).t : ℝ) -
        (DcountW S.sym (queryOf0 S.len S.len_pos q).c
          (queryOf0 S.len S.len_pos q).t : ℝ)| < 1 := by
    have hab : |(DcountW w (queryOf0 S.len S.len_pos q).c
          (queryOf0 S.len S.len_pos q).t : ℝ) -
          (DcountW S.sym (queryOf0 S.len S.len_pos q).c
            (queryOf0 S.len S.len_pos q).t : ℝ)|
        = |((DcountW w (queryOf0 S.len S.len_pos q).c
              (queryOf0 S.len S.len_pos q).t : ℝ)
            - (S.len : ℝ) * avgT n R (queryOf0 S.len S.len_pos q))
            + ((S.len : ℝ) * avgT n R (queryOf0 S.len S.len_pos q)
              - (DcountW S.sym (queryOf0 S.len S.len_pos q).c
                (queryOf0 S.len S.len_pos q).t : ℝ))| := by ring_nf
    rw [hab]
    calc |((DcountW w (queryOf0 S.len S.len_pos q).c
            (queryOf0 S.len S.len_pos q).t : ℝ)
          - (S.len : ℝ) * avgT n R (queryOf0 S.len S.len_pos q))
          + ((S.len : ℝ) * avgT n R (queryOf0 S.len S.len_pos q)
            - (DcountW S.sym (queryOf0 S.len S.len_pos q).c
              (queryOf0 S.len S.len_pos q).t : ℝ))|
        ≤ |(DcountW w (queryOf0 S.len S.len_pos q).c
              (queryOf0 S.len S.len_pos q).t : ℝ)
            - (S.len : ℝ) * avgT n R (queryOf0 S.len S.len_pos q)|
          + |(S.len : ℝ) * avgT n R (queryOf0 S.len S.len_pos q)
            - (DcountW S.sym (queryOf0 S.len S.len_pos q).c
              (queryOf0 S.len S.len_pos q).t : ℝ)| := abs_add_le _ _
      _ = |(S.len : ℝ) * avgT n R (queryOf0 S.len S.len_pos q)
            - (DcountW w (queryOf0 S.len S.len_pos q).c
              (queryOf0 S.len S.len_pos q).t : ℝ)|
          + |(S.len : ℝ) * avgT n R (queryOf0 S.len S.len_pos q)
            - (DcountW S.sym (queryOf0 S.len S.len_pos q).c
              (queryOf0 S.len S.len_pos q).t : ℝ)| := by
          rw [abs_sub_comm]
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
  exact nat_eq_of_abs_sub_lt_one _ _ h3

/-- The normalized query profile. -/
def QueryProfileEq0 (hL : 0 < L) (w w' : Fin L → DNA) : Prop :=
  ∀ q : Q0 L hL,
    DcountW w (queryOf0 L hL q).c (queryOf0 L hL q).t =
    DcountW w' (queryOf0 L hL q).c (queryOf0 L hL q).t

/-- The normalized query profile is exactly the raw `t 0 = 0` profile. -/
theorem queryProfileEq0_iff_profileEq0 (hL : 0 < L) (w w' : Fin L → DNA) :
    QueryProfileEq0 hL w w' ↔ ProfileEq0 hL w w' := by
  constructor
  · intro h r hr1 hr9 t ht ht0 c
    exact h ⟨⟨r, Finset.mem_Icc.mpr ⟨hr1, hr9⟩⟩, ⟨(t, c), ⟨ht, ht0⟩⟩⟩
  · intro h q
    exact h q.1.1 (Finset.mem_Icc.mp q.1.2).1 (Finset.mem_Icc.mp q.1.2).2
      q.2.1.1 q.2.2.1 q.2.2.2 q.2.1.2

/-- On the good event the estimator outputs a rotation of the truth, assuming
uniqueness of the order-`≤ 9` profile. -/
theorem isRot_estimator_of_good (S : DNAGenome) (huniq : UniqueProfile S.len S.len_pos)
    (n : ℕ) (hn : 0 < n) (R : Fin n → DNARead S.len)
    (hgood : ∀ q : Q0 S.len S.len_pos,
      GoodEvent S n (queryOf0 S.len S.len_pos q) R) :
    IsRot S.len_pos (estimatorWord S.len_pos n R) S.sym := by
  have hex : ∃ w : Fin S.len → DNA, Matches S.len_pos n R w :=
    ⟨S.sym, goodEvent_imp_matches S n hn R hgood⟩
  have hm : Matches S.len_pos n R (estimatorWord S.len_pos n R) := by
    unfold estimatorWord
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  have hq := matches_imp_counts S n hn R hgood hm
  have hp : ProfileEq S.sym (estimatorWord S.len_pos n R) :=
    profileEq_of_profileEq0 S.len_pos
      ((queryProfileEq0_iff_profileEq0 S.len_pos _ _).mp (fun q => (hq q).symm))
  exact huniq S.sym (estimatorWord S.len_pos n R) hp

/-- A rotation of circular words is a rotation of the corresponding genomes. -/
theorem isRotation_of_isRot (hL : 0 < L) (D S : Fin L → DNA) (h : IsRot hL D S) :
    IsRotation (⟨L, hL, D⟩ : DNAGenome) (⟨L, hL, S⟩ : DNAGenome) := by
  unfold IsRotation
  refine ⟨rfl, ?_⟩
  simpa [IsRot, PopulationReduction.RotEquiv] using h

/-- On the good event the estimator is correct up to rotation. -/
theorem isRotation_estimator_of_good (S : DNAGenome) (huniq : UniqueProfile S.len S.len_pos)
    (n : ℕ) (hn : 0 < n) (R : Fin n → DNARead S.len)
    (hgood : ∀ q : Q0 S.len S.len_pos,
      GoodEvent S n (queryOf0 S.len S.len_pos q) R) :
    IsRotation (estimator S.len_pos n R) S :=
  isRotation_of_isRot S.len_pos (estimatorWord S.len_pos n R) S.sym
    (isRot_estimator_of_good S huniq n hn R hgood)

/-! ## Probability of correctness -/

/-- The audited sample bound is positive. -/
theorem threshold_pos (L : ℕ) (hL : 2 ≤ L) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    0 < 14000 * (L : ℝ) * (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) := by
  have ht3 : 3 ≤ Real.log (1 / δ) / Real.log 2 := t_ge_three δ hδ0 hδ
  have hln : 0 ≤ Real.log (L : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h1 : (0 : ℝ) < 14000 := by norm_num
  have h2 : (0 : ℝ) < (L : ℝ) := by linarith
  have h3 : 0 < Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ) := by linarith
  exact mul_pos (mul_pos h1 h2) h3

/-- With `n` at the audited threshold, the estimator is correct up to rotation
with probability at least `1 − δ`, assuming uniqueness. The monotonicity step
is inlined on the unfolded `eventProb` sums so that no two independently
synthesized `DecidablePred` instances for the good event ever need to be
unified. -/
theorem estimator_success_prob (S : DNAGenome) (hL : 2 ≤ S.len)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (n : ℕ)
    (hn : 14000 * (S.len : ℝ) *
      (Real.log (1 / δ) / Real.log 2 + Real.log (S.len : ℝ)) ≤ (n : ℝ))
    (huniq : UniqueProfile S.len S.len_pos) :
    1 - δ ≤ eventProb (noisy5Law S S.len) n
      (fun R => IsRotation (estimator S.len_pos n R) S) := by
  have hn0 : 0 < n := by
    have hpos := threshold_pos S.len hL δ hδ0 hδ
    have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hpos hn
    exact_mod_cast this
  refine le_trans (simultaneous_success_of_query0 S hL δ hδ0 hδ n hn) ?_
  unfold eventProb
  apply Finset.sum_le_sum
  intro R _
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (isRotation_estimator_of_good S huniq n hn0 R h1)).elim
  · exact tupleLikelihood_nonneg _ _ _ (noisy5Law_isPmf S S.len).1
  · exact le_rfl

/-- The estimator's error probability is at most `δ`. -/
theorem eventProb_not_isRotation_le (S : DNAGenome) (hL : 2 ≤ S.len)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (n : ℕ)
    (hn : 14000 * (S.len : ℝ) *
      (Real.log (1 / δ) / Real.log 2 + Real.log (S.len : ℝ)) ≤ (n : ℝ))
    (huniq : UniqueProfile S.len S.len_pos) :
    eventProb (noisy5Law S S.len) n
      (fun R => ¬ IsRotation (estimator S.len_pos n R) S) ≤ δ := by
  have hc := eventProb_compl (noisy5Law S S.len) (noisy5Law_isPmf S S.len) n
    (fun R => IsRotation (estimator S.len_pos n R) S)
  have hs := estimator_success_prob S hL δ hδ0 hδ n hn huniq
  linarith

/-! ## `Feasible5` and `Nstar5` -/

/-- A deterministic estimator with error probability `≤ δ` on the class gives a
feasible noisy comparator. This is the noisy analogue of
`CleanMinimaxDefinition.deterministic_feasible`. -/
theorem deterministic_feasible5 (L n : ℕ) (δ : ℝ)
    (A : (Fin n → DNARead L) → DNAGenome)
    (hA : ∀ S, InClass L L S →
      eventProb (noisy5Law S L) n (fun r => ¬ IsRotation (A r) S) ≤ δ) :
    Feasible5 L L n δ := by
  classical
  let C := Finset.univ.image A
  let K := fun r D => if D = A r then (1 : ℝ) else 0
  have hmem (r : Fin n → DNARead L) : A r ∈ C :=
    Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
  refine ⟨C, K, ?_, ?_⟩
  · intro r
    refine ⟨fun D => by dsimp [K]; split_ifs <;> norm_num, ?_⟩
    dsimp [K]
    rw [Finset.sum_ite_eq', ite_eq_left (hmem r)]
  · intro S hS
    have he (r : Fin n → DNARead L) :
        errorMass K C r S = (if IsRotation (A r) S then 0 else 1) := by
      unfold errorMass
      rw [Finset.sum_eq_single (A r)]
      · simp [K]
      · intro D _ hD
        simp [K, hD]
      · exact fun h => False.elim (h (hmem r))
    simp_rw [he]
    refine le_trans ?_ (hA S hS)
    unfold eventProb
    apply Finset.sum_le_sum
    intro r _
    by_cases hr : IsRotation (A r) S <;> simp [hr]

/-- At the audited threshold the estimator is a feasible comparator, assuming
uniqueness. -/
theorem feasible5_estimator (hL : 2 ≤ L) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8)
    (n : ℕ)
    (hn : 14000 * (L : ℝ) *
      (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) ≤ (n : ℝ))
    (huniq : UniqueProfile L (by omega)) :
    Feasible5 L L n δ := by
  refine deterministic_feasible5 L n δ (estimator (by omega) n) ?_
  intro S hS
  obtain ⟨-, hLS, hSL, -⟩ := hS
  obtain ⟨slen, spos, ssym⟩ := S
  have hlen : L = slen := le_antisymm hLS hSL
  subst hlen
  exact eventProb_not_isRotation_le ⟨L, spos, ssym⟩ hL δ hδ0 hδ n hn huniq

/-- `Nstar5` is at most any feasible sample size. -/
theorem Nstar5_le_of_feasible {B L n : ℕ} {δ : ℝ} (hex : ∃ m, Feasible5 B L m δ)
    (h : Feasible5 B L n δ) : Nstar5 B L δ hex ≤ n :=
  Nat.find_min' hex h

/-- The `B = L` upper bound at the audited threshold, assuming uniqueness. -/
theorem Nstar5_full_length_le (hL : 2 ≤ L) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8)
    (huniq : UniqueProfile L (by omega)) (hex : ∃ n, Feasible5 L L n δ) :
    (Nstar5 L L δ hex : ℝ) ≤
      15000 * (L : ℝ) * (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) := by
  set X : ℝ := (L : ℝ) * (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ))
  have hX : 6 ≤ X := X_ge_six L hL δ hδ0 hδ
  let n := ⌈14000 * X⌉₊
  have hn : 14000 * (L : ℝ) *
      (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) ≤ (n : ℝ) := by
    have := Nat.le_ceil (14000 * X)
    simpa [n, X, mul_assoc] using this
  have hfeas : Feasible5 L L n δ := feasible5_estimator hL δ hδ0 hδ n hn huniq
  have hle : Nstar5 L L δ hex ≤ n := Nstar5_le_of_feasible hex hfeas
  have hcast : (n : ℝ) ≤ 15000 * X := ceil_14000_le X hX
  calc (Nstar5 L L δ hex : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    _ ≤ 15000 * X := hcast
    _ = 15000 * (L : ℝ) *
        (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) := by ring

/-- At the audited threshold the estimator is a feasible comparator for
every `L ≥ 2` (uniqueness is discharged by the phase reconstruction). -/
theorem feasible5_estimator_unconditional (hL : 2 ≤ L) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 8) (n : ℕ)
    (hn : 14000 * (L : ℝ) *
      (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) ≤ (n : ℝ)) :
    Feasible5 L L n δ :=
  feasible5_estimator hL δ hδ0 hδ n hn (Noisy5BLCharacter.uniqueProfile_all hL)

/-- The `B = L` upper bound for every `L ≥ 2`, with no uniqueness
hypothesis. -/
theorem Nstar5_full_length_le_unconditional (hL : 2 ≤ L) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8)
    (hex : ∃ n, Feasible5 L L n δ) :
    (Nstar5 L L δ hex : ℝ) ≤
      15000 * (L : ℝ) * (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) :=
  Nstar5_full_length_le hL δ hδ0 hδ
    (Noisy5BLCharacter.uniqueProfile_all hL) hex

/-- The same upper bound unconditionally for `L ≤ 9`. -/
theorem Nstar5_full_length_le_of_le_nine (hL : 2 ≤ L) (h9 : L ≤ 9)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8)
    (hex : ∃ n, Feasible5 L L n δ) :
    (Nstar5 L L δ hex : ℝ) ≤
      15000 * (L : ℝ) * (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) :=
  Nstar5_full_length_le hL δ hδ0 hδ (uniqueProfile_of_le_nine (by omega) h9) hex

end AssemblyP1.Noisy5BLDecoder
