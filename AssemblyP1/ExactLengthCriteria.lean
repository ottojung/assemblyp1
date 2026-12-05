import AssemblyP1.KnownLengthIdentifiability
import AssemblyP1.UnbridgeableIdentifiability

/-! Exact length-ceiling ML and geometric-prior MAP identifiability.
The criterion is about strict recovery of a rotation class, not tie-breaking. -/
namespace AssemblyP1.ExactLengthCriteria
open SourceFaithfulIs ResearchQuestions ResearchPopulation ResearchStatistics
open PublicReadModel DNAReadModel DNABoundedReadModel ExactReadLikelihood
open GenomeSpectrumFibre SpectrumFibreBurnside GenomeOrbitAdapter GeometricMAPConsistency
open FiniteReadRecovery FiniteReadRecoveryGenome LengthPriorMAP BoundedLengthOrbitML
open MeasureTheory Filter IidStreamMeasure CountableMAPConsistency
open scoped Classical BigOperators

/-- The complete finite set of all wrong bounded-length competitors. -/
noncomputable def alternatives (S : DNAGenome) (B : ℕ) : Finset DNAGenome :=
  (PrimitiveP2FiniteClass.shortGenomes B).filter
    (fun D => D.len ≤ B ∧ ¬ IsRotation D S)

theorem mem_alternatives (S D : DNAGenome) (B : ℕ) :
    D ∈ alternatives S B ↔ D.len ≤ B ∧ ¬ IsRotation D S := by
  simp [alternatives,PrimitiveP2FiniteClass.mem_shortGenomes]

/-- All bounded-length nonrotations are strictly beaten on a sample. -/
def success (S : DNAGenome) (B : ℕ) {L n : ℕ} (t : DNAReadTuple L n) : Prop :=
  ∀ D : DNAGenome, D.len ≤ B →
    exactMultinomialLikelihood D L n t < exactMultinomialLikelihood S L n t ∨
      IsRotation D S

theorem failure_iff (S : DNAGenome) (B : ℕ) {L n : ℕ} (t : DNAReadTuple L n) :
    ¬ success S B t ↔ ResearchRecovery.CandidateError S (alternatives S B) L n t := by
  unfold success ResearchRecovery.CandidateError
  push Not
  constructor
  · rintro ⟨D,hlen,hscore,hrot⟩
    exact ⟨D,(mem_alternatives S D B).mpr ⟨hlen,hrot⟩,hscore⟩
  · rintro ⟨D,hm,hscore⟩
    exact ⟨D, (mem_alternatives S D B).mp hm |>.1, hscore,
      (mem_alternatives S D B).mp hm |>.2⟩

/-- Nonidentifiability forces a tied nonrotation for every possible sample. -/
theorem success_impossible_of_nonidentifiable (S : DNAGenome) (L B : ℕ)
    (h : ¬ (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S)) {n : ℕ} (t : DNAReadTuple L n) :
    ¬ success S B t := by
  intro hs
  apply h
  intro D hd hlaw
  rcases hs D hd with hl | hr
  · exact False.elim ((ne_of_lt hl) (KnownLengthIdentifiability.sample_likelihood_eq_of_law_eq S D L n hlaw t))
  · exact hr

theorem sample_success_transport (S : DNAGenome) (L B : ℕ) (R : Population S L)
    (n : ℕ) :
    (ProbabilityOf r from R that
      ∀ D : DNAGenome, D.len ≤ B →
        r.likelihood D < r.likelihood S ∨ IsRotation D S).probability n =
    R.probability (n+1) (success S B) :=
  R.sampleProbabilities_eq_observed _ n _ (fun _ => Iff.rfl)

/-- The probability of a unique ML rotation class is zero at every positive
sample size when the bounded family is nonidentifiable. -/
theorem zero_of_nonidentifiable (S : DNAGenome) (L B : ℕ) (R : Population S L)
    (h : ¬ (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S)) (n : ℕ) :
    (ProbabilityOf r from R that
      ∀ D : DNAGenome, D.len ≤ B →
        r.likelihood D < r.likelihood S ∨ IsRotation D S).probability n = 0 := by
  rw [sample_success_transport]
  unfold Population.probability ResearchStatistics.probability eventProb
  simp only [ite_eq_right (success_impossible_of_nonidentifiable S L B h _), Finset.sum_const_zero]

/-- Absence of same-law competitors is necessary and sufficient for simultaneous
strict ML recovery with exponentially small error. Constants are chosen
once, before the sample-size quantifier. -/
theorem decay_iff (S : DNAGenome) (L B : ℕ) (R : Population S L) :
    (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S) ↔
      (ProbabilityOf r from R that
        ∀ D : DNAGenome, D.len ≤ B →
          r.likelihood D < r.likelihood S ∨ IsRotation D S).TendsToOneExponentially := by
  constructor
  · intro hi
    let Θ := readLawFamily (alternatives S B) L
    have hdistinct : ∀ q ∈ Θ, readLaw S L ≠ q := by
      intro q hq he
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hl,hr⟩ := (mem_alternatives S D B).mp hD
      exact hr (hi D hl he.symm)
    obtain ⟨a,ha0,ha1,ha⟩ :=
      HellingerExponentialDecay.exists_uniform_affinity_lt_one (readLaw S L) Θ
        (circularReadPMF_isPmf S L) (readLawFamily_all_pmf _ L) hdistinct
    let b : ℝ := (a+1)/2
    have hb0 : 0 < b := by dsimp [b]; linarith
    have hb1 : b < 1 := by dsimp [b]; linarith
    have hab : a ≤ b := by dsimp [b]; linarith
    refine ⟨(Θ.card:ℝ)+1,-Real.log b,by positivity,
      neg_pos.mpr ((Real.log_neg_iff hb0).mpr hb1),fun n => ?_⟩
    rw [sample_success_transport]
    refine ⟨?_,probability_le_one S L (n+1) _⟩
    have he : R.probability (n+1) (fun t => ¬ success S B t) ≤
        (Θ.card:ℝ)*Real.exp (-((n+1:ℕ):ℝ)*(-Real.log b)) := by
      unfold Population.probability
      rw [probability_congr S L (n+1) _ _ (failure_iff S B),
        ResearchRecovery.candidate_probability_eq]
      exact HellingerExponentialDecay.eventProb_wrong_le_exp_neg
        (readLaw S L) Θ (n+1) b (circularReadPMF_isPmf S L)
        (readLawFamily_all_pmf _ L) (fun q hq => (ha q hq).trans hab) hb0 hb1
    have hs := R.probability_add_complement (n+1) (success S B)
    push_cast at he
    have hpos := Real.exp_pos (- -Real.log b * (n+1:ℝ))
    rw [show - -Real.log b * (n+1:ℝ) = -(n+1:ℝ)*(-Real.log b) by ring] at hpos ⊢
    linarith
  · rintro ⟨C,c,hC,hc,hbound⟩
    by_contra hi
    obtain ⟨n,hn⟩ := exists_nat_gt (C/c)
    have hn' := (div_lt_iff₀ hc).mp hn
    have hbig : C < Real.exp (c*(n+1:ℝ)) := by
      nlinarith [Real.add_one_le_exp (c*(n+1:ℝ))]
    have hsmall : C * Real.exp (-c*(n+1:ℝ)) < 1 := by
      rw [show -c*(n+1:ℝ) = -(c*(n+1:ℝ)) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact (div_lt_one (Real.exp_pos _)).mpr hbig
    have h := (hbound n).1
    rw [zero_of_nonidentifiable S L B R hi n] at h
    linarith


/-- Every rotation class has a concrete circular genome representative. -/
theorem rotationClass_surjective : Function.Surjective rotationClass := by
  rintro ⟨k,o⟩
  induction o using Quotient.inductionOn with
  | _ z =>
    refine ⟨⟨k+1,Nat.succ_pos k,finSpelling z⟩,?_⟩
    change orbitOf k (fun j => finSpelling z ⟨j.val,ZMod.val_lt j⟩) = orbitOf k z
    congr 1
    funext j
    simp [finSpelling]

theorem rotationClass_length (S : DNAGenome) :
    (rotationClass S).1 + 1 = S.len := by
  rcases S with ⟨G,hG,s⟩
  cases G with
  | zero => exact (Nat.not_lt_zero _ hG).elim
  | succ k => rfl

theorem rotationClass_eq_iff (D S : DNAGenome) :
    rotationClass D = rotationClass S ↔ IsRotation D S := by
  constructor
  · intro h
    have hlen : D.len = S.len := by
      rw [← rotationClass_length D,← rotationClass_length S,h]
    rcases S with ⟨G,hG,s⟩
    rcases D with ⟨H,hH,d⟩
    change H = G at hlen
    subst H
    cases G with
    | zero => exact (Nat.not_lt_zero _ hG).elim
    | succ k =>
      let zD : ZMod (k+1) → DNA := zWord d
      let zS : ZMod (k+1) → DNA := zWord s
      change orbitOf k zD = orbitOf k zS at h
      have he : Quotient.mk (rotSetoid DNA (k+1)) zD =
          Quotient.mk (rotSetoid DNA (k+1)) zS := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      obtain ⟨j,hj⟩ := Quotient.exact he
      refine ⟨rfl,?_⟩
      simpa [zD,zS,finSpelling_zWord] using fin_rotation_of_zmod hG zD zS j hj
  · rintro ⟨hlen,hrot⟩
    rcases S with ⟨G,hG,s⟩
    rcases D with ⟨H,hH,d⟩
    change H = G at hlen
    subst H
    cases G with
    | zero => exact (Nat.not_lt_zero _ hG).elim
    | succ k =>
      change PopulationReduction.RotEquiv hG d s at hrot
      have hr : PopulationReduction.RotEquiv hG (finSpelling (zWord d)) (finSpelling (zWord s)) := by
        simpa only [finSpelling_zWord] using hrot
      exact congrArg (Sigma.mk (β:=OrbitAt DNA) k) (fin_rotation_quotient_eq hG _ _ hr)

theorem readStream_eq_orbit (S : DNAGenome) (L : ℕ) :
    streamMeasure (orbitLaw L (rotationClass S)) (orbitLaw_isPmf L _) = readStream S L := by
  unfold readStream
  have hstream {p q : DNARead L → ℝ} (hp : IsPmf p) (hq : IsPmf q)
      (he : p=q) : streamMeasure p hp = streamMeasure q hq := by subst q; rfl
  exact hstream _ _ (rotationClass_readLaw S L)

/-- Geometric weights strictly decrease with length. -/
theorem weight_lt_iff_length (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1)
    (d s : GenomeClass) :
    orbitWeight β d < orbitWeight β s ↔ s.1+1 < d.1+1 := by
  unfold orbitWeight
  exact (pow_lt_pow_iff_right_of_lt_one₀ hβ hβ1)

theorem geom_valid (β : ℝ) (hm : β < geometricPriorLimit) :
    (Fintype.card DNA:ℝ)*β < 1 := by
  rw [geometricPriorLimit_value] at hm
  norm_num [DNA]
  linarith

/-- The exact shortest-law-representative criterion for geometric MAP.
Positive predictive mass is included at every prefix. -/
theorem geometric_MAP_iff (S : DNAGenome) (L : ℕ) (R : Population S L)
    (β : ℝ) (hβ : 0 < β) (hm : β < geometricPriorLimit) :
    (∀ D : DNAGenome, D.len ≤ S.len → readLaw D L = readLaw S L → IsRotation D S) ↔
      R.AlmostSurelyValidAndEventually (fun _ r => PositiveMarginal β r)
        (fun _ r => IsUniqueMaximizer (geometricPosterior β r) (rotationClass S)) := by
  have hβ1 : β < 1 := by rw [geometricPriorLimit_value] at hm; linarith
  have hgeom := geom_valid β hm
  let s := rotationClass S
  have hlen := rotationClass_length S
  have hμ := readStream_eq_orbit S L
  have : IsProbabilityMeasure (readStream S L) := streamMeasure_prob _ _
  constructor
  · intro hi
    have htwin : ∀ d : GenomeClass, d ≠ s → orbitLaw L d = orbitLaw L s →
        orbitWeight β d < orbitWeight β s := by
      intro d hd hlaw
      obtain ⟨D,rfl⟩ := rotationClass_surjective d
      apply (weight_lt_iff_length β hβ hβ1 _ _).mpr
      rw [rotationClass_length D,show s.1+1 = S.len from hlen]
      by_contra! hle
      apply hd
      apply (rotationClass_eq_iff D S).mpr
      apply hi D hle
      change orbitLaw L (rotationClass D) = orbitLaw L (rotationClass S) at hlaw
      simpa only [rotationClass_readLaw] using hlaw
    have hc : Countable GenomeClass := by unfold GenomeClass OrbitSpace; infer_instance
    have h := ae_eventual_unique_MAP (orbitLaw L) (orbitLaw_isPmf L) (orbitWeight β)
      (fun d => pow_nonneg hβ.le _) (orbitWeight_summable β hβ hgeom) s
      (pow_pos hβ _) htwin
    have hp := ae_positive_likelihood (orbitLaw L s) (orbitLaw_isPmf L s)
    rw [show streamMeasure (orbitLaw L s) (orbitLaw_isPmf L s) = readStream S L from hμ] at h hp
    unfold Population.AlmostSurelyValidAndEventually Population.AlmostSurely
    filter_upwards [h,hp] with x hx hpos
    have hmar (n : ℕ) := marginal_pos_of_true_likelihood β hβ hgeom L n (readPrefix n x) s (hpos n)
    obtain ⟨N,hN⟩ := hx
    exact ⟨hmar,N,fun n hn d hd => div_lt_div_of_pos_right (hN n hn d hd) (hmar n)⟩
  · intro h D hle hlaw
    by_contra hrot
    have hd : rotationClass D ≠ s := fun he => hrot ((rotationClass_eq_iff D S).mp he)
    have hLaws : orbitLaw L (rotationClass D) = orbitLaw L s := by
      change orbitLaw L (rotationClass D) = orbitLaw L (rotationClass S)
      simpa only [rotationClass_readLaw] using hlaw
    have hweight : orbitWeight β s ≤ orbitWeight β (rotationClass D) := by
      apply le_of_not_gt
      intro hh
      have hh' := (weight_lt_iff_length β hβ hβ1 _ _).mp hh
      rw [rotationClass_length D,show s.1+1 = S.len from hlen] at hh'
      omega
    unfold Population.AlmostSurelyValidAndEventually Population.AlmostSurely at h
    have hf : ∀ᵐ _x ∂readStream S L, False := by
      filter_upwards [h] with x hx
      obtain ⟨hv,N,hN⟩ := hx
      have hlt := hN N le_rfl (rotationClass D) hd
      have hge : geometricPosterior β (readPrefix N x) s ≤
          geometricPosterior β (readPrefix N x) (rotationClass D) := by
        unfold geometricPosterior orbitPosterior
        apply div_le_div_of_nonneg_right _ (hv N).le
        change orbitWeight β s * tupleLikelihood (orbitLaw L s) N (readPrefix N x) ≤
          orbitWeight β (rotationClass D) * tupleLikelihood (orbitLaw L (rotationClass D)) N (readPrefix N x)
        rw [hLaws]
        exact mul_le_mul_of_nonneg_right hweight (tupleLikelihood_nonneg _ _ _ (orbitLaw_isPmf L s).1)
      exact (not_lt_of_ge hge) hlt
    exact (Filter.Eventually.exists hf).elim (fun _ hfalse => hfalse)

/-- A single C determines the absolute scale of every same-law genome. -/
theorem run_law_length_multiple (m L : ℕ) (hL : 0 < L) (D : DNAGenome)
    (h : readLaw D L = readLaw (UnbridgeableIdentifiability.runGenome m) L) :
    (UnbridgeableIdentifiability.runGenome m).len ∣ D.len := by
  let S := UnbridgeableIdentifiability.runGenome m
  have hmul (w : DNARead L) : readCount D L w * S.len = readCount S L w * D.len := by
    have hw := congrFun h w
    change circularReadPMF D L w = circularReadPMF S L w at hw
    rw [circularReadPMF_eq_count,circularReadPMF_eq_count] at hw
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast D.len_pos.ne')
      (by exact_mod_cast S.len_pos.ne')).mp hw
  have hgcd : PopulationReduction.IsGcdOne (readCount S L) := by
    intro g hg
    have hs : g ∣ ∑ w : DNARead L, if w ⟨0,hL⟩ = (1:DNA) then readCount S L w else 0 := by
      apply Finset.dvd_sum
      intro w _
      split_ifs
      · exact hg w
      · exact dvd_zero _
    rw [UnbridgeableIdentifiability.marginal_count S L hL 1,UnbridgeableIdentifiability.run_count_C] at hs
    exact Nat.dvd_one.mp hs
  exact (ScalarPrimitive.ray_multiple (readCount S L) (readCount D L) S.len_pos hgcd hmul).1

theorem run_identifiable_below_double (m L : ℕ) (hL : 0 < L) (D : DNAGenome)
    (hB : D.len < 2*(UnbridgeableIdentifiability.runGenome m).len)
    (h : readLaw D L = readLaw (UnbridgeableIdentifiability.runGenome m) L) :
    IsRotation D (UnbridgeableIdentifiability.runGenome m) := by
  let S := UnbridgeableIdentifiability.runGenome m
  obtain ⟨k,hk⟩ := run_law_length_multiple m L hL D h
  have hpos := D.len_pos
  have hS := S.len_pos
  change D.len = S.len*k at hk
  change D.len < 2*S.len at hB
  have hk1 : k = 1 := by
    by_contra hn
    have hk2 : 2 ≤ k := by by_contra! hh; interval_cases k <;> simp_all
    nlinarith
  have he : D.len = S.len := by simpa [hk1] using hk
  exact (KnownLengthIdentifiability.fibre_one_iff_law S L).mp
    (UnbridgeableIdentifiability.fibre_one_positive m L hL) D he h


/-- The normalized-law criterion is also equivalent to population uniqueness
among genomes of any prescribed bounded length. -/
theorem bounded_population_iff (S : DNAGenome) (L B : ℕ) (R : Population S L) :
    (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S) ↔
      ∀ D : DNAGenome, D.len ≤ B →
        R.likelihood D < R.likelihood S ∨ IsRotation D S := by
  constructor
  · intro h D hB
    rcases lt_or_eq_of_le (truth_maximizes_population_likelihood S D L) with hl | he
    · exact Or.inl hl
    · exact Or.inr (h D hB ((population_tie_iff_same_read_law S D L).mp he))
  · intro h D hB hlaw
    rcases h D hB with hl | hr
    · exact False.elim ((ne_of_lt hl) ((population_tie_iff_same_read_law S D L).mpr hlaw))
    · exact hr

/-- Each bounded rotation class has a concrete genome representative. -/
theorem boundedRotationClass_surjective (B : ℕ) (d : BoundedGenomeClass B) :
    ∃ (D : DNAGenome) (h : D.len ≤ B), boundedRotationClass D B h = d := by
  obtain ⟨k,o⟩ := d
  induction o using Quotient.inductionOn with
  | _ z =>
    let D : DNAGenome := ⟨k.val+1,Nat.succ_pos _,finSpelling z⟩
    have h : D.len ≤ B := k.isLt
    refine ⟨D,h,?_⟩
    change truthBounded B k.val k.isLt (fun j => finSpelling z ⟨j.val,ZMod.val_lt j⟩) = _
    have he : (fun j : ZMod (k.val+1) => finSpelling z ⟨j.val,ZMod.val_lt j⟩) = z := by
      funext j
      simp [finSpelling]
    rw [he]
    rfl

theorem bounded_forget (S : DNAGenome) (B : ℕ) (hG : S.len ≤ B) :
    forgetBound (boundedRotationClass S B hG) = rotationClass S := by
  rcases S with ⟨G,hpos,s⟩
  cases G with
  | zero => exact (Nat.not_lt_zero _ hpos).elim
  | succ k => rfl

/-- Exact criterion for strong consistency of bounded ML. -/
theorem bounded_ae_iff (S : DNAGenome) (L B : ℕ) (R : Population S L)
    (hG : S.len ≤ B) :
    (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S) ↔
      R.AlmostSurelyEventually (fun _ r => IsUniqueMaximizer
        (boundedLikelihood B r) (boundedRotationClass S B hG)) := by
  let s := boundedRotationClass S B hG
  have hstream {p q : DNARead L → ℝ} (hp : IsPmf p) (hq : IsPmf q)
      (he : p=q) : streamMeasure p hp = streamMeasure q hq := by subst q; rfl
  have hμ : streamMeasure (boundedLaw L B s) (boundedLaw_isPmf L B s) = readStream S L :=
    hstream _ _ (boundedRotationClass_readLaw S B L hG)
  have : IsProbabilityMeasure (readStream S L) := streamMeasure_prob _ _
  constructor
  · intro hi
    have ht : ∀ d : BoundedGenomeClass B, d ≠ s →
        boundedLaw L B d = boundedLaw L B s → (1:ℝ) < 1 := by
      intro d hd he
      obtain ⟨D,hD,rfl⟩ := boundedRotationClass_surjective B d
      have hlaw : readLaw D L = readLaw S L := by
        change boundedLaw L B (boundedRotationClass D B hD) =
          boundedLaw L B (boundedRotationClass S B hG) at he
        simpa only [boundedRotationClass_readLaw] using he
      have hr := (rotationClass_eq_iff D S).mpr (hi D hD hlaw)
      have heq : boundedRotationClass D B hD = s :=
        forgetBound_injective B (by
          change forgetBound (boundedRotationClass D B hD) = forgetBound (boundedRotationClass S B hG)
          rw [bounded_forget,bounded_forget,hr])
      exact (hd heq).elim
    have h := ae_eventual_unique_MAP (boundedLaw L B) (boundedLaw_isPmf L B)
      (fun _ => (1:ℝ)) (fun _ => zero_le_one)
      (hasSum_fintype (fun _ : BoundedGenomeClass B => (1:ℝ))).summable s zero_lt_one ht
    rw [hμ] at h
    unfold Population.AlmostSurelyEventually Population.AlmostSurely
    filter_upwards [h] with x hx
    obtain ⟨N,hN⟩ := hx
    exact ⟨N,fun n hn D hd => (class_likelihood_lt_iff _ _ _).mpr
      (by simpa only [one_mul] using hN n hn D hd)⟩
  · intro h D hD hlaw
    by_contra hr
    let d := boundedRotationClass D B hD
    have hd : d ≠ s := by
      intro he
      apply hr
      apply (rotationClass_eq_iff D S).mp
      have hh := congrArg forgetBound he
      change forgetBound (boundedRotationClass D B hD) = forgetBound (boundedRotationClass S B hG) at hh
      simpa only [bounded_forget] using hh
    have hLaws : boundedLaw L B d = boundedLaw L B s := by
      change boundedLaw L B (boundedRotationClass D B hD) =
        boundedLaw L B (boundedRotationClass S B hG)
      simpa only [boundedRotationClass_readLaw] using hlaw
    unfold Population.AlmostSurelyEventually Population.AlmostSurely at h
    have hf : ∀ᵐ _x ∂readStream S L, False := by
      filter_upwards [h] with x hx
      obtain ⟨N,hN⟩ := hx
      have hlt := (class_likelihood_lt_iff d s _).mp (hN N le_rfl d hd)
      rw [hLaws] at hlt
      exact (lt_irrefl _ hlt)
    exact (Filter.Eventually.exists hf).elim (fun _ hfalse => hfalse)

/-- The same-law criterion at the true length for MAP is also a finite
bounded-law test. If it holds, every larger finite window below the
next same-law class is identifiable. -/
theorem map_iff_bounded_at_truth (S : DNAGenome) (L : ℕ) (R : Population S L)
    (β : ℝ) (hβ : 0 < β) (hm : β < geometricPriorLimit) :
    R.AlmostSurelyEventually (fun _ r => IsUniqueMaximizer
      (boundedLikelihood S.len r) (boundedRotationClass S S.len le_rfl)) ↔
    R.AlmostSurelyValidAndEventually (fun _ r => PositiveMarginal β r)
      (fun _ r => IsUniqueMaximizer (geometricPosterior β r) (rotationClass S)) :=
  (bounded_ae_iff S L S.len R le_rfl).symm.trans (geometric_MAP_iff S L R β hβ hm)

#print axioms decay_iff
#print axioms bounded_population_iff
#print axioms bounded_ae_iff
#print axioms geometric_MAP_iff
#print axioms run_identifiable_below_double
#print axioms map_iff_bounded_at_truth

end AssemblyP1.ExactLengthCriteria
