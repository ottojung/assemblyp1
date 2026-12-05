import AssemblyP1.PublicReadModel
import AssemblyP1.GenomeSpectrumFibre
import AssemblyP1.HellingerExponentialDecay

/-! Exact known-length identifiability and exponential strict ML recovery.
The spectrum fibre is the actual quotient by circular rotations. -/
namespace AssemblyP1.KnownLengthIdentifiability
open SourceFaithfulIs ResearchQuestions ResearchPopulation ResearchStatistics
open PublicReadModel DNAReadModel ExactReadLikelihood
open GenomeSpectrumFibre SpectrumFibreBurnside GenomeOrbitAdapter GeometricMAPConsistency
open FiniteReadRecovery FiniteReadRecoveryGenome
open scoped Classical BigOperators

/-- At equal lengths, normalized read-law equality is integer-spectrum equality. -/
theorem law_eq_iff_count_eq (S D : DNAGenome) (L : ℕ) (hlen : D.len = S.len) :
    readLaw D L = readLaw S L ↔ readCount D L = readCount S L := by
  constructor
  · intro h
    funext w
    have hw := congrFun h w
    change circularReadPMF D L w = circularReadPMF S L w at hw
    rw [← readMass_eq_circularReadPMF, ← readMass_eq_circularReadPMF] at hw
    simp only [readMass, Rat.cast_div, Rat.cast_natCast, hlen] at hw
    have hn : (S.len : ℝ) ≠ 0 := by exact_mod_cast S.len_pos.ne'
    exact_mod_cast (div_left_inj' hn).mp hw
  · intro h
    funext w
    change circularReadPMF D L w = circularReadPMF S L w
    rw [← readMass_eq_circularReadPMF, ← readMass_eq_circularReadPMF]
    simp [readMass, hlen, h]

/-- Exact likelihood ties for every observation, not merely the population. -/
theorem sample_likelihood_eq_of_law_eq (S D : DNAGenome) (L n : ℕ)
    (h : readLaw D L = readLaw S L) (t : DNAReadTuple L n) :
    exactMultinomialLikelihood D L n t = exactMultinomialLikelihood S L n t := by
  apply le_antisymm
  · apply (exact_le_iff_tuple_le D S L n t).mpr
    rw [h]
  · apply (exact_le_iff_tuple_le S D L n t).mpr
    rw [h]

/-- A fibre contains exactly one rotation class iff every equal-spectrum
same-length genome is a rotation of the truth. -/
theorem fibre_one_iff (S : DNAGenome) (L : ℕ) :
    spectrumFibreCard S L = 1 ↔
      ∀ D : DNAGenome, D.len = S.len → readCount D L = readCount S L → IsRotation D S := by
  rcases S with ⟨G,hG,s⟩
  let S : DNAGenome := ⟨G,hG,s⟩
  change spectrumFibreCard S L = 1 ↔ _
  let _ : NeZero G := ⟨hG.ne'⟩
  let c := readCount S L
  let T : Fibre G L c := ⟨zWord s, fun w => by
    rw [mult_zWord]; rfl⟩
  let q : FibreOrbit G L c := Quotient.mk _ T
  change Fintype.card (FibreOrbit G L c) = 1 ↔ _
  constructor
  · intro hc D hd hs
    rcases D with ⟨K,hK,d⟩
    change K = G at hd
    subst K
    let U : Fibre G L c := ⟨zWord d,fun w => by
      rw [mult_zWord]
      exact (congrFun hs w).trans rfl⟩
    obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp hc
    have he : Quotient.mk (AddAction.orbitRel (ZMod G) (Fibre G L c)) T =
        Quotient.mk _ U := (hx _).trans (hx _).symm
    obtain ⟨j,hj⟩ := (fibre_orbit_iff c T U).mp he
    refine ⟨rfl,?_⟩
    have hr := fin_rotation_of_zmod hG U.val T.val j hj
    simpa [U,T,finSpelling_zWord] using hr
  · intro h
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨q,?_⟩
    intro x
    induction x using Quotient.inductionOn with
    | _ U =>
      let D : DNAGenome := ⟨G,hG,finSpelling U.val⟩
      have hs : readCount D L = c := by
        funext w
        change OrientedRigidity.specCount hG (finSpelling U.val) w = c w
        rw [← mult_eq_specCount]
        exact U.property w
      obtain ⟨_,k,hk⟩ := h D rfl hs
      have he : T.val = rotWord U.val (k : ZMod G) := by
        funext i
        have hh := hk ⟨i.val,i.val_lt⟩
        change finSpelling U.val ⟨(i.val+k)%G,Nat.mod_lt _ hG⟩ = s ⟨i.val,i.val_lt⟩ at hh
        unfold finSpelling at hh
        change s ⟨i.val,i.val_lt⟩ = U.val (i+(k : ZMod G))
        rw [ZMod.natCast_mod,Nat.cast_add,ZMod.natCast_zmod_val] at hh
        exact hh.symm
      exact ((fibre_orbit_iff c T U).mpr ⟨_,he⟩).symm

theorem fibre_one_iff_law (S : DNAGenome) (L : ℕ) :
    spectrumFibreCard S L = 1 ↔
      ∀ D : DNAGenome, D.len = S.len → readLaw D L = readLaw S L → IsRotation D S := by
  rw [fibre_one_iff]
  exact forall_congr' (fun D => forall_congr' (fun h => by rw [law_eq_iff_count_eq S D L h]))

/-- Strict population preference modulo rotation is exactly identifiability. -/
theorem population_unique_iff (S : DNAGenome) (L : ℕ) (R : Population S L) :
    spectrumFibreCard S L = 1 ↔
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D < R.likelihood S ∨ IsRotation D S := by
  rw [fibre_one_iff_law]
  constructor
  · intro h D hlen
    rcases lt_or_eq_of_le (truth_maximizes_population_likelihood S D L) with hl | he
    · exact Or.inl hl
    · exact Or.inr (h D hlen ((population_tie_iff_same_read_law S D L).mp he))
  · intro h D hlen hlaw
    rcases h D hlen with hl | hr
    · exact False.elim ((ne_of_lt hl) ((population_tie_iff_same_read_law S D L).mpr hlaw))
    · exact hr

/-- If the fibre is ambiguous, one fixed nonrotation ties the truth on
every finite sample, independently of the realized observations. -/
theorem persistent_tie (S : DNAGenome) (L : ℕ) (h : spectrumFibreCard S L ≠ 1) :
    ∃ D : DNAGenome, D.len = S.len ∧ ¬ IsRotation D S ∧
      ∀ r : ReadSample S L, r.likelihood D = r.likelihood S := by
  classical
  have hn : ¬ (∀ D : DNAGenome, D.len = S.len → readLaw D L = readLaw S L → IsRotation D S) :=
    fun he => h ((fibre_one_iff_law S L).mpr he)
  push Not at hn
  obtain ⟨D,hlen,hlaw,hrot⟩ := hn
  exact ⟨D,hlen,hrot,fun r => sample_likelihood_eq_of_law_eq S D L r.size hlaw r.reads⟩

/-- The complete finite set of all wrong same-length competitors. -/
noncomputable def alternatives (S : DNAGenome) : Finset DNAGenome :=
  (PrimitiveP2FiniteClass.shortGenomes S.len).filter
    (fun D => D.len = S.len ∧ ¬ IsRotation D S)

theorem mem_alternatives (S D : DNAGenome) :
    D ∈ alternatives S ↔ D.len = S.len ∧ ¬ IsRotation D S := by
  simp [alternatives,PrimitiveP2FiniteClass.mem_shortGenomes]
  omega

/-- All same-length nonrotations are strictly beaten on a sample. -/
def success (S : DNAGenome) {L n : ℕ} (t : DNAReadTuple L n) : Prop :=
  ∀ D : DNAGenome, D.len = S.len →
    exactMultinomialLikelihood D L n t < exactMultinomialLikelihood S L n t ∨
      IsRotation D S

theorem failure_iff (S : DNAGenome) {L n : ℕ} (t : DNAReadTuple L n) :
    ¬ success S t ↔ ResearchRecovery.CandidateError S (alternatives S) L n t := by
  unfold success ResearchRecovery.CandidateError
  push Not
  constructor
  · rintro ⟨D,hlen,hscore,hrot⟩
    exact ⟨D,(mem_alternatives S D).mpr ⟨hlen,hrot⟩,hscore⟩
  · rintro ⟨D,hm,hscore⟩
    exact ⟨D, (mem_alternatives S D).mp hm |>.1, hscore,
      (mem_alternatives S D).mp hm |>.2⟩

/-- Observe each genomic start exactly once. The empirical distribution
is then the true read law, so the exact ML maximizers are exactly the
population maximizers. For an identifiable truth this finite sample
strictly beats every same-length nonrotation. -/
theorem full_start_sample_success (S : DNAGenome) (L : ℕ)
    (h : spectrumFibreCard S L = 1) :
    success S (fun i : Fin S.len => S.window L i) := by
  let t : DNAReadTuple L S.len := fun i => S.window L i
  have hemp : (fun w => (BalancedSampleAttainment.empiricalMass L S.len t w:ℝ)) =
      readLaw S L := by
    funext w
    change (BalancedSampleAttainment.empiricalMass L S.len t w:ℝ) = circularReadPMF S L w
    rw [← readMass_eq_circularReadPMF]
    unfold BalancedSampleAttainment.empiricalMass readMass observedCount readCount
    rw [Finset.card_filter]
  intro D hd
  have hp := BalancedSampleAttainment.empirical_product_optimal L S.len S.len_pos t
    (readLaw D L) (circularReadPMF_isPmf D L)
  have he := BalancedSampleAttainment.empirical_product_tie_iff L S.len S.len_pos t
    (readLaw D L) (circularReadPMF_isPmf D L)
  change tupleLikelihood (readLaw D L) S.len t ≤
    tupleLikelihood (fun w => (BalancedSampleAttainment.empiricalMass L S.len t w:ℝ)) S.len t at hp
  change (tupleLikelihood (readLaw D L) S.len t =
    tupleLikelihood (fun w => (BalancedSampleAttainment.empiricalMass L S.len t w:ℝ)) S.len t ↔ readLaw D L = (fun w => (BalancedSampleAttainment.empiricalMass L S.len t w:ℝ))) at he
  rw [hemp] at hp he
  rcases lt_or_eq_of_le ((exact_le_iff_tuple_le D S L S.len t).mpr hp) with hl | hl
  · exact Or.inl hl
  · right
    apply (fibre_one_iff_law S L).mp h D hd
    apply he.mp
    exact le_antisymm hp ((exact_le_iff_tuple_le S D L S.len t).mp hl.ge)

/-- Nonidentifiability forces a tied nonrotation for every possible sample. -/
theorem success_impossible_of_nonidentifiable (S : DNAGenome) (L : ℕ)
    (h : spectrumFibreCard S L ≠ 1) {n : ℕ} (t : DNAReadTuple L n) :
    ¬ success S t := by
  intro hs
  apply h
  apply (fibre_one_iff_law S L).mpr
  intro D hd hlaw
  rcases hs D hd with hl | hr
  · exact False.elim ((ne_of_lt hl) (sample_likelihood_eq_of_law_eq S D L n hlaw t))
  · exact hr

theorem sample_success_transport (S : DNAGenome) (L : ℕ) (R : Population S L)
    (n : ℕ) :
    (ProbabilityOf r from R that
      ∀ D : DNAGenome, D.len = S.len →
        r.likelihood D < r.likelihood S ∨ IsRotation D S).probability n =
    R.probability (n+1) (success S) :=
  R.sampleProbabilities_eq_observed _ n _ (fun _ => Iff.rfl)

/-- The probability of a unique ML rotation class is zero at every positive
sample size when the complete spectrum is ambiguous. -/
theorem zero_of_nonidentifiable (S : DNAGenome) (L : ℕ) (R : Population S L)
    (h : spectrumFibreCard S L ≠ 1) (n : ℕ) :
    (ProbabilityOf r from R that
      ∀ D : DNAGenome, D.len = S.len →
        r.likelihood D < r.likelihood S ∨ IsRotation D S).probability n = 0 := by
  rw [sample_success_transport]
  unfold Population.probability ResearchStatistics.probability eventProb
  simp only [ite_eq_right (success_impossible_of_nonidentifiable S L h _), Finset.sum_const_zero]

/-- A singleton spectrum fibre is necessary and sufficient for simultaneous
strict ML recovery with exponentially small error. Constants are chosen
once, before the sample-size quantifier. -/
theorem decay_iff (S : DNAGenome) (L : ℕ) (R : Population S L) :
    spectrumFibreCard S L = 1 ↔
      (ProbabilityOf r from R that
        ∀ D : DNAGenome, D.len = S.len →
          r.likelihood D < r.likelihood S ∨ IsRotation D S).TendsToOneExponentially := by
  constructor
  · intro hi
    let Θ := readLawFamily (alternatives S) L
    have hdistinct : ∀ q ∈ Θ, readLaw S L ≠ q := by
      intro q hq he
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hl,hr⟩ := (mem_alternatives S D).mp hD
      exact hr ((fibre_one_iff_law S L).mp hi D hl he.symm)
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
    have he : R.probability (n+1) (fun t => ¬ success S t) ≤
        (Θ.card:ℝ)*Real.exp (-((n+1:ℕ):ℝ)*(-Real.log b)) := by
      unfold Population.probability
      rw [probability_congr S L (n+1) _ _ (failure_iff S),
        ResearchRecovery.candidate_probability_eq]
      exact HellingerExponentialDecay.eventProb_wrong_le_exp_neg
        (readLaw S L) Θ (n+1) b (circularReadPMF_isPmf S L)
        (readLawFamily_all_pmf _ L) (fun q hq => (ha q hq).trans hab) hb0 hb1
    have hs := R.probability_add_complement (n+1) (success S)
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
    rw [zero_of_nonidentifiable S L R hi n] at h
    linarith

end AssemblyP1.KnownLengthIdentifiability
