import AssemblyP1.KnownLengthIdentifiability

/-! Independent symmetric nucleotide substitutions with a known mismatch
probability. The channel is a product of four-letter symmetric channels. -/
namespace AssemblyP1.NoisyReadModel
open ResearchQuestions ResearchPopulation FiniteReadRecovery
open FiniteReadRecoveryGenome PopulationGibbs
open scoped BigOperators Classical

/-- Probability of observing y when the underlying nucleotide is x. -/
noncomputable def baseChannel (ε : ℝ) (x y : DNA) : ℝ :=
  if x = y then 1-ε else ε/3

theorem baseChannel_nonneg (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x y : DNA) :
    0 ≤ baseChannel ε x y := by
  unfold baseChannel
  split <;> linarith

theorem baseChannel_sum (ε : ℝ) (x : DNA) :
    ∑ y : DNA, baseChannel ε x y = 1 := by
  fin_cases x <;> simp [baseChannel,Fin.sum_univ_succ] <;> ring

/-- Product channel: errors independent at each position. -/
noncomputable def readChannel (ε : ℝ) {L : ℕ} (x y : DNARead L) : ℝ :=
  ∏ i : Fin L, baseChannel ε (x i) (y i)

/-- Apply the sequencing channel to a finite signed read mass vector. -/
noncomputable def transform (ε : ℝ) {L : ℕ} (p : DNARead L → ℝ) (y : DNARead L) : ℝ :=
  ∑ x : DNARead L, p x * readChannel ε x y

theorem sum_product {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (f : ι → A → ℝ) :
    (∑ x : ι → A, ∏ i, f i (x i)) = ∏ i, ∑ a : A, f i a := by
  classical
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset A)) f
  rw [Fintype.piFinset_univ] at h
  exact h.symm

theorem readChannel_sum (ε : ℝ) {L : ℕ} (x : DNARead L) :
    ∑ y : DNARead L, readChannel ε x y = 1 := by
  unfold readChannel
  calc
    _ = ∏ i : Fin L, ∑ y : DNA, baseChannel ε (x i) y :=
      sum_product (fun i y => baseChannel ε (x i) y)
    _ = 1 := by simp [baseChannel_sum]

theorem transform_isPmf (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {L : ℕ} (p : DNARead L → ℝ) (hp : IsPmf p) : IsPmf (transform ε p) := by
  refine ⟨fun y => Finset.sum_nonneg (fun x _ => mul_nonneg (hp.1 x)
    (Finset.prod_nonneg (fun i _ => baseChannel_nonneg ε h0 h1 _ _))),?_⟩
  unfold transform
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,readChannel_sum,mul_one]
  exact hp.2

/-- Composition of two symmetric channels multiplies their nonconstant
eigenvalue, equivalently ε ⋆ η = ε+η−4εη/3. This algebraic identity
holds even for signed inverse-channel coefficients. -/
theorem base_comp (ε η : ℝ) (x z : DNA) :
    ∑ y : DNA, baseChannel ε x y * baseChannel η y z =
      baseChannel (ε+η-4*ε*η/3) x z := by
  fin_cases x <;> fin_cases z <;>
    simp [baseChannel,Fin.sum_univ_succ] <;> ring

theorem channel_comp (ε η : ℝ) {L : ℕ} (x z : DNARead L) :
    ∑ y : DNARead L, readChannel ε x y * readChannel η y z =
      readChannel (ε+η-4*ε*η/3) x z := by
  unfold readChannel
  simp_rw [← Finset.prod_mul_distrib]
  calc
    _ = ∏ i : Fin L, ∑ y : DNA, baseChannel ε (x i) y * baseChannel η y (z i) :=
      sum_product (fun i y => baseChannel ε (x i) y * baseChannel η y (z i))
    _ = _ := by simp_rw [base_comp]

theorem transform_comp (ε η : ℝ) {L : ℕ} (p : DNARead L → ℝ) :
    transform η (transform ε p) = transform (ε+η-4*ε*η/3) p := by
  funext z
  unfold transform
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,channel_comp]
  congr 1
  ring

theorem channel_zero {L : ℕ} (x y : DNARead L) :
    readChannel 0 x y = if x = y then 1 else 0 := by
  classical
  by_cases h : x = y
  · subst y
    simp [readChannel,baseChannel]
  · rw [ite_eq_right h]
    have he : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨i,hi⟩ := he
    unfold readChannel
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [baseChannel,hi]

theorem transform_zero {L : ℕ} (p : DNARead L → ℝ) : transform 0 p = p := by
  classical
  funext y
  unfold transform
  simp_rw [channel_zero,mul_ite,mul_one,mul_zero]
  simp

theorem transform_injective (ε : ℝ) (hne : ε ≠ 3/4) (L : ℕ) :
    Function.Injective (transform ε (L:=L)) := by
  intro p q h
  let η := -ε/(1-4*ε/3)
  have hden : 1-4*ε/3 ≠ 0 := by intro he; apply hne; linarith
  have hc : ε+η-4*ε*η/3 = 0 := by
    dsimp [η]
    have hd : 3-ε*4 ≠ 0 := by intro he; apply hden; linarith
    field_simp [hd]
    ring
  have hh := congrArg (transform η (L:=L)) h
  rw [transform_comp,transform_comp,hc,transform_zero,transform_zero] at hh
  exact hh

/-- Singular mismatch probability: every output read is uniform. -/
theorem transform_singular {L : ℕ} (p : DNARead L → ℝ) (hp : IsPmf p) :
    transform (3/4) p = fun _ => (1/4:ℝ)^L := by
  funext y
  have hc (x : DNARead L) : readChannel (3/4) x y = (1/4:ℝ)^L := by
    unfold readChannel
    have he (i : Fin L) : baseChannel (3/4) (x i) (y i) = 1/4 := by
      unfold baseChannel
      split <;> norm_num
    simp_rw [he]
    simp
  unfold transform
  simp_rw [hc]
  rw [← Finset.sum_mul,hp.2,one_mul]

/-- The actual noisy read law of a circular genome. -/
noncomputable def noisyLaw (ε : ℝ) (S : DNAGenome) (L : ℕ) : DNARead L → ℝ :=
  transform ε (readLaw S L)

theorem noisyLaw_isPmf (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (S : DNAGenome) (L : ℕ) :
    IsPmf (noisyLaw ε S L) :=
  transform_isPmf ε h0 h1 _ (circularReadPMF_isPmf S L)

theorem noisyLaw_eq_iff (ε : ℝ) (hne : ε ≠ 3/4) (S D : DNAGenome) (L : ℕ) :
    noisyLaw ε D L = noisyLaw ε S L ↔ readLaw D L = readLaw S L :=
  ⟨fun h => transform_injective ε hne L h,congrArg (transform ε (L:=L))⟩

/-- The unique generated noisy population; validity of ε is explicit in theorems. -/
inductive NoisyPopulation (ε : ℝ) (S : DNAGenome) (L : ℕ) : Type where
  | generated

noncomputable def NoisyPopulation.likelihood {ε : ℝ} {S : DNAGenome} {L : ℕ}
    (_R : NoisyPopulation ε S L) (D : DNAGenome) : WithBot ℝ :=
  PopLogLik (noisyLaw ε S L) (noisyLaw ε D L)

theorem population_maximal (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (S : DNAGenome) (L : ℕ) (R : NoisyPopulation ε S L) (D : DNAGenome) :
    R.likelihood D ≤ R.likelihood S :=
  popLogLik_le_self' (noisyLaw_isPmf ε h0 h1 S L) (noisyLaw_isPmf ε h0 h1 D L)

theorem population_unique_iff (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hne : ε ≠ 3/4) (S : DNAGenome) (L : ℕ) (R : NoisyPopulation ε S L) :
    GenomeSpectrumFibre.spectrumFibreCard S L = 1 ↔
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D < R.likelihood S ∨ IsRotation D S := by
  rw [KnownLengthIdentifiability.fibre_one_iff_law]
  constructor
  · intro h D hlen
    rcases lt_or_eq_of_le (population_maximal ε h0 h1 S L R D) with hl | he
    · exact Or.inl hl
    · exact Or.inr (h D hlen ((noisyLaw_eq_iff ε hne S D L).mp
        ((popTie_iff (noisyLaw_isPmf ε h0 h1 S L) (noisyLaw_isPmf ε h0 h1 D L)).mp he)))
  · intro h D hlen hlaw
    rcases h D hlen with hl | hr
    · exact False.elim ((ne_of_lt hl)
        ((popTie_iff (noisyLaw_isPmf ε h0 h1 S L) (noisyLaw_isPmf ε h0 h1 D L)).mpr
          ((noisyLaw_eq_iff ε hne S D L).mpr hlaw)))
    · exact hr

theorem population_singular_tie (S D : DNAGenome) (L : ℕ) (R : NoisyPopulation (3/4) S L) :
    R.likelihood D = R.likelihood S := by
  unfold NoisyPopulation.likelihood noisyLaw
  rw [transform_singular (readLaw D L) (circularReadPMF_isPmf D L),
    transform_singular (readLaw S L) (circularReadPMF_isPmf S L)]

theorem population_zero (S D : DNAGenome) (L : ℕ) (R : NoisyPopulation 0 S L) :
    R.likelihood D = populationLikelihood S D L := by
  simp [NoisyPopulation.likelihood,noisyLaw,transform_zero,populationLikelihood]

#print axioms population_maximal
#print axioms population_unique_iff
#print axioms population_singular_tie

/-- Every nonempty truth has a same-length nonrotation. -/
theorem exists_nonrotation (S : DNAGenome) :
    ∃ D : DNAGenome, D.len = S.len ∧ ¬ IsRotation D S := by
  let A : DNAGenome := ⟨S.len,S.len_pos,fun _ => 0⟩
  let C : DNAGenome := ⟨S.len,S.len_pos,fun _ => 1⟩
  by_cases h : IsRotation A S
  · refine ⟨C,rfl,?_⟩
    rintro ⟨_,k,hk⟩
    obtain ⟨_,j,hj⟩ := h
    have ha : (0:DNA) = S.sym ⟨0,S.len_pos⟩ := hj _
    have hc : (1:DNA) = S.sym ⟨0,S.len_pos⟩ := hk _
    exact (by decide : (0:DNA) ≠ 1) (ha.trans hc.symm)
  · exact ⟨A,rfl,h⟩

/-- Exact uniqueness criterion across the entire valid error-rate range,
including the singular channel. -/
theorem population_unique_all_iff (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (S : DNAGenome) (L : ℕ) (R : NoisyPopulation ε S L) :
    (ε ≠ 3/4 ∧ GenomeSpectrumFibre.spectrumFibreCard S L = 1) ↔
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D < R.likelihood S ∨ IsRotation D S := by
  by_cases he : ε = 3/4
  · subst ε
    constructor
    · intro h
      exact (h.1 rfl).elim
    · intro h
      obtain ⟨D,hlen,hrot⟩ := exists_nonrotation S
      rcases h D hlen with hl | hr
      · exact (ne_of_lt hl (population_singular_tie S D L R)).elim
      · exact (hrot hr).elim
  · constructor
    · intro h
      exact (population_unique_iff ε h0 h1 he S L R).mp h.2
    · intro h
      exact ⟨he,(population_unique_iff ε h0 h1 he S L R).mpr h⟩

/-- Exact finite multiset likelihood. The multinomial factor is shared by
all candidates, so ranking is equivalent to the ordered product. -/
noncomputable def noisyMultinomialLikelihood (ε : ℝ) (D : DNAGenome)
    (L n : ℕ) (r : Fin n → DNARead L) : ℝ :=
  (ExactReadLikelihood.multinomialFactor L n r : ℝ) *
    tupleLikelihood (noisyLaw ε D L) n r

theorem noisy_exact_le_iff_tuple_le (ε : ℝ) (S D : DNAGenome)
    (L n : ℕ) (r : Fin n → DNARead L) :
    noisyMultinomialLikelihood ε S L n r ≤ noisyMultinomialLikelihood ε D L n r ↔
      tupleLikelihood (noisyLaw ε S L) n r ≤ tupleLikelihood (noisyLaw ε D L) n r := by
  unfold noisyMultinomialLikelihood
  apply mul_le_mul_iff_right₀
  exact_mod_cast ResearchStatistics.multinomial_factor_positive L n r

/-- Noisy observations are strings, not known genomic placements.
They are sampled from the iid noisy law; zero-mass tuples have zero
probability. -/
structure NoisyReadSample (ε : ℝ) (S : DNAGenome) (L : ℕ) where
  size : ℕ
  reads : Fin size → DNARead L
  size_pos : 0 < size

noncomputable def NoisyReadSample.likelihood {ε : ℝ} {S : DNAGenome} {L : ℕ}
    (r : NoisyReadSample ε S L) (D : DNAGenome) : ℝ :=
  noisyMultinomialLikelihood ε D L r.size r.reads

noncomputable def NoisyPopulation.probability {ε : ℝ} {S : DNAGenome} {L : ℕ}
    (_R : NoisyPopulation ε S L) (n : ℕ) (E : (Fin n → DNARead L) → Prop) : ℝ :=
  eventProb (noisyLaw ε S L) n E

/-- Probability of the event that at least one same-length nonrotation
ties or beats the true genome. Includes ties and the zero-read case. -/
noncomputable def NoisyPopulation.failureProbability {ε : ℝ} {S : DNAGenome} {L : ℕ}
    (R : NoisyPopulation ε S L) (n : ℕ) : ℝ :=
  R.probability n (fun r => ∃ D : DNAGenome, D.len = S.len ∧
    ¬ IsRotation D S ∧
    noisyMultinomialLikelihood ε S L n r ≤ noisyMultinomialLikelihood ε D L n r)

#print axioms population_unique_all_iff


/-- The noisy law is exactly the marginal over the hidden uniform
genomic start, rather than an independently postulated distribution. -/
theorem noisyLaw_eq_start_average (ε : ℝ) (S : DNAGenome) (L : ℕ)
    (y : DNARead L) :
    noisyLaw ε S L y =
      ∑ t : Fin S.len, (1/(S.len:ℝ))*readChannel ε (S.window L t) y := by
  unfold noisyLaw transform readLaw circularReadPMF
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp_rw [ite_mul,zero_mul]
  simp

/-- At interior mismatch rates, all observed reads have positive mass. -/
theorem noisyLaw_pos (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1)
    (S : DNAGenome) (L : ℕ) (y : DNARead L) :
    0 < noisyLaw ε S L y := by
  rw [noisyLaw_eq_start_average]
  let t₀ : Fin S.len := ⟨0,S.len_pos⟩
  have hp (t : Fin S.len) : 0 < (1/(S.len:ℝ))*readChannel ε (S.window L t) y := by
    apply mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr S.len_pos))
    unfold readChannel
    apply Finset.prod_pos
    intro i _
    unfold baseChannel
    split <;> linarith
  exact (hp t₀).trans_le (Finset.single_le_sum
    (fun t _ => (hp t).le) (Finset.mem_univ t₀))

/-- At zero noise the entire exact multiset likelihood is unchanged. -/
theorem noisyMultinomialLikelihood_zero (D : DNAGenome) (L n : ℕ)
    (r : Fin n → DNARead L) :
    noisyMultinomialLikelihood 0 D L n r =
      (ExactReadLikelihood.exactMultinomialLikelihood D L n r : ℝ) := by
  unfold noisyMultinomialLikelihood ExactReadLikelihood.exactMultinomialLikelihood
  rw [Rat.cast_mul]
  change (ExactReadLikelihood.multinomialFactor L n r : ℝ) *
      tupleLikelihood (transform 0 (readLaw D L)) n r = _
  rw [transform_zero,ResearchStatistics.iid_cast_eq_tuple]

/-- The noisy and clean iid laws coincide on every event at ε=0. -/
theorem probability_zero (S : DNAGenome) (L n : ℕ)
    (R : NoisyPopulation 0 S L) (E : (Fin n → DNARead L) → Prop) :
    R.probability n E = ResearchStatistics.probability S L n E := by
  unfold NoisyPopulation.probability ResearchStatistics.probability noisyLaw
  rw [transform_zero]

theorem failureProbability_le_one (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (S : DNAGenome) (L : ℕ) (R : NoisyPopulation ε S L) (n : ℕ) :
    R.failureProbability n ≤ 1 := by
  unfold NoisyPopulation.failureProbability NoisyPopulation.probability eventProb
  calc
    _ ≤ ∑ r : Fin n → DNARead L, tupleLikelihood (noisyLaw ε S L) n r := by
      apply Finset.sum_le_sum
      intro r _
      split
      · exact le_rfl
      · exact tupleLikelihood_nonneg _ _ _ (noisyLaw_isPmf ε h0 h1 S L).1
    _ = 1 := by rw [sum_tupleLikelihood,(noisyLaw_isPmf ε h0 h1 S L).2,one_pow]

#print axioms noisyLaw_eq_start_average
#print axioms noisyMultinomialLikelihood_zero
#print axioms probability_zero

end AssemblyP1.NoisyReadModel

