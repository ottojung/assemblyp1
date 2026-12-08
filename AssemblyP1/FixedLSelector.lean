import AssemblyP1.FixedLUnifiedCandidate
import AssemblyP1.UnknownLengthFiniteSample

/-! A mathematical length-indexed selector. It chooses one spelling per
rounded spectrum and maximizes the exact log score. The existence proof
uses classical choice; the reference implementation realizes it using
the factorial-free validator and Euler spelling. -/
namespace AssemblyP1.FixedLSelector

open Finset FiniteReadRecovery EmpiricalDivergence UnknownLengthFiniteSample
open FixedLUnifiedCandidate InverseHistogramRecovery
open SourceFaithfulIs ResearchQuestions ResearchPopulation GenomeSpectrumFibre
open ExactReadLikelihood NoisyReadModel NoisyRecovery FiniteReadRecoveryGenome
open scoped Classical BigOperators

noncomputable def representative (P : DNAGenome → Prop) (h : ℕ)
    (fallback : DNAGenome) : DNAGenome :=
  if he : ∃ D, P D ∧ D.len=h then Classical.choose he else fallback

theorem representative_spec (P : DNAGenome → Prop) (h : ℕ)
    (fallback : DNAGenome) (he : ∃ D, P D ∧ D.len=h) :
    P (representative P h fallback) ∧ (representative P h fallback).len=h := by
  simp only [representative, dite_eq_left he]
  exact Classical.choose_spec he

noncomputable def candidateIndices (P : DNAGenome → Prop) (H : ℕ) : Finset ℕ :=
  (Finset.range (H+1)).filter fun h => ∃ D, P D ∧ D.len=h

noncomputable def select (P : DNAGenome → Prop) (H : ℕ)
    (score : DNAGenome → ℝ) (fallback : DNAGenome) : DNAGenome :=
  if he : (candidateIndices P H).Nonempty then
    representative P (Classical.choose (Finset.exists_max_image
      (candidateIndices P H) (fun h => score (representative P h fallback)) he)) fallback
  else fallback

theorem select_spec (P : DNAGenome → Prop) (H : ℕ)
    (score : DNAGenome → ℝ) (fallback S : DNAGenome)
    (hS : P S) (hH : S.len≤H)
    (hscore : ∀ D E, P D → P E → D.len=E.len → score D=score E) :
    P (select P H score fallback) ∧
      (select P H score fallback).len≤H ∧
      score S≤ score (select P H score fallback) := by
  have hm : S.len∈candidateIndices P H :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),⟨S,hS,rfl⟩⟩
  have he : (candidateIndices P H).Nonempty := ⟨_,hm⟩
  let hex := Finset.exists_max_image (candidateIndices P H)
    (fun h => score (representative P h fallback)) he
  let j := Classical.choose hex
  have hj : j∈candidateIndices P H := (Classical.choose_spec hex).1
  have hjs := representative_spec P j fallback (Finset.mem_filter.mp hj).2
  have hss := representative_spec P S.len fallback ⟨S,hS,rfl⟩
  have hmax := (Classical.choose_spec hex).2 S.len hm
  have hle : score S≤ score (representative P j fallback) := by
    rw [hscore S _ hS hss.1 hss.2.symm]
    exact hmax
  simp only [select,dite_eq_left he]
  change P (representative P j fallback) ∧
    (representative P j fallback).len≤H ∧ _
  refine ⟨hjs.1,?_,hle⟩
  rw [hjs.2]
  have h := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  omega

noncomputable def maskedRounded (L : ℕ) (E : Finset (DNARead L))
    (h : ℕ) (phat : DNARead L → ℝ) (w : DNARead L) : ℤ :=
  if w∈E then roundedSpectrum (h:ℝ) phat w else 0

/-- The common validity conditions of the noisy interval generator. -/
def intervalCandidate (L : ℕ) (u : ℝ) (phat : DNARead L → ℝ)
    (D : DNAGenome) : Prop :=
  L≤D.len ∧ D.IsPrimitive ∧ spectrumFibreCard D L=1 ∧
  (∃ he : (thresholdSupport (2*u) phat).Nonempty,
    LengthInterval (minMass (thresholdSupport (2*u) phat) he phat) (D.len:ℝ)) ∧
  ∀ w, (readCount D L w:ℤ)=maskedRounded L (thresholdSupport (2*u) phat) D.len phat w

theorem interval_truth_and_cap (S : DNAGenome) (L : ℕ) (hL : 2≤L)
    (hLS : L≤S.len) (hp : S.IsPrimitive) (hf : spectrumFibreCard S L=1)
    (u : ℝ) (hu : 0≤u) (hsmall : u≤1/(10*(S.len:ℝ)))
    (phat : DNARead L → ℝ)
    (hclose : ∀ w, |phat w-readLaw S L w|≤u) :
    intervalCandidate L u phat S ∧
      ∀ D, intervalCandidate L u phat D → D.len<2*S.len := by
  obtain ⟨hs,hi,hcap,hr⟩ := deterministic_candidate_certificate S L hL hp hf hu hsmall phat hclose
  have he : (thresholdSupport (2*u) phat).Nonempty := hs.symm ▸ support_nonempty S L
  have hm := minMass_congr hs he (support_nonempty S L) phat
  constructor
  · refine ⟨hLS,hp,hf,⟨he,hm.symm ▸ hi⟩,?_⟩
    intro w
    unfold maskedRounded
    by_cases hw : w∈thresholdSupport (2*u) phat
    · simp only [ite_eq_left hw]
      exact (congrFun hr w).symm
    · simp only [ite_eq_right hw]
      have hn : ¬0<readLaw S L w := by
        intro h
        exact hw (hs.symm ▸ mem_support.mpr h)
      have hz : readLaw S L w=0 := le_antisymm (le_of_not_gt hn)
        ((circularReadPMF_isPmf S L).1 w)
      change circularReadPMF S L w = 0 at hz
      rw [circularReadPMF_eq_count] at hz
      have hreal : (readCount S L w:ℝ)=0 :=
        (div_eq_zero_iff.mp hz).resolve_right (by exact_mod_cast S.len_pos.ne')
      exact_mod_cast hreal
  · intro D hD
    obtain ⟨_,_,_,⟨he',hi'⟩,_⟩ := hD
    rw [minMass_congr hs he' (support_nonempty S L) phat] at hi'
    exact_mod_cast hcap (D.len:ℝ) hi'

/-- All candidates of the same proposed length have the same clean law. -/
theorem interval_same_length_law (L : ℕ) (u : ℝ) (phat : DNARead L → ℝ)
    (D E : DNAGenome) (hD : intervalCandidate L u phat D)
    (hE : intervalCandidate L u phat E) (h : D.len=E.len) :
    readLaw D L=readLaw E L := by
  apply (KnownLengthIdentifiability.law_eq_iff_count_eq E D L h).mpr
  funext w
  have hd := hD.2.2.2.2 w
  have he := hE.2.2.2.2 w
  rw [h] at hd
  exact_mod_cast hd.trans he.symm

#print axioms select_spec
#print axioms interval_truth_and_cap
#print axioms interval_same_length_law


/-- Reject candidates assigning zero mass to an observed read. -/
def noisyCandidate (ε : ℝ) (L n : ℕ) (u : ℝ)
    (r : Fin n → DNARead L) (D : DNAGenome) : Prop :=
  intervalCandidate L u (inverseEstimate ε L n r) D ∧
  ∀ w, 0 < freq w n r → 0 < noisyLaw ε D L w

noncomputable def noisyScore (ε : ℝ) (L n : ℕ)
    (r : Fin n → DNARead L) (D : DNAGenome) : ℝ :=
  ∑ i, Real.log (noisyLaw ε D L (r i))

/-- Neither G nor the analysis ceiling B is an input. The cap H is a
finite enumeration bound to be chosen from the sample size alone. -/
noncomputable def intervalML (ε : ℝ) (L n H : ℕ) (u : ℝ)
    (fallback : DNAGenome) (r : Fin n → DNARead L) : DNAGenome :=
  select (noisyCandidate ε L n u r) H (noisyScore ε L n r) fallback

theorem intervalML_good (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    (S : DNAGenome) (L n H : ℕ) (hL : 2≤L) (hLS : L≤S.len)
    (hp : S.IsPrimitive) (hf : spectrumFibreCard S L=1)
    (hH : S.len≤H) (u : ℝ) (hu : 0<u)
    (hsmall : u≤1/(10*(S.len:ℝ))) (fallback : DNAGenome)
    (r : Fin n → DNARead L)
    (hg : inverseGood ε S L n u r)
    (hpos : tupleLikelihood (noisyLaw ε S L) n r ≠ 0) :
    let D := intervalML ε L n H u fallback r
    D.IsPrimitive ∧ spectrumFibreCard D L=1 ∧ D.len<2*S.len ∧
      (∀ w, 0 < freq w n r → 0 < noisyLaw ε D L w) ∧
      noisyScore ε L n r S≤ noisyScore ε L n r D := by
  obtain ⟨ht,hcap⟩ := interval_truth_and_cap S L hL hLS hp hf u hu.le hsmall
    (inverseEstimate ε L n r) (fun w => (hg w).le)
  have htruth : noisyCandidate ε L n u r S :=
    ⟨ht,freq_support _ (noisyLaw_isPmf ε h0 h1 S L) n r hpos⟩
  have hscore (D E : DNAGenome) (hD : noisyCandidate ε L n u r D)
      (hE : noisyCandidate ε L n u r E) (he : D.len=E.len) :
      noisyScore ε L n r D=noisyScore ε L n r E := by
    have hl := interval_same_length_law L u (inverseEstimate ε L n r) D E
      hD.1 hE.1 he
    unfold noisyScore noisyLaw
    rw [hl]
  obtain ⟨hd,_,hs⟩ := select_spec (noisyCandidate ε L n u r) H
    (noisyScore ε L n r) fallback S htruth hH hscore
  change (select _ _ _ _).IsPrimitive ∧ _
  exact ⟨hd.1.2.1,hd.1.2.2.1,hcap _ hd.1,hd.2,hs⟩

/-- End-to-end finite-sample inequality for the exact mathematical
interval selector (not a claim about executable Lean complexity). -/
theorem intervalML_bound (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    (hne : ε≠3/4) (S : DNAGenome) (L B n H : ℕ) (hL : 2≤L)
    (hLS : L≤S.len) (hn : 0<n) (hp : S.IsPrimitive)
    (hf : spectrumFibreCard S L=1) (hB : S.len≤B) (hH : S.len≤H)
    (u : ℝ) (hu : 0<u) (hsmall : u≤1/(10*(S.len:ℝ)))
    (fallback : DNAGenome) :
    eventProb (noisyLaw ε S L) n
      (fun r => ¬ IsRotation (intervalML ε L n H u fallback r) S) ≤
    2*(4:ℝ)^L*Real.exp (-2*(n:ℝ)*(signal ε^L)^2*u^2) +
      2*(4:ℝ)^L*Real.exp
        (-(n:ℝ)*((signal ε^L)^2/(2*((2*B:ℕ):ℝ)^4))/(2*(4:ℝ)^L)) := by
  have hs : signal ε≠0 := by unfold signal; intro h; apply hne; linarith
  have hBpos : 0<B := S.len_pos.trans_le hB
  have hgap : 0 < (signal ε^L)^2/(2*((2*B:ℕ):ℝ)^4) := by
    apply div_pos
    · exact sq_pos_of_ne_zero (pow_ne_zero L hs)
    · positivity
  have h := noisy_full_sample_bound ε h0 h1 hne S L (2*B) n hL hn hp hf
    (by omega) (intervalML ε L n H u fallback) u 0 hu
    (by simpa using hgap) (fun r hg _ hpos => by
      obtain ⟨hpD,hfD,hcap,hsupp,hscore⟩ :=
        intervalML_good ε h0 h1 S L n H hL hLS hp hf hH u hu hsmall fallback r hg hpos
      refine ⟨hpD,hfD,by omega,hsupp,?_⟩
      simpa [noisyScore] using hscore)
  simpa using h

#print axioms intervalML_good
#print axioms intervalML_bound


/-- Clean full-rounding candidate with observed support equality.
The enumeration cap is imposed by select, not by this predicate. -/
def cleanCandidate (L n : ℕ) (r : Fin n → DNARead L)
    (D : DNAGenome) : Prop :=
  L≤D.len ∧ D.IsPrimitive ∧ spectrumFibreCard D L=1 ∧
  (∀ w, (readCount D L w:ℤ)=roundedSpectrum (D.len:ℝ) (fun x => freq x n r) w) ∧
  ∀ w, 0 < freq w n r ↔ 0 < readLaw D L w

noncomputable def cleanScore (L n : ℕ)
    (r : Fin n → DNARead L) (D : DNAGenome) : ℝ :=
  ∑ i, Real.log (readLaw D L (r i))

noncomputable def cleanML (L n H : ℕ)
    (fallback : DNAGenome) (r : Fin n → DNARead L) : DNAGenome :=
  select (cleanCandidate L n r) H (cleanScore L n r) fallback

theorem cleanML_good (S : DNAGenome) (L n H : ℕ)
    (hLS : L≤S.len) (hp : S.IsPrimitive) (hf : spectrumFibreCard S L=1)
    (hH : S.len≤H) (u : ℝ) (hsmall : u≤1/(10*(S.len:ℝ)))
    (fallback : DNAGenome) (r : Fin n → DNARead L)
    (hg : ∀ w, |freq w n r-readLaw S L w|<u)
    (hpos : tupleLikelihood (readLaw S L) n r ≠ 0) :
    let D := cleanML L n H fallback r
    D.IsPrimitive ∧ spectrumFibreCard D L=1 ∧
      (∀ w, 0 < readLaw D L w → 0 < readLaw S L w) ∧
      (∀ w, 0 < freq w n r → 0 < readLaw D L w) ∧
      cleanScore L n r S ≤ cleanScore L n r D := by
  have hs : ∀ w, 0 < freq w n r ↔ 0 < readLaw S L w := by
    apply clean_support_exact S L S.len n le_rfl r hpos
    intro w
    apply (hg w).trans_le
    apply hsmall.trans
    have hG : (0:ℝ)<S.len := by exact_mod_cast S.len_pos
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith
  have hr := roundedSpectrum_eq_readCount S L hsmall (fun w => freq w n r)
    (fun w => (hg w).le)
  have ht : cleanCandidate L n r S :=
    ⟨hLS,hp,hf,fun w => (congrFun hr w).symm,hs⟩
  have hscore (D E : DNAGenome) (hd : cleanCandidate L n r D)
      (he : cleanCandidate L n r E) (hlen : D.len=E.len) :
      cleanScore L n r D=cleanScore L n r E := by
    have hl : readLaw D L=readLaw E L := by
      apply (KnownLengthIdentifiability.law_eq_iff_count_eq E D L hlen).mpr
      funext w
      have hd' := hd.2.2.2.1 w
      have he' := he.2.2.2.1 w
      rw [hlen] at hd'
      exact_mod_cast hd'.trans he'.symm
    unfold cleanScore
    rw [hl]
  obtain ⟨hd,_,hsc⟩ := select_spec (cleanCandidate L n r) H
    (cleanScore L n r) fallback S ht hH hscore
  change (select _ _ _ _).IsPrimitive ∧ _
  exact ⟨hd.2.1,hd.2.2.1,fun w hw => (hs w).mp ((hd.2.2.2.2 w).mpr hw),
    fun w => (hd.2.2.2.2 w).mp,hsc⟩

set_option maxHeartbeats 2000000 in
/-- Unconditional clean statistical bound for the full-rounding selector,
with the error radius u only an analysis parameter. -/
theorem cleanML_bound (S : DNAGenome) (L B n H : ℕ) (hL : 2≤L)
    (hLS : L≤S.len) (hn : 0<n) (hp : S.IsPrimitive)
    (hf : spectrumFibreCard S L=1) (hB : S.len≤B) (hH : S.len≤H)
    (u : ℝ) (hu : 0<u) (hsmall : u≤1/(10*(S.len:ℝ)))
    (fallback : DNAGenome) :
    eventProb (readLaw S L) n
      (fun r => ¬ IsRotation (cleanML L n H fallback r) S) ≤
    2*(4:ℝ)^L*Real.exp (-2*(n:ℝ)*u^2) +
      2*(4:ℝ)^L*Real.exp (-(n:ℝ)*(1/(64*(B:ℝ)^3))/(2*(4:ℝ)^L)) := by
  let good := fun r : Fin n → DNARead L =>
    ∀ w, |freq w n r-readLaw S L w|<u
  have hBpos : 0<B := S.len_pos.trans_le hB
  have hgap : 0<1/(64*(B:ℝ)^3) := by positivity
  have h := UnknownLengthSelection.clean_support_selection_bound S L B n hL hn hp hf hB
    (cleanML L n H fallback) good 0 (by simpa using hgap)
    (fun r hg _ hpos => by
      obtain ⟨hpa,hfa,hsup,hobs,hsc⟩ :=
        cleanML_good S L n H hLS hp hf hH u hsmall fallback r hg hpos
      exact ⟨hpa,hfa,hsup,hobs,by simpa [cleanScore] using hsc⟩)
  have hbad := clean_histogram_failure S L n (by omega) hn u hu
  have hm := DirectSpectrumRecovery.eventProb_mono (readLaw S L)
    (circularReadPMF_isPmf S L) n (fun r => ¬good r)
    (fun r => ∃ w, u≤|freq w n r-readLaw S L w|) (by
      intro r hr
      simpa only [good,not_forall,not_lt] using hr)
  have hbad' : @eventProb (DNARead L) _ (readLaw S L) n
      (fun r => ∃ w, u≤|freq w n r-readLaw S L w|)
      (fun r => Classical.propDecidable _) ≤
      2*(4:ℝ)^L*Real.exp (-2*(n:ℝ)*u^2) := by
    convert hbad using 1
    apply event_dec_eq
  have hb := hm.trans hbad'
  have he : @eventProb (DNARead L) _ (readLaw S L) n (fun r => ¬good r)
      (fun r => @instDecidableNot (good r) (Classical.propDecidable _)) ≤
      2*(4:ℝ)^L*Real.exp (-2*(n:ℝ)*u^2) := by
    convert hb using 1
    apply event_dec_eq
  have hh := h.trans (add_le_add_left he _)
  simpa only [Nat.cast_zero, zero_div, sub_zero] using hh

#print axioms cleanML_good
#print axioms cleanML_bound

end AssemblyP1.FixedLSelector
