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

end AssemblyP1.FixedLSelector
