import AssemblyP1.EmpiricalDivergence
import AssemblyP1.SingletonLengthSeparation

/-! Finite sample likelihood selection for the full primitive singleton-fibre
class. The estimator need not receive the evaluation ceiling: the bound uses
it only to certify the good event and measure statistical error. The candidate
generation, approximate scores and output spelling are separate obligations. -/
namespace AssemblyP1.UnknownLengthSelection

open Finset FiniteReadRecovery EmpiricalDivergence SingletonLengthSeparation
open SourceFaithfulIs ResearchQuestions ResearchPopulation GenomeSpectrumFibre
open NoisyReadModel NoisyRecovery FiniteReadRecoveryGenome
open scoped Classical BigOperators

/-- Clean selection bound when the generated list contains the truth and
the selected candidate satisfies the promise and score-slack guarantee
on a data-dependent good event. -/
theorem clean_selection_bound (S : DNAGenome) (L B n : ℕ)
    (hL : 2≤L) (hn : 0<n) (hp : S.IsPrimitive)
    (hf : spectrumFibreCard S L=1) (hB : S.len≤B)
    (A : (Fin n → DNARead L) → DNAGenome)
    (good : (Fin n → DNARead L) → Prop) (s : ℝ)
    (hs : s/(n:ℝ) < 1/(8*(B:ℝ)^3))
    (hg : ∀ r, good r → ¬IsRotation (A r) S →
      tupleLikelihood (readLaw S L) n r ≠ 0 →
      (A r).IsPrimitive ∧ spectrumFibreCard (A r) L=1 ∧ (A r).len≤B ∧
      (∀ w, 0 < freq w n r → 0 < readLaw (A r) L w) ∧
      (∑ i, Real.log (readLaw S L (r i))) ≤
        (∑ i, Real.log (readLaw (A r) L (r i)))+s) :
    eventProb (readLaw S L) n (fun r => ¬IsRotation (A r) S) ≤
      eventProb (readLaw S L) n (fun r => ¬good r) +
        2*(4:ℝ)^L*Real.exp
          (-(n:ℝ)*(1/(8*(B:ℝ)^3)-s/(n:ℝ))/(2*(4:ℝ)^L)) := by
  have h := selection_error_bound (readLaw S L) (circularReadPMF_isPmf S L)
    n hn (fun r => readLaw (A r) L) (fun r => ¬IsRotation (A r) S)
    good (1/(8*(B:ℝ)^3)) s hs (fun r hr hbad hpos => by
      obtain ⟨hpa,hfa,hba,hsupp,hsc⟩ := hg r hr hbad hpos
      exact ⟨circularReadPMF_isPmf (A r) L, hsupp,
        clean_ceiling_gap S (A r) L B hL hp hf hpa hfa hB hba hbad,hsc⟩)
  have hc : (Fintype.card (DNARead L):ℝ) = (4:ℝ)^L := by simp [DNARead,DNA]
  rw [hc] at h
  convert h using 1
  apply event_dec_eq

/-- Clean selection without any upper bound on candidate length. The
output support is contained in the truth support on the good event. -/
theorem clean_support_selection_bound (S : DNAGenome) (L B n : ℕ)
    (hL : 2≤L) (hn : 0<n) (hp : S.IsPrimitive)
    (hf : spectrumFibreCard S L=1) (hB : S.len≤B)
    (A : (Fin n → DNARead L) → DNAGenome)
    (good : (Fin n → DNARead L) → Prop) (s : ℝ)
    (hs : s/(n:ℝ) < 1/(64*(B:ℝ)^3))
    (hg : ∀ r, good r → ¬IsRotation (A r) S →
      tupleLikelihood (readLaw S L) n r ≠ 0 →
      (A r).IsPrimitive ∧ spectrumFibreCard (A r) L=1 ∧ (∀ w, 0 < readLaw (A r) L w → 0 < readLaw S L w) ∧
      (∀ w, 0 < freq w n r → 0 < readLaw (A r) L w) ∧
      (∑ i, Real.log (readLaw S L (r i))) ≤
        (∑ i, Real.log (readLaw (A r) L (r i)))+s) :
    eventProb (readLaw S L) n (fun r => ¬IsRotation (A r) S) ≤
      eventProb (readLaw S L) n (fun r => ¬good r) +
        2*(4:ℝ)^L*Real.exp
          (-(n:ℝ)*(1/(64*(B:ℝ)^3)-s/(n:ℝ))/(2*(4:ℝ)^L)) := by
  have h := selection_error_bound (readLaw S L) (circularReadPMF_isPmf S L)
    n hn (fun r => readLaw (A r) L) (fun r => ¬IsRotation (A r) S)
    good (1/(64*(B:ℝ)^3)) s hs (fun r hr hbad hpos => by
      obtain ⟨hpa,hfa,hba,hsupp,hsc⟩ := hg r hr hbad hpos
      exact ⟨circularReadPMF_isPmf (A r) L, hsupp,
        clean_same_support_gap S (A r) L B hL hp hf hpa hfa hB hbad hba,hsc⟩)
  have hc : (Fintype.card (DNARead L):ℝ) = (4:ℝ)^L := by simp [DNARead,DNA]
  rw [hc] at h
  convert h using 1
  apply event_dec_eq

/-- Noisy selection bound on the same promise class. Exclusion noise
epsilon=1 is included; the only excluded rate is the singular channel. -/
theorem noisy_selection_bound (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    (hne : ε≠3/4) (S : DNAGenome) (L B n : ℕ)
    (hL : 2≤L) (hn : 0<n) (hp : S.IsPrimitive)
    (hf : spectrumFibreCard S L=1) (hB : S.len≤B)
    (A : (Fin n → DNARead L) → DNAGenome)
    (good : (Fin n → DNARead L) → Prop) (s : ℝ)
    (hs : s/(n:ℝ) < (signal ε^L)^2/(2*(B:ℝ)^4))
    (hg : ∀ r, good r → ¬IsRotation (A r) S →
      tupleLikelihood (noisyLaw ε S L) n r ≠ 0 →
      (A r).IsPrimitive ∧ spectrumFibreCard (A r) L=1 ∧ (A r).len≤B ∧
      (∀ w, 0 < freq w n r → 0 < noisyLaw ε (A r) L w) ∧
      (∑ i, Real.log (noisyLaw ε S L (r i))) ≤
        (∑ i, Real.log (noisyLaw ε (A r) L (r i)))+s) :
    eventProb (noisyLaw ε S L) n (fun r => ¬IsRotation (A r) S) ≤
      eventProb (noisyLaw ε S L) n (fun r => ¬good r) +
        2*(4:ℝ)^L*Real.exp
          (-(n:ℝ)*((signal ε^L)^2/(2*(B:ℝ)^4)-s/(n:ℝ))/(2*(4:ℝ)^L)) := by
  have h := selection_error_bound (noisyLaw ε S L) (noisyLaw_isPmf ε h0 h1 S L)
    n hn (fun r => noisyLaw ε (A r) L) (fun r => ¬IsRotation (A r) S)
    good ((signal ε^L)^2/(2*(B:ℝ)^4)) s hs (fun r hr hbad hpos => by
      obtain ⟨hpa,hfa,hba,hsupp,hsc⟩ := hg r hr hbad hpos
      exact ⟨noisyLaw_isPmf ε h0 h1 (A r) L, hsupp,
        noisy_ceiling_gap ε h0 h1 hne S (A r) L B hL hp hf hpa hfa hB hba hbad,hsc⟩)
  have hc : (Fintype.card (DNARead L):ℝ) = (4:ℝ)^L := by simp [DNARead,DNA]
  rw [hc] at h
  convert h using 1
  apply event_dec_eq

#print axioms clean_selection_bound
#print axioms clean_support_selection_bound
#print axioms noisy_selection_bound

end AssemblyP1.UnknownLengthSelection
