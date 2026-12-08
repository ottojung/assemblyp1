import AssemblyP1.ExactMLFamilySharp
import Mathlib.Analysis.Asymptotics.Theta

/-! Readable asymptotic vocabulary for the public statements. The notation
binds an actual natural-number sample size and expands to Mathlib's relations. -/
namespace AssemblyP1

syntax "asymptotically" "of" ident " function " term "in" "O" term : term
syntax "asymptotically" "of" ident " function " term "in" "Θ" term : term
macro_rules
  | `(asymptotically of $n function $f in O $g) =>
    `(Asymptotics.IsBigO Filter.atTop (fun $n : ℕ => $f) (fun $n : ℕ => $g))
  | `(asymptotically of $n function $f in Θ $g) =>
    `(Asymptotics.IsTheta Filter.atTop (fun $n : ℕ => $f) (fun $n : ℕ => $g))

open ResearchQuestions NoisyReadModel NoisyRecovery PublicReadModel
open OneSidedMomentBound FiniteReadRecovery ExactMLFamilySharp
open Filter Asymptotics
open scoped Classical Topology BigOperators

namespace NoisyReadModel.NoisyPopulation

theorem alternatives_nonempty (ε : ℝ) (S : DNAGenome) (L : ℕ) :
    (alternatives ε S L).Nonempty := by
  obtain ⟨D,hlen,hrot⟩ := exists_nonrotation S
  exact ⟨noisyLaw ε D L, Finset.mem_image.mpr
    ⟨D,(KnownLengthIdentifiability.mem_alternatives S D).mpr ⟨hlen,hrot⟩,rfl⟩⟩

/-- The largest optimized one-sided likelihood-ratio moment over all
wrong same-length read laws. This is the exact exponential failure base. -/
noncomputable def failureBase {ε : ℝ} {S : DNAGenome} {L : ℕ}
    (_R : NoisyPopulation ε S L) : ℝ :=
  (alternatives ε S L).sup' (alternatives_nonempty ε S L)
    (optimalMoment (noisyLaw ε S L))

/-- A base-attaining competitor in a boundary (rather than interior) regime. -/
def HasDominantBoundary {ε : ℝ} {S : DNAGenome} {L : ℕ}
    (R : NoisyPopulation ε S L) : Prop :=
  ∃ q ∈ alternatives ε S L,
    optimalMoment (noisyLaw ε S L) q = R.failureBase ∧
      ¬ Interior (noisyLaw ε S L) q

theorem failureBase_eq {ε : ℝ} {S : DNAGenome} {L : ℕ}
    (R : NoisyPopulation ε S L) (q : DNARead L → ℝ) (hq : q ∈ alternatives ε S L)
    (hm : ∀ d ∈ alternatives ε S L,
      optimalMoment (noisyLaw ε S L) d ≤ optimalMoment (noisyLaw ε S L) q) :
    R.failureBase = optimalMoment (noisyLaw ε S L) q :=
  le_antisymm (Finset.sup'_le _ _ hm) (Finset.le_sup' _ hq)

theorem failureBase_nonneg {ε : ℝ} {S : DNAGenome} {L : ℕ}
    (R : NoisyPopulation ε S L) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    0 ≤ R.failureBase := by
  obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_sup' (alternatives_nonempty ε S L)
    (optimalMoment (noisyLaw ε S L))
  change R.failureBase = _ at he
  rw [he]
  obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hq
  exact optimalMoment_nonneg _ _ (noisyLaw_isPmf ε h0 h1 S L)
    (noisyLaw_isPmf ε h0 h1 D L)

theorem failureBase_lt_one {ε : ℝ} {S : DNAGenome} {L : ℕ}
    (R : NoisyPopulation ε S L) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hne : ε ≠ 3/4) (hf : GenomeSpectrumFibre.spectrumFibreCard S L = 1) :
    R.failureBase < 1 := by
  obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_sup' (alternatives_nonempty ε S L)
    (optimalMoment (noisyLaw ε S L))
  change R.failureBase = _ at he
  rw [he]
  obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hlen,hrot⟩ := (KnownLengthIdentifiability.mem_alternatives S D).mp hD
  have hp := noisyLaw_isPmf ε h0 h1 S L
  have hq := noisyLaw_isPmf ε h0 h1 D L
  have hne' : noisyLaw ε S L ≠ noisyLaw ε D L := by
    intro h
    exact hrot ((KnownLengthIdentifiability.fibre_one_iff_law S L).mp hf D hlen
      ((noisyLaw_eq_iff ε hne S D L).mp h.symm))
  exact (optimalMoment_le_hellinger _ _ hp hq).trans_lt
    ((hellinger_lt_one_iff_ne _ _ hp hq).mpr hne')

theorem failureProbability_nonneg {ε : ℝ} {S : DNAGenome} {L : ℕ}
    (R : NoisyPopulation ε S L) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (n : ℕ) :
    0 ≤ R.failureProbability n := by
  rw [NoisyRecovery.failure_eq]
  unfold eventProb
  exact Finset.sum_nonneg (fun r _ => by
    split_ifs
    · exact tupleLikelihood_nonneg _ _ _ (noisyLaw_isPmf ε h0 h1 S L).1
    · exact le_rfl)

end NoisyReadModel.NoisyPopulation

namespace PublicReadModel.Population

/-- Strict error at known length in the clean read model. -/
noncomputable def failureProbability {S : DNAGenome} {L : ℕ}
    (_R : Population S L) (n : ℕ) : ℝ :=
  ResearchStatistics.probability S L n (ResearchStatistics.KnownLengthError S L n)

/-- The exact exponential error base at zero substitution noise. -/
noncomputable def failureBase {S : DNAGenome} {L : ℕ}
    (_R : Population S L) : ℝ :=
  (NoisyPopulation.generated : NoisyPopulation 0 S L).failureBase

/-- Whether a boundary competitor attains the clean exponential base. -/
def HasDominantBoundary {S : DNAGenome} {L : ℕ}
    (_R : Population S L) : Prop :=
  (NoisyPopulation.generated : NoisyPopulation 0 S L).HasDominantBoundary

end PublicReadModel.Population

namespace AsymptoticReadModel
open NoisyReadModel.NoisyPopulation

/-- A convenient bridge to Mathlib's two-sided norm estimates for
nonnegative probability sequences. -/
theorem theta_of_bounds (f g : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (c C : ℝ) (hc : 0 < c)
    (h : ∀ᶠ n in atTop, c*g n ≤ f n ∧ f n ≤ C*g n) :
    asymptotically of n function f n in Θ (g n) := by
  constructor
  · apply isBigO_iff.mpr
    exact ⟨C,h.mono (fun n hn => by
      simpa [Real.norm_eq_abs,abs_of_nonneg (hf n),abs_of_nonneg (hg n)] using hn.2)⟩
  · apply isBigO_iff.mpr
    refine ⟨1/c,h.mono (fun n hn => ?_)⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg (hf n),abs_of_nonneg (hg n)]
    exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hn.1) |>.trans_eq (by ring)

/-- Asymptotically, the harmless n+1 convention can be removed. -/
theorem sqrt_shift (b : ℝ) (hb : 0 ≤ b) :
    asymptotically of n function b^n / Real.sqrt ((n:ℝ)+1) in Θ (b^n / Real.sqrt n) := by
  apply theta_of_bounds _ _ (fun n => by positivity) (fun n => by positivity) (1/2) 1 (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have ht : 0 < Real.sqrt ((n:ℝ)+1) := by positivity
  have hle : Real.sqrt (n:ℝ) ≤ Real.sqrt ((n:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
  have hle' : Real.sqrt ((n:ℝ)+1) ≤ 2*Real.sqrt n := by
    have h1 := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
    have h2 := Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
    nlinarith [sq_nonneg (Real.sqrt ((n:ℝ)+1)-2*Real.sqrt n)]
  constructor
  · rw [show (1/2:ℝ)*(b^n/Real.sqrt n) = b^n/(2*Real.sqrt n) by ring]
    exact div_le_div_of_nonneg_left (pow_nonneg hb _) ht hle'
  · simpa using div_le_div_of_nonneg_left (pow_nonneg hb n) hs hle

theorem noisy_theta (ε : ℝ) (S : DNAGenome) (L : ℕ)
    (R : NoisyPopulation ε S L) (h0 : 0 < ε) (h1 : ε < 1)
    (hne : ε ≠ 3/4) (hf : GenomeSpectrumFibre.spectrumFibreCard S L = 1) :
    asymptotically of n function R.failureProbability n
      in Θ (R.failureBase^n / Real.sqrt n) := by
  obtain ⟨q,hq,hm,c,C,hc,hC,h⟩ :=
    ExactMLSharpLower.noisy_failure_sharp_order ε h0 h1 hne S L R hf
  have he := R.failureBase_eq q hq hm
  rw [← he] at h
  have hb := R.failureBase_nonneg h0.le h1.le
  have ht := theta_of_bounds (fun n => R.failureProbability n)
    (fun n => R.failureBase^n/Real.sqrt ((n:ℝ)+1))
    (fun n => R.failureProbability_nonneg h0.le h1.le n)
    (fun n => by positivity) c C hc (by simpa only [mul_div_assoc] using h)
  exact ht.trans (sqrt_shift _ hb)

/-- The exact root limit, with the maximum over competitors named. -/
theorem noisy_root (ε : ℝ) (S : DNAGenome) (L : ℕ)
    (R : NoisyPopulation ε S L) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Tendsto (fun n : ℕ => (R.failureProbability n)^(1/(n:ℝ))) atTop (nhds R.failureBase) := by
  obtain ⟨q,hq,hm,h⟩ := NoisyRecovery.exact_failure_base ε h0 h1 S L R
  rw [R.failureBase_eq q hq hm]
  exact h

/-- Sharp error regimes at arbitrary substitution rate (including endpoints). -/
theorem noisy_classification (ε : ℝ) (S : DNAGenome) (L : ℕ)
    (R : NoisyPopulation ε S L) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (R.failureBase = 0 → ∀ n : ℕ, 0 < n → R.failureProbability n = 0) ∧
    (R.HasDominantBoundary →
      asymptotically of n function R.failureProbability n in Θ (R.failureBase^n)) ∧
    (0 < R.failureBase → ¬ R.HasDominantBoundary →
      asymptotically of n function R.failureProbability n in Θ (R.failureBase^n / Real.sqrt n)) := by
  obtain ⟨q,hq,hm,hzero,hboundary,hinterior⟩ :=
    ExactMLFamilySharp.noisy_failure_classification ε h0 h1 S L R
  have he := R.failureBase_eq q hq hm
  have hb := R.failureBase_nonneg h0 h1
  constructor
  · rw [he]
    exact hzero
  constructor
  · intro hd
    obtain ⟨c,C,hc,hC,h⟩ := hboundary (by simpa [HasDominantBoundary,he] using hd)
    rw [← he] at h
    exact theta_of_bounds _ _ (R.failureProbability_nonneg h0 h1)
      (fun n => pow_nonneg hb n) c C hc h
  · intro hb' hd
    have hi : ∀ d ∈ alternatives ε S L,
        optimalMoment (noisyLaw ε S L) d = optimalMoment (noisyLaw ε S L) q →
          Interior (noisyLaw ε S L) d := by
      intro d hmem hd'
      by_contra hh
      exact hd ⟨d,hmem,hd'.trans he.symm,hh⟩
    obtain ⟨c,C,hc,hC,h⟩ := hinterior ⟨he ▸ hb',hi⟩
    rw [← he] at h
    have ht := theta_of_bounds (fun n => R.failureProbability n)
      (fun n => R.failureBase^n/Real.sqrt ((n:ℝ)+1)) (R.failureProbability_nonneg h0 h1)
      (fun n => by positivity) c C hc (by simpa only [mul_div_assoc] using h)
    exact ht.trans (sqrt_shift _ hb)

theorem clean_classification (S : DNAGenome) (L : ℕ) (R : Population S L) :
    (R.failureBase = 0 → ∀ n : ℕ, 0 < n → R.failureProbability n = 0) ∧
    (R.HasDominantBoundary →
      asymptotically of n function R.failureProbability n in Θ (R.failureBase^n)) ∧
    (0 < R.failureBase → ¬ R.HasDominantBoundary →
      asymptotically of n function R.failureProbability n in Θ (R.failureBase^n / Real.sqrt n)) := by
  have h := noisy_classification 0 S L NoisyPopulation.generated le_rfl (by norm_num)
  simpa only [ExactMLFamilySharp.clean_failure_eq, Population.failureProbability,
    Population.failureBase, Population.HasDominantBoundary] using h

/-- The exact clean root limit uses the original strict failure probability. -/
theorem clean_root (S : DNAGenome) (L : ℕ) (R : Population S L) :
    Tendsto (fun n : ℕ => (R.failureProbability n)^(1/(n:ℝ))) atTop (nhds R.failureBase) := by
  simpa only [ExactMLFamilySharp.clean_failure_eq, Population.failureProbability,
    Population.failureBase] using noisy_root 0 S L NoisyPopulation.generated le_rfl (by norm_num)

/-- Both forms are genuine Mathlib asymptotic relations on natural sample sizes. -/
example (f g : ℕ → ℝ)
    (h : asymptotically of n function f n in Θ (g n)) :
    asymptotically of n function f n in O (g n) := h.1

theorem clean_base_lt_one (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hf : GenomeSpectrumFibre.spectrumFibreCard S L = 1) :
    R.failureBase < 1 :=
  (NoisyPopulation.generated : NoisyPopulation 0 S L).failureBase_lt_one
    le_rfl (by norm_num) (by norm_num) hf

#print axioms noisy_theta
#print axioms noisy_classification
#print axioms clean_classification
#print axioms clean_root

end AsymptoticReadModel
end AssemblyP1
