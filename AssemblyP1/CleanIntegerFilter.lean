import AssemblyP1.CleanIntegerArithmetic

/-! Candidate filter expressed entirely in integer histogram arithmetic.
All inequalities include their exact boundary cases. -/
namespace AssemblyP1.CleanIntegerFilter
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecoveryGenome CleanAllLengthsStructure CleanGenomeFilter
open CleanCandidateFilter CleanIntegerArithmetic EmpiricalDivergence
open scoped Classical BigOperators

def within (n h a c k : ℕ) : Prop :=
  20*a*n ≤ 20*h*c+h*k ∧ 20*h*c ≤ 20*a*n+h*k

instance (n h a c k : ℕ) : Decidable (within n h a c k) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem within_iff (n h a c k : ℕ) (hn : 0<n) (hh : 0<h) :
    within n h a c k ↔ |(a:ℝ)/h-(c:ℝ)/n|≤((k:ℝ)/n)/20 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hhR : (0:ℝ)<h := by exact_mod_cast hh
  rw [abs_le]
  have hmul : (0:ℝ)<20*(h:ℝ)*n := by positivity
  have hd : (-(k:ℝ)/n/20 ≤ (a:ℝ)/h-(c:ℝ)/n) ↔
      (20:ℝ)*h*c≤20*a*n+h*k := by
    field_simp
    constructor <;> intro h0 <;> nlinarith
  have hu : ((a:ℝ)/h-(c:ℝ)/n ≤ (k:ℝ)/n/20) ↔
      (20:ℝ)*a*n≤20*h*c+h*k := by
    field_simp
    constructor <;> intro h0 <;> nlinarith
  rw [←neg_div,←neg_div,hd,hu]
  unfold within
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨by exact_mod_cast h2,by exact_mod_cast h1⟩
  · rintro ⟨h2,h1⟩
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

def integerPasses (L n h : ℕ) (R : Finset (DNARead L))
    (a c : DNARead L → ℕ) : Prop :=
  let k := minPositiveCount R c
  0 < k ∧ lengthInterval n h k ∧ ∀ w∈R,within n h (a w) (c w) k

theorem integerPasses_iff (D : DNAGenome) (L n : ℕ) (hn : 0<n)
    (R : Finset (DNARead L)) (c : DNARead L → ℕ) :
    integerPasses L n D.len R (readCount D L) c ↔
      Passes D L R (fun w => (c w:ℝ)/n)
        (minimum R (fun w => (c w:ℝ)/n)) := by
  classical
  by_cases hR : R.Nonempty
  · rw [minimum_freq_eq R c n hn hR]
    let k := minPositiveCount R c
    change (0 < k ∧ lengthInterval n D.len k ∧ _) ↔ _
    unfold Passes
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    have hk : 0 < k ↔ 0<(k:ℝ)/n := by
      rw [div_pos_iff_of_pos_right hnR]
      exact_mod_cast Iff.rfl
    constructor
    · rintro ⟨h1,h2,h3⟩
      obtain ⟨hl,hu⟩ := (lengthInterval_iff n D.len k hn h1).mp h2
      refine ⟨hk.mp h1,hl,hu,?_⟩
      intro w hw
      rw [circularReadPMF_eq_count]
      change |(readCount D L w:ℝ)/D.len-(c w:ℝ)/n|≤(k:ℝ)/n/20
      exact (within_iff n D.len (readCount D L w) (c w) k hn D.len_pos).mp (h3 w hw)
    · rintro ⟨h1,hl,hu,h3⟩
      have hk0 := hk.mpr h1
      refine ⟨hk0,(lengthInterval_iff n D.len k hn hk0).mpr ⟨hl,hu⟩,?_⟩
      intro w hw
      apply (within_iff n D.len (readCount D L w) (c w) k hn D.len_pos).mpr
      have h := h3 w hw
      rw [circularReadPMF_eq_count] at h
      exact h
  · simp [integerPasses,minPositiveCount,minimum,hR,Passes]

theorem integerKeep_iff (D : DNAGenome) (L n : ℕ) (hn : 0<n)
    (R : RepFamily L) (c : DNARead L → ℕ) (u : DNARead L) :
    (L≤D.len ∧ 0 < readCount D L u ∧
      integerPasses L n D.len (R (supportEdges D L)) (readCount D L) c) ↔
      keep L R (fun w => (c w:ℝ)/n) u D := by
  unfold keep
  rw [integerPasses_iff D L n hn]

#print axioms within_iff
#print axioms integerPasses_iff
#print axioms integerKeep_iff
end AssemblyP1.CleanIntegerFilter
