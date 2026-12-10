import AssemblyP1.CleanGenomeConcentration
import AssemblyP1.CleanFrequencyFilter
import AssemblyP1.KnownLengthIdentifiability

/-! Concrete filter predicates and their exact implications for genomes.
Representative equality across nonbranching chains is the separate
structural obligation; the filter itself needs no true length. -/
namespace AssemblyP1.CleanGenomeFilter
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecoveryGenome CleanAllLengthsStructure CleanGenomeSeparation
open CleanFrequencyFilter GenomeSpectrumFibre EmpiricalDivergence
open scoped Classical BigOperators

def IsMinimum {W : Type*} (C : Finset W) (x : W → ℝ) (m : ℝ) : Prop :=
  (∃ w ∈ C, x w=m) ∧ ∀ w∈C, m ≤ x w

theorem exists_minimum {W : Type*} (C : Finset W) (hC : C.Nonempty) (x : W → ℝ) :
    ∃ m, IsMinimum C x m := by
  classical
  let D := C.image x
  have hD : D.Nonempty := hC.image x
  let m := D.min' hD
  have hmem : m∈D := Finset.min'_mem D hD
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hmem
  exact ⟨m,⟨w,hw,he⟩,fun v hv => Finset.min'_le D _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)⟩

def Accurate (S : DNAGenome) (L : ℕ) (C : Finset (DNARead L)) (x : DNARead L → ℝ) : Prop :=
  ∀ w∈C, |circularReadPMF S L w-x w| ≤ (0.01:ℝ)/S.len

def Passes (D : DNAGenome) (L : ℕ) (C : Finset (DNARead L)) (x : DNARead L → ℝ) (m : ℝ) : Prop :=
  0 < m ∧ (0.9:ℝ)/m ≤ D.len ∧ (D.len:ℝ) ≤ (1.1:ℝ)/m ∧
    ∀ w∈C, |circularReadPMF D L w-x w| ≤ m/20

/-- A unit representative and accurate estimates force the observed
minimum to be within 1% of the inverse true length. -/
theorem minimum_accuracy (S : DNAGenome) (L : ℕ) (C : Finset (DNARead L))
    (x : DNARead L → ℝ) (m : ℝ) (hC : C⊆supportEdges S L)
    (hunit : ∃ w∈C, readCount S L w=1)
    (hmin : IsMinimum C x m) (hacc : Accurate S L C x) :
    (0.99:ℝ)/S.len ≤ m ∧ m ≤ (1.01:ℝ)/S.len := by
  obtain ⟨⟨v,hv,hvm⟩,hmin⟩ := hmin
  obtain ⟨w,hw,hw1⟩ := hunit
  have hg : (0:ℝ) < S.len := by exact_mod_cast S.len_pos
  have hvp : 1/(S.len:ℝ) ≤ circularReadPMF S L v := by
    rw [←count_pmf]
    exact div_le_div_of_nonneg_right (by
      exact_mod_cast (show 1 ≤ readCount S L v from (mem_supportEdges S L v).mp (hC hv))) hg.le
  have hwp : circularReadPMF S L w=1/(S.len:ℝ) := by
    rw [←count_pmf]
    change (readCount S L w:ℝ)/(S.len:ℝ)=1/(S.len:ℝ)
    rw [hw1,Nat.cast_one]
  have h1 := abs_le.mp (hacc v hv)
  have h2 := abs_le.mp (hacc w hw)
  rw [hvm] at h1
  rw [hwp] at h2
  constructor
  · have he : (0.99:ℝ)/S.len=1/(S.len:ℝ)-(0.01:ℝ)/S.len := by ring
    rw [he]
    linarith [h1.2]
  · have he : (1.01:ℝ)/S.len=1/(S.len:ℝ)+(0.01:ℝ)/S.len := by ring
    rw [he]
    linarith [h2.1,hmin w hw]

theorem truth_passes (S : DNAGenome) (L : ℕ) (C : Finset (DNARead L))
    (x : DNARead L → ℝ) (m : ℝ) (hC : C⊆supportEdges S L)
    (hunit : ∃ w∈C, readCount S L w=1)
    (hmin : IsMinimum C x m) (hacc : Accurate S L C x) :
    Passes S L C x m := by
  obtain ⟨hmlo,hmhi⟩ := minimum_accuracy S L C x m hC hunit hmin hacc
  have hg : (0:ℝ) < S.len := by exact_mod_cast S.len_pos
  obtain ⟨hm,hl,hh,_⟩ := true_filter S.len m 0 0 hg hmlo hmhi (by simp; positivity)
  exact ⟨hm,hl,hh,fun w hw => (true_filter S.len m _ _ hg hmlo hmhi (hacc w hw)).2.2.2⟩

/-- Equal counts on a common representative transfer the coordinate
closeness from representatives to every supported read type. -/
theorem same_support_close (S D : DNAGenome) (L : ℕ) (C : Finset (DNARead L))
    (x : DNARead L → ℝ) (m : ℝ) (hC : C⊆supportEdges S L)
    (hunit : ∃ w∈C, readCount S L w=1)
    (hmin : IsMinimum C x m) (hacc : Accurate S L C x)
    (hpass : Passes D L C x m)
    (hsupp : supportEdges S L=supportEdges D L)
    (hrep : ∀ w∈supportEdges S L, ∃ v∈C,
      readCount S L w=readCount S L v ∧ readCount D L w=readCount D L v) :
    (0.89:ℝ)*S.len ≤ D.len ∧ (D.len:ℝ) ≤ (1.12:ℝ)*S.len ∧
      ∀ w, |circularReadPMF S L w-circularReadPMF D L w| ≤ (0.061:ℝ)/S.len := by
  obtain ⟨hmlo,hmhi⟩ := minimum_accuracy S L C x m hC hunit hmin hacc
  have hg : (0:ℝ) < S.len := by exact_mod_cast S.len_pos
  obtain ⟨hl,hh⟩ := passing_length S.len D.len m hg hmlo hmhi hpass.2.1 hpass.2.2.1
  refine ⟨hl,hh,?_⟩
  intro w
  by_cases hw : w∈supportEdges S L
  · obtain ⟨v,hv,hs,hd⟩ := hrep w hw
    have h := passing_close S.len m _ _ _ hg hmhi (hacc v hv) (hpass.2.2.2 v hv)
    rw [←count_pmf S L,←count_pmf D L] at h ⊢
    dsimp only at h ⊢
    rw [hs,hd]
    exact h
  · have hs : readCount S L w=0 := by
      rw [mem_supportEdges] at hw
      omega
    rw [hsupp] at hw
    have hd : readCount D L w=0 := by
      rw [mem_supportEdges] at hw
      omega
    rw [←count_pmf S L,←count_pmf D L]
    simp [hs,hd]
    positivity

/-- Two passing candidates with the same support and length have identical
integer spectra, provided the representatives are chosen from that support. -/
theorem passing_same_length_counts (S D : DNAGenome) (L : ℕ) (C : Finset (DNARead L))
    (x : DNARead L → ℝ) (m : ℝ) (hlen : S.len=D.len)
    (hsupp : supportEdges S L=supportEdges D L)
    (hS : Passes S L C x m) (hD : Passes D L C x m)
    (hrep : ∀ w∈supportEdges S L, ∃ v∈C,
      readCount S L w=readCount S L v ∧ readCount D L w=readCount D L v) :
    readCount S L=readCount D L := by
  funext w
  by_cases hw : w∈supportEdges S L
  · obtain ⟨v,hv,hs,hd⟩ := hrep w hw
    rw [hs,hd]
    have hg : (0:ℝ) < S.len := by exact_mod_cast S.len_pos
    have ha := hS.2.2.2 v hv
    have hb := hD.2.2.2 v hv
    rw [←count_pmf S L] at ha
    rw [←count_pmf D L,←hlen] at hb
    exact passing_count_unique _ _ S.len m (x v) hg hS.1 hS.2.2.1 ha hb
  · have hs : readCount S L w=0 := by rw [mem_supportEdges] at hw;omega
    rw [hsupp] at hw
    have hd : readCount D L w=0 := by rw [mem_supportEdges] at hw;omega
    exact hs.trans hd.symm

#print axioms minimum_accuracy
#print axioms truth_passes
#print axioms same_support_close
#print axioms passing_same_length_counts
end AssemblyP1.CleanGenomeFilter
