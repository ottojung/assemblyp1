import AssemblyP1.CleanHistogramScore

/-! Score in time proportional to candidate support, not dictionary size.
Accumulate the holdout mass covered by the candidate: equality with the
total number of holdout reads certifies positive likelihood. -/
namespace AssemblyP1.CleanSparseCoverageScore
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanCertifiedScore CleanHistogramScore CleanLogPrecision CleanScoreFixed
open scoped Classical BigOperators

/-- A candidate needs to inspect only its own edge types. Unobserved types
have zero holdout CleanHistogramScore.multiplicity; missing observed types make covered mass
strictly smaller than m. -/
theorem covered_mass_eq_iff {X : Type} [DecidableEq X] {m : ℕ}
    (ids : Fin m → X) (E : Finset X) :
    (∑ x ∈ E, CleanHistogramScore.multiplicity ids x)=m ↔ ∀ i,ids i∈E := by
  classical
  have hsum : (∑ x ∈ E,CleanHistogramScore.multiplicity ids x) =
      (Finset.univ.filter (fun i : Fin m => ids i∈E)).card := by
    have h := Finset.sum_fiberwise_eq_sum_filter Finset.univ E ids (fun _ => (1:ℕ))
    simpa [CleanHistogramScore.multiplicity,Finset.sum_const] using h
  rw [hsum]
  constructor
  · intro h i
    have he : (Finset.univ.filter (fun i : Fin m => ids i∈E))=Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      simp [h]
    have hi : i ∈ Finset.univ.filter (fun i : Fin m => ids i∈E) := by rw [he]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  · intro h
    simp [Finset.filter_true_of_mem (fun i _ => h i)]

theorem covered_genome_positive {L m : ℕ} (D : DNAGenome) (z : Fin m → DNARead L) :
    (∑ w ∈ supportEdges D L,CleanHistogramScore.multiplicity z w)=m ↔
      tupleLikelihood (circularReadPMF D L) m z≠0 := by
  rw [covered_mass_eq_iff]
  unfold tupleLikelihood
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h i _
    have hc := (mem_supportEdges D L (z i)).mp (h i)
    rw [circularReadPMF_eq_count]
    change (readCount D L (z i):ℝ)/D.len≠0
    exact div_ne_zero (by exact_mod_cast hc.ne') (by exact_mod_cast D.len_pos.ne')
  · intro h i
    apply (mem_supportEdges D L (z i)).mpr
    have hp := h i (Finset.mem_univ i)
    rw [circularReadPMF_eq_count] at hp
    change (readCount D L (z i):ℝ)/D.len≠0 at hp
    exact Nat.pos_of_ne_zero (by exact_mod_cast (div_ne_zero_iff.mp hp).1)

theorem score_on_support_eq (L n : ℕ) (D : DNAGenome)
    (z : Fin (n-2*(n/3)) → DNARead L)
    (hp : tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0) :
    vectorScore L n D.len (supportEdges D L) (CleanHistogramScore.multiplicity z) (readCount D L) =
      intScore L n D z :=
  vectorScore_eq L n D z z (supportEdges D L)
    ((covered_mass_eq_iff z _).mp ((covered_genome_positive D z).mpr hp)) _ (fun _ => rfl)

/-- The runtime score input consists of (holdout frequency, candidate
CleanHistogramScore.multiplicity) for each distinct candidate type, including unobserved
types. The fold visits each pair once, not each read. -/
def accumulate (logs : ℕ → ℕ) (xs : List (ℕ × ℕ)) : ℕ × ℤ :=
  xs.foldl (fun s e => (s.1+e.1,s.2+(e.1:ℤ)*(logs e.2:ℤ))) (0,0)

theorem accumulate_from (logs : ℕ → ℕ) (xs : List (ℕ × ℕ)) (a : ℕ × ℤ) :
    xs.foldl (fun s e => (s.1+e.1,s.2+(e.1:ℤ)*(logs e.2:ℤ))) a =
      (a.1+(xs.map Prod.fst).sum,a.2+(xs.map (fun e => (e.1:ℤ)*(logs e.2:ℤ))).sum) := by
  induction xs generalizing a with
  | nil => simp
  | cons e xs ih =>
    simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    congr 1 <;> ring

theorem accumulate_spec (logs : ℕ → ℕ) (xs : List (ℕ × ℕ)) :
    accumulate logs xs=((xs.map Prod.fst).sum,(xs.map (fun e => (e.1:ℤ)*(logs e.2:ℤ))).sum) := by
  unfold accumulate
  rw [accumulate_from]
  simp

def sparseScore (logs : ℕ → ℕ) (m h : ℕ) (xs : List (ℕ × ℕ)) : Option ℤ :=
  let s := accumulate logs xs
  if s.1=m then some (s.2-m*(logs h:ℤ)-6*h*(logs 2:ℤ)) else none

/-- When the sparse entries have the correct covered mass and dot product,
the result is precisely the certified integer score on positive likelihood.
No scan over the shared input dictionary is required. -/
theorem sparseScore_spec (L n : ℕ) (D : DNAGenome)
    (z : Fin (n-2*(n/3)) → DNARead L) (xs : List (ℕ × ℕ))
    (hm : (xs.map Prod.fst).sum=∑ w ∈ supportEdges D L,CleanHistogramScore.multiplicity z w)
    (hs : (xs.map (fun e => (e.1:ℤ)*(logTable (n+L) e.2:ℤ))).sum =
      ∑ w ∈ supportEdges D L,(CleanHistogramScore.multiplicity z w:ℤ)*(logTable (n+L) (readCount D L w):ℤ)) :
    sparseScore (logTable (n+L)) (n-2*(n/3)) D.len xs =
      if tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0
      then some (intScore L n D z) else none := by
  classical
  unfold sparseScore
  rw [accumulate_spec]
  dsimp only
  rw [hm,hs]
  by_cases hp : tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0
  · rw [ite_eq_left hp,ite_eq_left ((covered_genome_positive D z).mpr hp)]
    rw [←score_on_support_eq L n D z hp]
    simp [vectorScore,approxScore]
  · rw [ite_eq_right hp,ite_eq_right (fun he => hp ((covered_genome_positive D z).mp he))]

#print axioms covered_mass_eq_iff
#print axioms score_on_support_eq
#print axioms sparseScore_spec
end AssemblyP1.CleanSparseCoverageScore
