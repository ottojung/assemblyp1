import AssemblyP1.DNAReadModel

/-!
The two-candidate nonmonotonicity result in the actual four-nucleotide
DNA model. The proof sums only positive-probability tuples, proving
that all omitted tuples contribute zero. The concrete certificate
does not appear in the public theorem interface.
-/

namespace AssemblyP1.DNAReadNonmonotonicity
open SourceFaithfulIs ResearchQuestions ResearchPopulation ResearchStatistics
open DNAReadModel FiniteReadRecovery FiniteReadRecoveryGenome ExactReadLikelihood
open scoped Classical BigOperators
open Finset

private abbrev S : DNAGenome := ⟨3,by decide,![0,0,1]⟩
private abbrev D : DNAGenome := ⟨4,by decide,![0,0,0,1]⟩
private abbrev W := DNARead 2
private def words : Fin 3 → W := ![![0,0],![0,1],![1,0]]

private theorem words_injective : Function.Injective words := by decide

private theorem lawS (k : Fin 3) : readLaw S 2 (words k) = 1/3 := by
  rw [readLaw, circularReadPMF_eq_count]
  have h : (Finset.univ.filter (fun t : Fin S.len => S.window 2 t = words k)).card = 1 := by
    fin_cases k <;> decide
  rw [h]
  norm_num

private theorem lawD (k : Fin 3) : readLaw D 2 (words k) = ![1/2,1/4,1/4] k := by
  rw [readLaw, circularReadPMF_eq_count]
  have h : (Finset.univ.filter (fun t : Fin D.len => D.window 2 t = words k)).card =
      (![2,1,1] : Fin 3 → ℕ) k := by fin_cases k <;> decide
  rw [h]
  fin_cases k <;> norm_num

private theorem zero_outside (w : W) (h : w ∉ Set.range words) : readLaw S 2 w = 0 := by
  rw [readLaw,circularReadPMF_eq_count]
  have he : (Finset.univ.filter (fun t : Fin S.len => S.window 2 t = w)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hw := (Finset.mem_filter.mp ht).2
    apply h
    have hwin : S.window 2 t = words t := by fin_cases t <;> decide
    exact ⟨t,hwin.symm.trans hw⟩
  rw [he]
  simp

private def liftTuple {n : ℕ} (t : Fin n → Fin 3) : Fin n → W := words ∘ t

private theorem liftTuple_injective {n : ℕ} : Function.Injective (@liftTuple n) := by
  intro x y h
  funext i
  exact words_injective (congrFun h i)

private theorem outside_zero (n : ℕ) (r : Fin n → W)
    (h : r ∉ (Finset.univ : Finset (Fin n → Fin 3)).image liftTuple) :
    tupleLikelihood (readLaw S 2) n r = 0 := by
  classical
  by_cases hr : ∀ i, r i ∈ Set.range words
  · have h' : ∀ i, ∃ k, words k = r i := hr
    choose t ht using h'
    exact (h (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,funext ht⟩)).elim
  · push Not at hr
    obtain ⟨i,hi⟩ := hr
    unfold tupleLikelihood
    exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_outside _ hi)

private theorem probability_sum (n : ℕ) :
    probability S 2 n (fun r => readLikelihood D r < readLikelihood S r) =
      ∑ t : Fin n → Fin 3,
        if (∏ i : Fin n, (![1/2,1/4,1/4] : Fin 3 → ℝ) (t i)) <
            (∏ _i : Fin n, (1/3:ℝ))
        then ∏ _i : Fin n, (1/3:ℝ) else 0 := by
  classical
  rw [probability_congr S 2 n _ (fun r =>
    tupleLikelihood (readLaw D 2) n r < tupleLikelihood (readLaw S 2) n r)
    (fun r => by
      change (exactMultinomialLikelihood D 2 n r < exactMultinomialLikelihood S 2 n r) ↔ _
      rw [lt_iff_not_ge,lt_iff_not_ge]
      exact not_congr (exact_le_iff_tuple_le S D 2 n r))]
  unfold probability eventProb
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin n → Fin 3)).image liftTuple))
    (fun r _ hr => by rw [outside_zero n r hr]; split_ifs <;> rfl)]
  rw [Finset.sum_image (fun _ _ _ _ h => liftTuple_injective h)]
  apply Finset.sum_congr rfl
  intro t _
  simp [tupleLikelihood,liftTuple,lawS,lawD]

private theorem succ_one :
    probability S 2 1 (fun r => readLikelihood D r < readLikelihood S r) = 2/3 := by
  rw [probability_sum]
  have hu : (Finset.univ : Finset (Fin 1 → Fin 3)) = {fun _ => 0,fun _ => 1,fun _ => 2} := by decide
  rw [hu]
  simp +decide
  norm_num

private def enc2 (p : Fin 3 × Fin 3) : Fin 2 → Fin 3 := ![p.1,p.2]
private theorem enc2_inj : Function.Injective enc2 := by decide

private theorem succ_two :
    probability S 2 2 (fun r => readLikelihood D r < readLikelihood S r) = 4/9 := by
  rw [probability_sum]
  have hu : (Finset.univ : Finset (Fin 2 → Fin 3)) =
      (Finset.univ : Finset (Fin 3 × Fin 3)).image enc2 := by decide
  rw [hu,Finset.sum_image (fun _ _ _ _ h => enc2_inj h),Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_succ,Fin.prod_univ_succ,enc2]

/-- The explicit DNA statement, without fixing any particular genome. -/
theorem not_monotone :
    ¬ (∀ (S D : DNAGenome) (L : ℕ),
      2 ≤ L → L ≤ S.len → L ≤ D.len →
      Monotone (fun n => probability S L n
        (fun r => readLikelihood D r < readLikelihood S r))) := by
  intro h
  have hm := h S D 2 (by decide) (by decide) (by decide) (show 1 ≤ 2 by decide)
  change probability S 2 1 _ ≤ probability S 2 2 _ at hm
  rw [succ_one,succ_two] at hm
  norm_num at hm

#print axioms not_monotone
end AssemblyP1.DNAReadNonmonotonicity
