import AssemblyP1.CleanCounterWidth

/-! Width bounds for the actual sparse-score fold, including intermediate
prefixes and scores computed for a candidate that ultimately rejects. -/
set_option autoImplicit false
namespace AssemblyP1.CleanScoreWidth
open SourceFaithfulIs ResearchQuestions ExactReadLikelihood CleanCounterWidth CleanTableCost
open CleanCandidateLocalScore CleanNearIndex CleanConcreteComposition
open CleanNearLengthScan CleanReadDictionary CleanFixedTrie CleanDictionaryMatcher
open CleanLocalFilter CleanSparseCoverageScore CleanCappedScore
open CleanLargeScore CleanLargeCountVector CleanObservedGraph CleanVertexIndex
open CleanMainComposition CleanRealizableGuard CleanExplicitOutput
open CleanLinearRuntime CleanSharedLogScan
variable {L : ℕ}

theorem readCount_le (D : DNAGenome) (L : ℕ) (w : DNARead L) :
    readCount D L w ≤ D.len := by
  unfold readCount
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem localPair_bounds (D : DNAGenome) (L K : ℕ) (hL : 0<L)
    (ids : Fin D.len → Fin K) (hids : IndexCorrect D L K ids)
    {a b c : ℕ} (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (p : ℕ × ℕ)
    (hp : p∈pairs K (localCells D L K ids (fromDictionary (build (sampleRecords x y z))))) :
    p.1≤c ∧ p.2≤D.len := by
  unfold pairs at hp
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hp
  rw [←hi]
  by_cases h : ∃ r,ids r=i
  · obtain ⟨r,hr⟩ := h
    rw [←hr,pair_at D L K hL ids hids x y z r]
    exact ⟨multiplicity_le _ _,readCount_le _ _ _⟩
  · rw [pair_unused D L K hL ids _ (sampleRecords_uniform x y z) i (fun r hr=>h ⟨r,hr⟩)]
    simp

theorem holdoutPair_bounds (L n h : ℕ) (x y : Fin (n/3) → DNARead L)
    (z : Fin (n-2*(n/3)) → DNARead L) (hL : 2≤L) (hn : 0<n/3)
    (p : ℕ × ℕ)
    (hp : p∈holdoutPairs (vector (n/3) h (arcList (source x y z))
      (guarded graphPrep L _ (arcList (source x y z))).observed)) :
    p.1≤n ∧ p.2≤h := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have hc := weighted_count_le L n h x y z hL hn q hq
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
  have hz := (entry_counts x y z e he).2
  have hm := multiplicity_le z e.word
  change e.entry.third≤n ∧ _
  omega

/-- Both accumulators are bounded for any prefix; each step is nonnegative
and no individual input frequency exceeds n. -/
theorem accumulate_bounds (logs : ℕ → ℕ) (xs : List (ℕ × ℕ)) (n M : ℕ)
    (hn : ∀ p∈xs,p.1≤n) (hM : ∀ p∈xs,logs p.2≤M) :
    (accumulate logs xs).1≤xs.length*n ∧
    0≤(accumulate logs xs).2 ∧
    (accumulate logs xs).2≤(xs.length*n*M:ℕ) := by
  rw [accumulate_spec]
  dsimp only
  refine ⟨sum_map_le xs Prod.fst n hn,?_,?_⟩
  · exact List.sum_nonneg (by intro a ha; obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha; positivity)
  · have hs := sum_map_le xs (fun p=>p.1*logs p.2) (n*M)
      (fun p hp=>Nat.mul_le_mul (hn p hp) (hM p hp))
    have hcast : ((xs.map (fun p=>p.1*logs p.2)).sum:ℤ) =
        (xs.map (fun p=>(p.1:ℤ)*(logs p.2:ℤ))).sum := by
      clear hn hM hs
      induction xs with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,ih]
    rw [←hcast]
    exact_mod_cast (show (xs.map (fun p=>p.1*logs p.2)).sum≤xs.length*n*M by simpa [Nat.mul_assoc] using hs)

/-- Input-size width used for ordinary counters and address indices. -/
def W (n L : ℕ) : ℕ := wordBits n L

theorem nL_le_word (n L : ℕ) :
    n*L+L+2 < 2^W n L := CleanLinearRuntime.wordSize_sufficient n L

theorem dimensions_fit (n L : ℕ) (hn : 1≤n) (hL : 2≤L) :
    n+L+2 < 2^W n L := by
  have h := nL_le_word n L
  have hn' : n≤n*L := by nlinarith
  omega

/-- A rejected candidate may temporarily accumulate as many as
O(n²) counts. The actual vector has at most n entries of weight at
most h≤n, so this never creates an unbounded-width arithmetic step. -/
theorem unvalidated_total_fit (L n h : ℕ)
    (x y : Fin (n/3) → DNARead L)
    (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hn : 0<n/3) (hh : h≤n) :
    total (vector (n/3) h (arcList (source x y z))
      (guarded graphPrep L _ (arcList (source x y z))).observed)<2^(2*W n L) := by
  have ht := unvalidated_total_le L n h x y z hL hn
  have hf := dimensions_fit n L (by omega) hL
  have h1 : n < 2^W n L := by omega
  have h2 : n*h ≤ n*n := Nat.mul_le_mul_left n hh
  have h3 : n*n < (2^W n L)*(2^W n L) := by
    exact Nat.mul_lt_mul_of_lt_of_le h1 h1.le (by positivity)
  rw [←pow_add,show W n L+W n L=2*W n L by omega] at h3
  omega

#print axioms localPair_bounds
#print axioms holdoutPair_bounds
#print axioms accumulate_bounds
#print axioms unvalidated_total_fit
end AssemblyP1.CleanScoreWidth
