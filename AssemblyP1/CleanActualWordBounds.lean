import AssemblyP1.CleanScoreWordBounds
import AssemblyP1.CleanNearRuntime

/-! Instantiate the word-width bounds at the actual near and large
candidate call sites. No statistical success hypothesis is used: a
candidate may be spurious, and a rounded vector may fail validation. -/
set_option autoImplicit false
namespace AssemblyP1.CleanActualWordBounds
open SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open CleanConcreteComposition CleanScoreWordBounds CleanScoreWidth CleanCounterWidth
open CleanSparseCoverageScore CleanCappedScore CleanTableCost
open CleanCandidateLocalScore CleanNearIndex CleanNearLengthScan CleanReadDictionary
open CleanFixedTrie CleanDictionaryMatcher CleanLocalFilter CleanNearRuntime
open CleanLargeScore CleanLargeCountVector CleanObservedGraph CleanVertexIndex
open CleanMainComposition CleanRealizableGuard CleanSharedLogScan CleanActualScanBounds
open CleanLinearRuntime CleanIntegerArithmetic CleanIntegerFilter

/-- Magnitudes throughout the score fold and the two subtractions.
A sufficiently large fixed multiple of W is one word in the chosen RAM. -/
def ScoreFits (n L cap h : ℕ) (xs : List (ℕ × ℕ)) : Prop :=
  ∀ k : ℕ,
    (accumulate (tableLookup n L cap) (xs.take k)).1<2^(11*W n L) ∧
    |(accumulate (tableLookup n L cap) (xs.take k)).2|<(2^(11*W n L):ℕ) ∧
    |(accumulate (tableLookup n L cap) xs).2 -
      (n-2*(n/3):ℕ)*(tableLookup n L cap h:ℤ)|<(2^(11*W n L):ℕ) ∧
    |(accumulate (tableLookup n L cap) xs).2 -
      (n-2*(n/3):ℕ)*(tableLookup n L cap h:ℤ) -
      6*h*(tableLookup n L cap 2:ℤ)|<(2^(11*W n L):ℕ)

theorem scoreFits_of_bounds (n L cap h : ℕ) (xs : List (ℕ × ℕ))
    (hn : 1≤n) (hL : 2≤L) (hc : cap≤n+L)
    (hlen : xs.length≤4*(n+L)+1) (hh : h≤n+L)
    (hfreq : ∀ p∈xs,p.1≤n) : ScoreFits n L cap h xs := by
  intro k
  exact sparse_prefix_word_bound n L cap (n-2*(n/3)) h k xs hn hL hc hlen
    (by omega) hh hfreq

theorem near_score_fits (L n t cap : ℕ)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (D : DNAGenome) (hL : 2≤L) (hn : L≤n) (hc : cap≤n+L)
    (hD : D∈nearList L n t x) :
    let I := indexer minStart L D
    ScoreFits n L cap D.len
      (pairs I.capacity (localCells D L I.capacity I.ids
        (fromDictionary (build (sampleRecords x y z))))) := by
  let I := indexer minStart L D
  have hLG := nearList_length_gt L n t x D hD
  have hlen := nearList_cap L n t x D hD
  have hhalf := nearRmax_le_half L n t
  have hi : IndexValid L D I :=
    indexer_valid minStart minStart_valid CleanSuffixRedirectMembership.suffixValid
      L D hL hLG.le
  have hcapacity := indexer_cap minStart L D
  dsimp only
  apply scoreFits_of_bounds n L cap D.len _ (by omega) hL hc
  · rw [pairs_length]
    change I.capacity≤4*(n+L)+1
    change I.capacity≤2*(D.len+L-1)+1 at hcapacity
    omega
  · omega
  · intro p hp
    have hf := localPair_bounds D L I.capacity (by omega) I.ids hi.1 x y z p hp
    omega

theorem large_score_fits (L n h cap : ℕ)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hn : 0<n/3) (hh : h≤n) (hc : cap≤n+L) :
    ScoreFits n L cap h
      (holdoutPairs (vector (n/3) h (arcList (source x y z))
        (guarded graphPrep L _ (arcList (source x y z))).observed)) := by
  apply scoreFits_of_bounds n L cap h _ (by omega) hL hc
  · unfold holdoutPairs
    rw [List.length_map,vector_length]
    have ha := arc_length_le x y z
    omega
  · omega
  · intro p hp
    exact (holdoutPair_bounds L n h x y z hL hn p hp).1

/-- The minimum computation uses no larger number than a supplied
training count, even when all counts are zero. -/
theorem minimumPairs_le (ps : List (ℕ × ℕ)) (m : ℕ)
    (hp : ∀ p ∈ ps, p.2 ≤ m) : minimumPairs ps ≤ m := by
  by_cases he : ps=[]
  · simp [he,minimumPairs]
  · obtain ⟨p,hp',heq⟩ := (minimumPairs_spec ps he).2
    rw [heq]
    exact hp p hp'

theorem near_training_bounds (L n t : ℕ)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (D : DNAGenome) (hL : 2≤L) (hD : D∈nearList L n t x) :
    let I := indexer minStart L D
    ∀ p∈representativePairs
      (localCells D L I.capacity I.ids (fromDictionary (build (sampleRecords x y z))))
      I.representatives,p.1≤D.len ∧ p.2≤n/3 := by
  let I := indexer minStart L D
  have hg := nearList_length_gt L n t x D hD
  have hi : IndexValid L D I :=
    indexer_valid minStart minStart_valid CleanSuffixRedirectMembership.suffixValid
      L D hL hg.le
  dsimp only
  intro p hp
  obtain ⟨w,_,rfl⟩ := (representativePairs_mem D L I.capacity (by omega) I.ids hi.1
    x y z _ I.representatives (CleanCanonicalRepresentatives.family_sub _ _) hi.2 p).mp hp
  exact ⟨readCount_le _ _ _,multiplicity_le _ _⟩

theorem large_training_bounds (L n h : ℕ)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hn : 0<n/3) :
    let es := arcList (source x y z)
    let info := guarded graphPrep L _ es
    ∀ p∈repPairs info.isRep (vector (n/3) h es info.observed),
      p.1≤h ∧ p.2≤n/3 := by
  dsimp only
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have hv := (List.mem_filter.mp hq).1
  have hweight := weighted_count_le L n h x y z hL hn q hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
  change _≤h ∧ e.entry.second≤n/3
  rw [(entry_counts x y z e he).1]
  exact ⟨hweight,multiplicity_le _ _⟩

/-- Every intermediate of lengthInterval, within and the rounded count
numerator/denominator is covered by this single polynomial bound.
All factors and summands are nonnegative, so the bound also covers their
partial products and sums. -/
theorem filterArithmetic_le (m h a c k N : ℕ)
    (hm : m≤N) (hh : h≤N) (ha : a≤N) (hc : c≤N) (hk : k≤N) :
    9*m≤32*N*N+32*N ∧ 11*m≤32*N*N+32*N ∧
    10*h*k≤32*N*N+32*N ∧
    20*a*m+h*k≤32*N*N+32*N ∧
    20*h*c+h*k≤32*N*N+32*N ∧
    2*h*c+m≤32*N*N+32*N ∧ 2*m≤32*N*N+32*N := by
  have h1 := Nat.mul_le_mul ha hm
  have h2 := Nat.mul_le_mul hh hc
  have h3 := Nat.mul_le_mul hh hk
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

#print axioms near_score_fits
#print axioms large_score_fits
#print axioms near_training_bounds
#print axioms large_training_bounds
#print axioms filterArithmetic_le
end AssemblyP1.CleanActualWordBounds
