import AssemblyP1.CleanCandidateHistogram
import AssemblyP1.CleanSparseCoverageScore

/-! Connect candidate-local indexed histogram cells to the mathematical
spectrum and certified score. A substring indexer supplies the window
equivalence contract. Dictionary lookup and aggregation are concrete. -/
namespace AssemblyP1.CleanCandidateLocalScore
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanFixedTrie CleanCircularMatcher CleanReadDictionary CleanCandidateHistogram
open CleanHistogramScore CleanSparseCoverageScore CleanCertifiedScore CleanLogPrecision
open CleanDictionaryMatcher CleanTrieHistogram
open scoped Classical BigOperators

def IndexCorrect (D : DNAGenome) (L K : ℕ) (ids : Fin D.len → Fin K) : Prop :=
  ∀ r s, ids r=ids s ↔ D.window L r=D.window L s

/-- Runtime list zip: no indexing into a linked list of reports. -/
def items (D : DNAGenome) (L K : ℕ) (ids : Fin D.len → Fin K)
    (m : Matcher) : List Item :=
  (List.ofFn (fun r => (ids r).val)).zip (reportCircular m D L)

theorem items_spec (D : DNAGenome) (L K : ℕ) (hL : 0 < L)
    (ids : Fin D.len → Fin K) (xs : List (Block × List (Fin 4)))
    (hlen : ∀ x∈xs,x.2.length=L) :
    items D L K ids (fromDictionary (build xs)) =
      List.ofFn (fun r => ((ids r).val,lookup (build xs).root (readWord (D.window L r)))) := by
  have hrep := reportCircular_length (fromDictionary (build xs)) D L hL
  unfold items
  apply List.ext_getElem
  · simp [List.length_zip,hrep]
  · intro i hi hj
    have hiD : i < D.len := by simpa using hj
    have hiR : i<(reportCircular (fromDictionary (build xs)) D L).length := by
      rw [hrep]; exact hiD
    rw [List.getElem_zip,List.getElem_ofFn,List.getElem_ofFn]
    have hr := reportCircular_at xs L hL hlen D ⟨i,hiD⟩
    rw [getElem!_pos (reportCircular (fromDictionary (build xs)) D L) i hiR] at hr
    simp only [Prod.mk.injEq,true_and]
    exact hr

def localCells (D : DNAGenome) (L K : ℕ) (ids : Fin D.len → Fin K)
    (m : Matcher) : Array Cell :=
  aggregate K (items D L K ids m)

theorem local_count (D : DNAGenome) (L K : ℕ) (hL : 0 < L)
    (ids : Fin D.len → Fin K) (hids : IndexCorrect D L K ids)
    (xs : List (Block × List (Fin 4))) (hlen : ∀ x∈xs,x.2.length=L)
    (r : Fin D.len) :
    ((localCells D L K ids (fromDictionary (build xs)))[(ids r).val]!).count =
      readCount D L (D.window L r) := by
  unfold localCells
  rw [aggregate_count _ _ _ (ids r).isLt,items_spec D L K hL ids xs hlen,countP_ofFn]
  unfold readCount
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro s _
  simp only [decide_eq_true_eq,Fin.val_inj]
  simp only [hids s r]

theorem local_payload (D : DNAGenome) (L K : ℕ) (hL : 0 < L)
    (ids : Fin D.len → Fin K) (hids : IndexCorrect D L K ids)
    (xs : List (Block × List (Fin 4))) (hlen : ∀ x∈xs,x.2.length=L)
    (r : Fin D.len) :
    ((localCells D L K ids (fromDictionary (build xs)))[(ids r).val]!).payload =
      lookup (build xs).root (readWord (D.window L r)) := by
  unfold localCells
  rw [items_spec D L K hL ids xs hlen]
  apply aggregate_payload _ _ _ (ids r).isLt
  · intro e he hid
    obtain ⟨s,hs⟩ := List.mem_ofFn.mp he
    subst e
    have heq := (hids s r).mp (Fin.ext hid)
    rw [heq]
  · exact ⟨_,List.mem_ofFn.mpr ⟨r,rfl⟩,rfl⟩

theorem local_unused (D : DNAGenome) (L K : ℕ) (hL : 0 < L)
    (ids : Fin D.len → Fin K) (xs : List (Block × List (Fin 4)))
    (hlen : ∀ x∈xs,x.2.length=L) (i : Fin K)
    (hi : ∀ r,ids r≠i) :
    ((localCells D L K ids (fromDictionary (build xs)))[i.val]!).count=0 := by
  unfold localCells
  rw [aggregate_count _ _ _ i.isLt,items_spec D L K hL ids xs hlen,countP_ofFn]
  simp [Fin.val_inj,hi]

def holdout (e : Cell) : ℕ := (e.payload.map Entry.third).getD 0

def pair (e : Cell) : ℕ × ℕ :=
  if e.count=0 then (0,0) else (holdout e,e.count)

def pairs (K : ℕ) (cells : Array Cell) : List (ℕ × ℕ) :=
  List.ofFn (fun i : Fin K => pair cells[i.val]!)

theorem pair_at (D : DNAGenome) (L K : ℕ) (hL : 0 < L)
    (ids : Fin D.len → Fin K) (hids : IndexCorrect D L K ids)
    {a b c : ℕ} (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (r : Fin D.len) :
    pair ((localCells D L K ids (fromDictionary (build (sampleRecords x y z))))[(ids r).val]!) =
      (CleanHistogramScore.multiplicity z (D.window L r),readCount D L (D.window L r)) := by
  have hlen := sampleRecords_uniform x y z
  have hc := local_count D L K hL ids hids _ hlen r
  have hp := local_payload D L K hL ids hids _ hlen r
  have hpos : 0 < readCount D L (D.window L r) := by
    unfold readCount
    apply Finset.card_pos.mpr
    exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  unfold pair
  rw [hc,ite_eq_right hpos.ne',Prod.mk.injEq]
  refine ⟨?_,rfl⟩
  unfold holdout
  rw [hp]
  exact third_counts x y z (D.window L r)

theorem pair_unused (D : DNAGenome) (L K : ℕ) (hL : 0 < L)
    (ids : Fin D.len → Fin K) (xs : List (Block × List (Fin 4)))
    (hlen : ∀ x∈xs,x.2.length=L) (i : Fin K) (hi : ∀ r,ids r≠i) :
    pair ((localCells D L K ids (fromDictionary (build xs)))[i.val]!)=(0,0) := by
  unfold pair
  rw [local_unused D L K hL ids xs hlen i hi,ite_eq_left rfl]

/-- A generic summation bridge from actual local cells to each distinct
read in the mathematical support. Zero cells incur only a constant scan
cost and do not contribute to either covered mass or dot product. -/
theorem pair_sum {M : Type} [AddCommMonoid M]
    (D : DNAGenome) (L K : ℕ) (hL : 0 < L)
    (ids : Fin D.len → Fin K) (hids : IndexCorrect D L K ids)
    {a b c : ℕ} (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (f : ℕ × ℕ → M) (hf : f (0,0)=0) :
    ((pairs K (localCells D L K ids (fromDictionary (build (sampleRecords x y z))))).map f).sum =
      ∑ w∈supportEdges D L,f (CleanHistogramScore.multiplicity z w,readCount D L w) := by
  classical
  let cells := localCells D L K ids (fromDictionary (build (sampleRecords x y z)))
  let I := Finset.univ.image ids
  let pick (i : Fin K) (hi : i∈I) : Fin D.len :=
    Classical.choose (Finset.mem_image.mp hi)
  have hpick (i : Fin K) (hi : i∈I) : ids (pick i hi)=i :=
    (Classical.choose_spec (Finset.mem_image.mp hi)).2
  change ((pairs K cells).map f).sum=_
  unfold pairs
  rw [List.map_ofFn,List.sum_ofFn]
  rw [←Finset.sum_subset (show I⊆Finset.univ from Finset.subset_univ I)]
  · apply Finset.sum_bij (fun i hi => D.window L (pick i hi))
    · intro i hi
      apply (mem_supportEdges D L _).mpr
      unfold readCount
      exact Finset.card_pos.mpr ⟨pick i hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    · intro i hi j hj he
      have hh := (hids (pick i hi) (pick j hj)).mpr he
      rw [hpick i hi,hpick j hj] at hh
      exact hh
    · intro w hw
      obtain ⟨r,hr⟩ := Finset.card_pos.mp ((mem_supportEdges D L w).mp hw)
      have hwin := (Finset.mem_filter.mp hr).2
      let i := ids r
      have hi : i∈I := Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩
      refine ⟨i,hi,?_⟩
      exact ((hids (pick i hi) r).mp (hpick i hi)).trans hwin
    · intro i hi
      have h := pair_at D L K hL ids hids x y z (pick i hi)
      rw [hpick i hi] at h
      exact congrArg f h
  · intro i _ hi
    have hnone : ∀ r,ids r≠i := by
      intro r hr
      exact hi (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,hr⟩)
    have h := pair_unused D L K hL ids _ (sampleRecords_uniform x y z) i hnone
    change f (pair cells[i.val]!)=0
    rw [h,hf]

theorem local_score (D : DNAGenome) (L K n : ℕ) (hL : 0 < L)
    (ids : Fin D.len → Fin K) (hids : IndexCorrect D L K ids)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L) :
    sparseScore (logTable (n+L)) (n-2*(n/3)) D.len
      (pairs K (localCells D L K ids (fromDictionary (build (sampleRecords x y z))))) =
      if tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0
      then some (intScore L n D z) else none := by
  classical
  apply sparseScore_spec
  · exact pair_sum D L K hL ids hids x y z Prod.fst rfl
  · exact pair_sum D L K hL ids hids x y z
      (fun e => (e.1:ℤ)*(logTable (n+L) e.2:ℤ)) (by simp)

#print axioms items_spec
#print axioms local_count
#print axioms local_payload
#print axioms pair_sum
#print axioms local_score
end AssemblyP1.CleanCandidateLocalScore
