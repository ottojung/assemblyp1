import AssemblyP1.CleanCircularMatcher
import AssemblyP1.CleanTrieHistogram
import AssemblyP1.CleanHistogramScore

/-! Relate the shared executable dictionary counters to the actual
three-block sample of the statistical proof. -/
namespace AssemblyP1.CleanReadDictionary
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open CleanFixedTrie CleanACBuild CleanTrieHistogram CleanCircularMatcher
open scoped BigOperators

def records {L n : ℕ} (b : Block) (r : Fin n → DNARead L) :
    List (Block × List Letter) := List.ofFn (fun i => (b,readWord (r i)))

def sampleRecords {L a b c : ℕ} (x : Fin a → DNARead L)
    (y : Fin b → DNARead L) (z : Fin c → DNARead L) :=
  records .first x++records .second y++records .third z

@[simp] theorem records_length {L n : ℕ} (b : Block) (r : Fin n → DNARead L) :
    (records b r).length=n := List.length_ofFn

theorem records_uniform {L n : ℕ} (b : Block) (r : Fin n → DNARead L) :
    ∀ e∈records b r,e.2.length=L := by
  intro e he
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp he
  rw [←hi]
  simp

theorem sampleRecords_uniform {L a b c : ℕ} (x : Fin a → DNARead L)
    (y : Fin b → DNARead L) (z : Fin c → DNARead L) :
    ∀ e∈sampleRecords x y z,e.2.length=L := by
  intro e he
  simp only [sampleRecords,List.mem_append] at he
  rcases he with (h|h)|h
  · exact records_uniform .first x e h
  · exact records_uniform .second y e h
  · exact records_uniform .third z e h

theorem countP_ofFn {A : Type} {n : ℕ} (f : Fin n → A) (p : A → Bool) :
    (List.ofFn f).countP p=∑ i,if p (f i) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.countP_cons,Fin.sum_univ_succ,ih]
    omega

theorem hits_append (xs ys : List (Block × List Letter)) (b : Block) (w : List Letter) :
    CleanTrieHistogram.hits (xs++ys) b w=
      CleanTrieHistogram.hits xs b w+CleanTrieHistogram.hits ys b w := by
  unfold CleanTrieHistogram.hits
  rw [List.countP_append]

theorem records_hits {L n : ℕ} (b c : Block) (r : Fin n → DNARead L) (w : DNARead L) :
    CleanTrieHistogram.hits (records b r) c (readWord w)=
      if b=c then CleanHistogramScore.multiplicity r w else 0 := by
  classical
  unfold CleanTrieHistogram.hits records
  rw [countP_ofFn]
  simp only [decide_eq_true_eq]
  by_cases h : b=c
  · subst c
    rw [ite_eq_left rfl]
    unfold CleanHistogramScore.multiplicity
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp [readWord_injective L |>.eq_iff]
  · simp [h]

theorem first_counts {L a b c : ℕ} (x : Fin a → DNARead L)
    (y : Fin b → DNARead L) (z : Fin c → DNARead L) (w : DNARead L) :
    CleanTrieHistogram.count (build (sampleRecords x y z)) .first (readWord w)=
      CleanHistogramScore.multiplicity x w := by
  rw [build_count]
  simp [sampleRecords,hits_append,records_hits]

theorem second_counts {L a b c : ℕ} (x : Fin a → DNARead L)
    (y : Fin b → DNARead L) (z : Fin c → DNARead L) (w : DNARead L) :
    CleanTrieHistogram.count (build (sampleRecords x y z)) .second (readWord w)=
      CleanHistogramScore.multiplicity y w := by
  rw [build_count]
  simp [sampleRecords,hits_append,records_hits]

theorem third_counts {L a b c : ℕ} (x : Fin a → DNARead L)
    (y : Fin b → DNARead L) (z : Fin c → DNARead L) (w : DNARead L) :
    CleanTrieHistogram.count (build (sampleRecords x y z)) .third (readWord w)=
      CleanHistogramScore.multiplicity z w := by
  rw [build_count]
  simp [sampleRecords,hits_append,records_hits]

theorem sampleRecords_visits {L a b c : ℕ} (x : Fin a → DNARead L)
    (y : Fin b → DNARead L) (z : Fin c → DNARead L) :
    buildVisits (sampleRecords x y z)=2*(a+b+c)*(L+1) := by
  rw [buildVisits_uniform _ L (sampleRecords_uniform x y z)]
  simp [sampleRecords,Nat.add_assoc]

#print axioms records_hits
#print axioms first_counts
#print axioms second_counts
#print axioms third_counts
#print axioms sampleRecords_visits
end AssemblyP1.CleanReadDictionary
