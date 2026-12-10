import AssemblyP1.CleanNearIndex

/-! Concrete loop counts for the local occurrence buckets. These are
not claims about the amortized cost of building the suffix automaton. -/
namespace AssemblyP1.CleanLocalWorkBounds
open CleanSuffixBatch CleanNearIndex CleanLocalJunctions
open SourceFaithfulIs ResearchQuestions

theorem sum_flatMap_lengths {A B : Type} (xs : List A) (f : A → List B) :
    ((xs.map (fun x => (f x).length)).sum)=(xs.flatMap f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih]

theorem bucket_entries {N : ℕ} (f : Fin N → ℕ) (M : ℕ)
    (hf : ∀ v,f v≤ M) :
    ((List.range (M+1)).map (fun i => ((buckets f M)[i]!).length)).sum=N := by
  rw [sum_flatMap_lengths]
  exact order_length f M hf

/-- Count row initialization, insertion, row scanning, and at most
one comparison per occurrence in the variation test. -/
def flagsWork (G K : ℕ) := 2*(K+1)+2*G

theorem flagsWork_exact {G K : ℕ} (node : Fin G → Fin K) :
    (buckets (fun r => (node r).val) K).size + G +
      ((List.range (K+1)).map (fun i =>
        ((buckets (fun r => (node r).val) K)[i]!).length)).sum +
      (buckets (fun r => (node r).val) K).size = flagsWork G K := by
  rw [buckets_size,bucket_entries _ _ (fun r => (node r).isLt.le)]
  unfold flagsWork
  omega

theorem local_post_index_linear (start : MinStart) (D : DNAGenome)
    (L : ℕ) (hL : L≤ D.len) :
    2 * flagsWork D.len (indexer start L D).capacity +
      (indexer start L D).representatives.length ≤ 25*D.len+8 := by
  have hcap := indexer_cap start L D
  have hrep := indexer_rep_length start L D
  unfold flagsWork
  omega

#print axioms bucket_entries
#print axioms flagsWork_exact
#print axioms local_post_index_linear
end AssemblyP1.CleanLocalWorkBounds
