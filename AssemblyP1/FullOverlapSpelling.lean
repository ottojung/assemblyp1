import AssemblyP1.ResearchQuestions

/-!
# Full-overlap spelling certificates

The successive windows of any circular genome form a closed full-overlap
walk. If its read support is the observed vertex set, the walk is spanning,
spells the genome, and consumes precisely its length.
-/
namespace AssemblyP1.FullOverlapSpelling
open SourceFaithfulIs ResearchQuestions
open scoped BigOperators

private theorem flatten_singletons {α : Type} {k : ℕ} (f : Fin k → α) :
    (List.ofFn fun i => [f i]).flatten = List.ofFn f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    simp only [List.flatten_cons,List.singleton_append]
    rw [ih]

/-- A unit-advance circuit is a raw positive-overlap spelling. -/
theorem full_overlap_candidate {α : Type} [DecidableEq α] [Fintype α]
    {S D : Genome α} {L n : ℕ} (R : IndexedReadSample S L n)
    (hL : 2 ≤ L) (hD : 2 ≤ D.len)
    (hs : readSupport D L = R.observed) :
    RawOverlapCandidate R D := by
  rcases D with ⟨G,hG,d⟩
  change 2 ≤ G at hD
  cases G with
  | zero => omega
  | succ k =>
    let D : Genome α := ⟨k+1,hG,d⟩
    have hk : 0 < k := by omega
    refine ⟨k,id,fun _ => 1,?_⟩
    unfold RawOverlapSpelling.RawSpellingCertificate
    simp only [id]
    refine ⟨rfl,fun _ => ⟨by omega,by omega⟩,?_,?_,?_,hs,?_⟩
    · intro i
      rw [Fin.val_add]
      have h1 : (1 : Fin (k+1)).val = 1 := by
        change 1%(k+1)=1
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
    · intro i j hj
      change D.cycl (i.val+(1+j.val))=D.cycl ((i+1).val+j.val)
      unfold Genome.cycl
      apply congrArg D.sym
      apply Fin.ext
      change (i.val+(1+j.val))%(k+1)=((i+1).val+j.val)%(k+1)
      rw [Fin.val_add]
      have h1 : (1 : Fin (k+1)).val = 1 := by
        change 1%(k+1)=1
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1,Nat.mod_add_mod]
      congr 1
      omega
    · rw [List.ofFn_const,List.sum_replicate]
      simp
    · have htake : ∀ i : Fin (k+1), (List.ofFn (D.window L i)).take 1 = [d i] := by
        intro i
        cases L with
        | zero => omega
        | succ l =>
          rw [List.ofFn_succ]
          simp only [List.take_succ_cons,List.take_zero]
          congr 1
          change D.cycl (i.val+0) = d i
          unfold Genome.cycl
          congr 1
          apply Fin.ext
          change (i.val+0)%(k+1)=i.val
          rw [Nat.add_zero,Nat.mod_eq_of_lt i.isLt]
      change (List.ofFn (fun i : Fin (k+1) => (List.ofFn (D.window L i)).take 1)).flatten =
        List.ofFn d
      simp_rw [htake]
      exact flatten_singletons d

#print axioms full_overlap_candidate
end AssemblyP1.FullOverlapSpelling
