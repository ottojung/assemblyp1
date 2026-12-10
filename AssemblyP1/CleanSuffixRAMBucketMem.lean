import AssemblyP1.CleanSuffixRAMForest
import AssemblyP1.CleanSuffixBatch

/-! Encoding of the source counting buckets as one head word per length
and one next word per live state. Zero is the end-of-chain sentinel.
No list is stored or traversed in a single machine instruction. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMBucketMem
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanSuffixBatch
variable {w K : ℕ}

def headVal : List (Fin K) → ℕ
  | [] => 0
  | v::_ => v.val+1

theorem head_le (xs : List (Fin K)) : headVal xs≤K := by
  cases xs with
  | nil => simp [headVal]
  | cons v vs => have := v.isLt; simp [headVal]

def ChainAt (m : Word w → Word w) (next : ℕ) : List (Fin K) → Prop
  | [] => True
  | v::vs => m (encode w (next+v.val))=encode w (headVal vs) ∧ ChainAt m next vs

def BucketsAt (s : State w) (heads next : ℕ) (a : Array (List (Fin K))) : Prop :=
  ∀ i<a.size,s.mem (encode w (heads+i))=encode w (headVal a[i]!) ∧
    ChainAt s.mem next a[i]!

theorem chain_frame (m m' : Word w → Word w) (next : ℕ) (xs : List (Fin K))
    (hm : ChainAt m next xs)
    (hf : ∀ v∈xs,m' (encode w (next+v.val))=m (encode w (next+v.val))) :
    ChainAt m' next xs := by
  induction xs with
  | nil => trivial
  | cons v vs ih =>
    exact ⟨(hf v (by simp)).trans hm.1,ih hm.2 (fun q hq=>hf q (by simp [hq]))⟩

theorem init_at (s : State w) (heads next M : ℕ)
    (hz : ∀ i<M+1,s.mem (encode w (heads+i))=encode w 0) :
    BucketsAt s heads next (Array.replicate (M+1) ([] : List (Fin K))) := by
  intro i hi
  have hi' : i<M+1 := by simpa using hi
  have he : (Array.replicate (M+1) ([] : List (Fin K)))[i]! = [] := by
    rw [getElem!_pos (Array.replicate (M+1) ([] : List (Fin K))) i (by simpa using hi')]
    simp
  rw [he]
  exact ⟨hz i hi',trivial⟩

theorem addr_ne (x y : ℕ) (hx : x<2^w) (hy : y<2^w) (hne : x≠y) :
    encode w x≠encode w y := by
  intro he
  have hv := congrArg Fin.val he
  rw [encode_exact _ _ hx,encode_exact _ _ hy] at hv
  exact hne hv

theorem insert_at (s t : State w) (heads next M : ℕ)
    (a : Array (List (Fin K))) (f : Fin K → ℕ) (v : Fin K)
    (ha : a.size=M+1) (hv : f v≤M) (hm : BucketsAt s heads next a)
    (hnew : ∀ i<a.size,v∉a[i]!)
    (hh : heads+M+1<2^w) (hn : next+K<2^w)
    (hsep : heads+M+1≤ next ∨ next+K≤ heads)
    (hhead : t.mem (encode w (heads+f v))=encode w (v.val+1))
    (hnext : t.mem (encode w (next+v.val))=encode w (headVal a[f v]!))
    (hf : ∀ x,x≠encode w (heads+f v) → x≠encode w (next+v.val) → t.mem x=s.mem x) :
    BucketsAt t heads next (insertBucket f a v) := by
  intro i hi
  have hi' : i<a.size := by simpa using hi
  have hilt : i≤M := by omega
  have hnv : v.val<K := v.isLt
  have hchain (j : ℕ) (hj : j<a.size) : ChainAt t.mem next a[j]! := by
    apply chain_frame s.mem t.mem next _ (hm j hj).2
    intro q hq
    have hqne : q≠v := by intro he; subst q; exact hnew j hj hq
    have hqval : q.val≠v.val := fun he=>hqne (Fin.ext he)
    have hq' := q.isLt
    apply hf
    · exact addr_ne _ _ (by omega) (by omega) (by omega)
    · exact addr_ne _ _ (by omega) (by omega) (by omega)
  rw [insertBucket_at f a v i hi']
  by_cases he : f v=i
  · subst i
    simp only [ite_true]
    exact ⟨hhead,hnext,hchain (f v) (by omega)⟩
  · rw [ite_eq_right he]
    refine ⟨?_,hchain i hi'⟩
    rw [hf]
    · exact (hm i hi').1
    · exact addr_ne _ _ (by omega) (by omega) (by omega)
    · exact addr_ne _ _ (by omega) (by omega) (by omega)

#print axioms insert_at
end AssemblyP1.CleanSuffixRAMBucketMem
